import ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11

/-!
# `M167_2832` BGS Sign Prologue, Merkle Reduce & Epilogue (`SgBgsSignMerkle.lean`)

Proves prologue (`0..12`), 3-level BGS Merkle reduction (`110..149`), and topSib + return +
epilogue (`150..177`) of `bgs_sign` (`SG_PC_bgs_sign`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMerkle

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
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.BgsBuildOwnerProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Total memory footprint of `bgs_sign`. -/
def bgsSignRange (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1240, 0x1260), (0x2000, 0x2018),
   (0x2000 + 32 * 5, 0x2000 + 32 * 51), (0x2000 + 32 * 134, 0x2000 + 32 * 138),
   (0x58000, 0x5c600), (sp.toNat - 224, sp.toNat)]

private def bsProlABlk  : List (BitVec 32) := (CODE_bgs_sign.drop 0).take 6
private def bsProlBBlk  : List (BitVec 32) := (CODE_bgs_sign.drop 6).take 7
private def bsMkSibLd   : List (BitVec 32) := (CODE_bgs_sign.drop 94).take 9
private def bsMkSibSt   : List (BitVec 32) := (CODE_bgs_sign.drop 103).take 5
private def bsMkPPreBlk : List (BitVec 32) := (CODE_bgs_sign.drop 108).take 13
private def bsMkPPostBlk : List (BitVec 32) := (CODE_bgs_sign.drop 123).take 7
private def bsMkLvlNxt  : List (BitVec 32) := (CODE_bgs_sign.drop 130).take 3
private def bsTopSibLd  : List (BitVec 32) := (CODE_bgs_sign.drop 133).take 7
private def bsTopSibSt  : List (BitVec 32) := (CODE_bgs_sign.drop 140).take 3
private def bsRetLdBlk  : List (BitVec 32) := (CODE_bgs_sign.drop 143).take 6
private def bsEpilABlk  : List (BitVec 32) := (CODE_bgs_sign.drop 149).take 5
private def bsEpilBBlk  : List (BitVec 32) := (CODE_bgs_sign.drop 154).take 6

shrincs_block bsProlASym    := symRun {} bsProlABlk   0x1000#64 10
shrincs_block bsProlBSym    := symRun {} bsProlBBlk   0x1000#64 12
shrincs_block bsMkSibLdSym  := symRun {} bsMkSibLd    0x1000#64 14
shrincs_block bsMkSibStSym  := symRun {} bsMkSibSt    0x1000#64 8
shrincs_block bsMkPPreSym   := symRun {} bsMkPPreBlk  0x1000#64 18
shrincs_block bsMkPPostSym  := symRun {} bsMkPPostBlk 0x1000#64 12
shrincs_block bsMkLvlNxtSym := symRun {} bsMkLvlNxt   0x1000#64 6
shrincs_block bsTopSibLdSym := symRun {} bsTopSibLd   0x1000#64 12
shrincs_block bsTopSibStSym := symRun {} bsTopSibSt   0x1000#64 6
shrincs_block bsRetLdSym    := symRun {} bsRetLdBlk   0x1000#64 10
shrincs_block bsEpilASym    := symRun {} bsEpilABlk   0x1000#64 8
shrincs_block bsEpilBSym    := symRun {} bsEpilBBlk   0x1000#64 10

private theorem bsIndepProlA    : allPcIndep bsProlABlk   = true := rfl
private theorem bsIndepProlB    : allPcIndep bsProlBBlk   = true := rfl
private theorem bsIndepMkSibLd  : allPcIndep bsMkSibLd    = true := rfl
private theorem bsIndepMkSibSt  : allPcIndep bsMkSibSt    = true := rfl
private theorem bsIndepMkPPre   : allPcIndep bsMkPPreBlk  = true := rfl
private theorem bsIndepMkPPost  : allPcIndep bsMkPPostBlk = true := rfl
private theorem bsIndepMkLvlNxt : allPcIndep bsMkLvlNxt   = true := rfl
private theorem bsIndepTopSibLd : allPcIndep bsTopSibLd   = true := rfl
private theorem bsIndepTopSibSt : allPcIndep bsTopSibSt   = true := rfl
private theorem bsIndepRetLd    : allPcIndep bsRetLdBlk   = true := rfl
private theorem bsIndepEpilA    : allPcIndep bsEpilABlk   = true := rfl
private theorem bsIndepEpilB    : allPcIndep bsEpilBBlk   = true := rfl

private theorem bsPresProlA    : regFilePreserved [.x2] bsProlASym.res.st.regs = true := rfl
private theorem bsPresProlB    : regFilePreserved [.x8, .x9] bsProlBSym.res.st.regs = true := rfl
private theorem bsPresMkSibLd  : regFilePreserved [.x5, .x6, .x7, .x28, .x29] bsMkSibLdSym.res.st.regs = true := rfl
private theorem bsPresMkSibSt  : regFilePreserved [.x19, .x21] bsMkSibStSym.res.st.regs = true := rfl
private theorem bsPresMkPPre   : regFilePreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] bsMkPPreSym.res.st.regs = true := rfl
private theorem bsPresMkPPost  : regFilePreserved [.x5, .x19] bsMkPPostSym.res.st.regs = true := rfl
private theorem bsPresMkLvlNxt : regFilePreserved [.x5, .x20] bsMkLvlNxtSym.res.st.regs = true := rfl
private theorem bsPresTopSibLd : regFilePreserved [.x5, .x6, .x7, .x28] bsTopSibLdSym.res.st.regs = true := rfl
private theorem bsPresTopSibSt : regFilePreserved [] bsTopSibStSym.res.st.regs = true := rfl
private theorem bsPresRetLd    : regFilePreserved [.x10, .x11, .x12, .x13, .x14, .x15] bsRetLdSym.res.st.regs = true := rfl
private theorem bsPresEpilA    : regFilePreserved [.x1, .x8, .x9, .x18, .x19] bsEpilASym.res.st.regs = true := rfl
private theorem bsPresEpilB    : regFilePreserved [.x2, .x20, .x21, .x22, .x23, .x24] bsEpilBSym.res.st.regs = true := rfl

private theorem bsMemMkSibLd  : bsMkSibLdSym.res.st.mem  = [] := rfl
private theorem bsMemMkPPre   : bsMkPPreSym.res.st.mem   = [] := rfl
private theorem bsMemMkLvlNxt : bsMkLvlNxtSym.res.st.mem = [] := rfl
private theorem bsMemTopSibLd : bsTopSibLdSym.res.st.mem = [] := rfl
private theorem bsMemRetLd    : bsRetLdSym.res.st.mem    = [] := rfl
private theorem bsMemEpilA    : bsEpilASym.res.st.mem    = [] := rfl
private theorem bsMemEpilB    : bsEpilBSym.res.st.mem    = [] := rfl

private theorem bv_add_ne_of_ne (x a b : Word) (h : a ≠ b) : x + a ≠ x + b :=
  fun heq => h (by have := congrArg (fun w => w - x) heq; simpa [BitVec.add_comm] using this)

theorem sp80_neg_off_toNat (sp c : Word) (k : Nat) (hspLo : 0xf0200 ≤ sp.toNat)
    (hc : c + 80#64 = BitVec.ofNat 64 k) (hk : k ≤ 80) :
    (sp + c).toNat = sp.toNat - 80 + k := by
  have heq : sp + c = (sp - 80#64) + BitVec.ofNat 64 k := by rw [← hc, BitVec.sub_eq_add_neg]; abel
  rw [heq, BitVec.toNat_add, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega),
    show (80#64 : Word).toNat = 80 from rfl, bv_ofNat_toNat_of_lt (by omega),
    Nat.mod_eq_of_lt (by have := sp.isLt; omega)]

private theorem packHdr0_bgsMerkle (p k : Nat) (hp : p < 8) (hk : k < 3) :
    (1536#64 ||| (BitVec.ofNat 64 p <<< 16)) ||| (BitVec.ofNat 64 k <<< 28) =
      packHdr0 0 KIND_BGS_MERKLE 0 p k 0 0 := by
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> decide

def bsFrameSaved (s s_cur : MachineState) (sp' : Word) : Prop :=
  s_cur.getMem sp'            = s.getReg .x1  ∧
  s_cur.getMem (sp' + 8#64)   = s.getReg .x8  ∧
  s_cur.getMem (sp' + 16#64)  = s.getReg .x9  ∧
  s_cur.getMem (sp' + 24#64)  = s.getReg .x18 ∧
  s_cur.getMem (sp' + 32#64)  = s.getReg .x19 ∧
  s_cur.getMem (sp' + 40#64)  = s.getReg .x20 ∧
  s_cur.getMem (sp' + 48#64)  = s.getReg .x21 ∧
  s_cur.getMem (sp' + 56#64)  = s.getReg .x22 ∧
  s_cur.getMem (sp' + 64#64)  = s.getReg .x23 ∧
  s_cur.getMem (sp' + 72#64)  = s.getReg .x24

theorem bsFrameSaved_of_memEq {ranges : List (Nat × Nat)} {s s1 s2 : MachineState} {sp' : Word}
    (hspHi : sp'.toNat + 80 ≤ 0x1000000) (hf : bsFrameSaved s s1 sp') (hm : MemEqOutside ranges s1 s2)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ sp'.toNat ∨ sp'.toNat + 80 ≤ rng.1) : bsFrameSaved s s2 sp' := by
  have hget : ∀ off : Nat, off ≤ 72 → s2.getMem (sp' + BitVec.ofNat 64 off) = s1.getMem (sp' + BitVec.ofNat 64 off) := fun off hoff =>
    hm _ (fun rng hrng => by
      have ha : (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rcases hdisj rng hrng with h1 | h2 <;> [right; left] <;> (rw [ha]; omega))
  exact ⟨(show s2.getMem sp' = s1.getMem sp' by simpa using hget 0 (by omega)).trans hf.1,
    (hget 8 (by omega)).trans hf.2.1, (hget 16 (by omega)).trans hf.2.2.1,
    (hget 24 (by omega)).trans hf.2.2.2.1, (hget 32 (by omega)).trans hf.2.2.2.2.1,
    (hget 40 (by omega)).trans hf.2.2.2.2.2.1, (hget 48 (by omega)).trans hf.2.2.2.2.2.2.1,
    (hget 56 (by omega)).trans hf.2.2.2.2.2.2.2.1, (hget 64 (by omega)).trans hf.2.2.2.2.2.2.2.2.1,
    (hget 72 (by omega)).trans hf.2.2.2.2.2.2.2.2.2⟩

theorem bs_prologue {image : Image} (hc : BgsSignCode image) (sp : Word)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_sign) (hsp : s.getReg .x2 = sp) :
    let sp' := sp + 0xffffffffffffffb0#64
    ∃ s1, Steps image s 13 13 s1 ∧
      s1.pc = SG_PC_bgs_sign + 0x34#64 ∧
      RegsPreserved [.x2, .x8, .x9] s s1 ∧
      s1.getReg .x2 = sp' ∧
      s1.getReg .x8 = ADDR_BGS_ROWA ∧
      s1.getReg .x9 = ADDR_BGS_ROWB ∧
      bsFrameSaved s s1 sp' ∧
      MemEqOutside [(sp.toNat - 80, sp.toNat)] s s1 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff720 := rfl
  set base := SG_PC_bgs_sign
  set sp' := sp + 0xffffffffffffffb0#64
  have hsp'_n : sp'.toNat = sp.toNat - 80 := by
    have h := sp80_neg_off_toNat sp 0xffffffffffffffb0#64 0 hspLo rfl (by decide)
    dsimp only [sp']; omega
  have hsp_off_eq : ∀ off : Word, sp' + off = sp + (0xffffffffffffffb0#64 + off) := fun off => by
    dsimp only [sp']; rw [BitVec.add_assoc]
  have hsp'_off : ∀ off : Nat, off ≤ 72 → (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hval_sp : ∀ (c : Word) (k : Nat), c + 80#64 = BitVec.ofNat 64 k → k ≤ 32 → k % 8 = 0 →
      accessValid (sp + c) 8 = true := fun c k hc hk hk8 =>
    bgsAccessValid8 (by rw [sp80_neg_off_toNat sp c k hspLo hc (by omega)]; omega)
      (by rw [sp80_neg_off_toNat sp c k hspLo hc (by omega)]; omega)
  have hval_sp' : ∀ k : Nat, k ≤ 72 → k % 8 = 0 → accessValid (sp' + BitVec.ofNat 64 k) 8 = true := fun k hk hk8 =>
    bgsAccessValid8 (by rw [hsp'_off k hk]; omega) (by rw [hsp'_off k hk]; omega)
  have hblkA := symRun_reloc bsProlASym bsIndepProlA (CodeAt.sub hc.bgsSign 0 6 (by decide)) s (by simpa using hpc)
    (by dsimp only [Result.obligs, Oblig.all, bsProlASym.res, Oblig.holds, Addr.eval, E.eval]; rw [hsp]
        exact ⟨hval_sp _ 32 rfl (by decide) rfl, hval_sp _ 24 rfl (by decide) rfl,
               hval_sp _ 16 rfl (by decide) rfl, hval_sp _ 8 rfl (by decide) rfl, hval_sp _ 0 rfl (by decide) rfl⟩)
  set s0 := bsProlASym.res.st.toState s (bsProlASym.res.pc.eval s + ((base + 0#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x18#64 := by
    rw [SymState.toState_pc]; dsimp only [bsProlASym.res, E.eval]; exact bv_reloc_off base 0x0#64 0x1018#64 0x18#64 (by decide)
  have hs0pr : RegsPreserved [.x2] s s0 := regsPreserved_of_sym bsPresProlA s _
  have hs0_sp : s0.getReg .x2 = sp' := by
    rw [SymState.toState_getReg]; dsimp only [bsProlASym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp]
  have hs0m : MemEqOutside [(sp.toNat - 80, sp.toNat)] s s0 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bsProlASym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hkill : ∀ (c : Word) (k : Nat), c + 80#64 = BitVec.ofNat 64 k → k ≤ 32 → a = sp + c → False := fun c k hc hk heq => by
      subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [sp80_neg_off_toNat sp c k hspLo hc (by omega)] at h; omega)
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hkill _ 32 rfl (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hkill _ 24 rfl (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hkill _ 16 rfl (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hkill _ 8 rfl (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hkill _ 0 rfl (by decide)
  have hne_sp := bv_add_ne_of_ne sp
  have hne_sp' := bv_add_ne_of_ne sp'
  have hs0_32 : s0.getMem (sp' + 32#64) = s.getReg .x19 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bsProlASym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0_24 : s0.getMem (sp' + 24#64) = s.getReg .x18 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bsProlASym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0_16 : s0.getMem (sp' + 16#64) = s.getReg .x9 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bsProlASym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0_8 : s0.getMem (sp' + 8#64) = s.getReg .x8 := by
    rw [hsp_off_eq, SymState.toState_getMem]; dsimp only [bsProlASym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp]; rfl)]; rfl
  have hs0_0 : s0.getMem sp' = s.getReg .x1 := by
    rw [SymState.toState_getMem]; dsimp only [bsProlASym.res, sp']
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hne_sp _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hsp])]; rfl
  have hblkB := symRun_reloc bsProlBSym bsIndepProlB (CodeAt.sub hc.bgsSign 6 7 (by decide)) s0 hs0pc
    (by dsimp only [Result.obligs, Oblig.all, bsProlBSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs0_sp]
        exact ⟨hval_sp' 72 (by decide) rfl, hval_sp' 64 (by decide) rfl, hval_sp' 56 (by decide) rfl,
               hval_sp' 48 (by decide) rfl, hval_sp' 40 (by decide) rfl⟩)
  set s1 := bsProlBSym.res.st.toState s0 (bsProlBSym.res.pc.eval s0 + ((base + 0x18#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x34#64 := by
    rw [SymState.toState_pc]; dsimp only [bsProlBSym.res, E.eval]; exact bv_reloc_off base 0x18#64 0x101c#64 0x34#64 (by decide)
  have hs1pr0 : RegsPreserved [.x8, .x9] s0 s1 := regsPreserved_of_sym bsPresProlB s0 _
  have hs1m0 : MemEqOutside [(sp'.toNat + 40, sp'.toNat + 80)] s0 s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bsProlBSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hkill : ∀ k : Nat, 40 ≤ k → k ≤ 72 → a = sp' + BitVec.ofNat 64 k → False := fun k hk1 hk2 heq => by
      subst heq; rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; rw [hsp'_off k (by omega)] at h; omega)
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hkill 72 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hkill 64 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hkill 56 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hkill 48 (by decide) (by decide)
    · dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hkill 40 (by decide) (by decide)
  have hs1_lo : ∀ k : Nat, k ≤ 32 → s1.getMem (sp' + BitVec.ofNat 64 k) = s0.getMem (sp' + BitVec.ofNat 64 k) := fun k hk =>
    hs1m0 _ (fun r hr => by simp at hr; subst hr; left; rw [hsp'_off k (by omega)]; omega)
  have hs1_72 : s1.getMem (sp' + 72#64) = s.getReg .x24 := by
    rw [SymState.toState_getMem]; dsimp only [bsProlBSym.res]
    rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp])]; exact hs0pr .x24 (by simp)
  have hs1_64 : s1.getMem (sp' + 64#64) = s.getReg .x23 := by
    rw [SymState.toState_getMem]; dsimp only [bsProlBSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp])]; exact hs0pr .x23 (by simp)
  have hs1_56 : s1.getMem (sp' + 56#64) = s.getReg .x22 := by
    rw [SymState.toState_getMem]; dsimp only [bsProlBSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp])]; exact hs0pr .x22 (by simp)
  have hs1_48 : s1.getMem (sp' + 48#64) = s.getReg .x21 := by
    rw [SymState.toState_getMem]; dsimp only [bsProlBSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp])]; exact hs0pr .x21 (by simp)
  have hs1_40 : s1.getMem (sp' + 40#64) = s.getReg .x20 := by
    rw [SymState.toState_getMem]; dsimp only [bsProlBSym.res]
    rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp]; exact hne_sp' _ _ (by decide)),
        sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs0_sp])]; exact hs0pr .x20 (by simp)
  refine ⟨s1, hblkA.trans hblkB, hs1pc,
    (hs0pr.sgWeaken (by decide)).sgComp (hs1pr0.sgWeaken (by decide)),
    (hs1pr0 .x2 (by simp)).trans hs0_sp,
    by rw [SymState.toState_getReg]; rfl, by rw [SymState.toState_getReg]; rfl,
    ⟨(show s1.getMem sp' = s0.getMem sp' by simpa using hs1_lo 0 (by omega)).trans hs0_0,
     (hs1_lo 8 (by omega)).trans hs0_8, (hs1_lo 16 (by omega)).trans hs0_16,
     (hs1_lo 24 (by omega)).trans hs0_24, (hs1_lo 32 (by omega)).trans hs0_32,
     hs1_40, hs1_48, hs1_56, hs1_64, hs1_72⟩,
    hs0m.trans (hs1m0.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., by omega, by omega⟩))⟩

-- ============================================================================
-- Merkle Pairwise Reduce (`124..146`) and 3-Level Loop (`110..149`)
-- ============================================================================

def bsMkPClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29, .x30, .x31]

def bsMkLvlClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x20, .x21, .x28, .x29, .x30, .x31]

private theorem bs_mk_p_spec {image : Image} (hc : BgsSignCode image)
    (pos k nextN : Nat) (hpos : pos < 2 ^ 40) (hk : k < 3) (hN : nextN ≤ 8) :
    ∀ (rem p : Nat) (rest acc : List Node),
      p + rem = nextN → rest.length = 2 * rem → acc.length = p →
      ∀ (s : MachineState),
        s.pc = SG_PC_bgs_sign + (if rem = 0 then 0x208#64 else 0x1b0#64) →
        NodeArrayAt s ADDR_BGS_TOP p acc.reverse →
        NodeArrayAt s (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * p)) (2 * rem) rest →
        s.getReg .x19 = BitVec.ofNat 64 p →
        s.getReg .x20 = BitVec.ofNat 64 k →
        s.getReg .x21 = BitVec.ofNat 64 nextN →
        s.getReg .x23 = ADDR_BGS_TOP →
        s.getReg .x24 = BitVec.ofNat 64 pos →
        SimRun image s (bgsMerklePairM pos k p rest acc) (rem * 60)
          (fun t res c =>
            t.pc = SG_PC_bgs_sign + 0x208#64 ∧
            RegsPreserved bsMkPClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c000 + 32 * p, 0x5c000 + 32 * nextN)] s t ∧
            NodeArrayAt t ADDR_BGS_TOP nextN res ∧
            c.steps ≤ rem * 60 ∧
            c.cycles ≤ rem * (65 + ORACLE_QUERY_RISCV_CYCLES)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_sign
  intro rem
  induction rem with
  | zero =>
    intro p rest acc hpN hlen hacc s hpc haccA _ _ _ _ _ _
    cases rest with
    | nil =>
      simp only [Nat.add_zero] at hpN; subst hpN
      simp only [↓reduceIte, Nat.zero_mul] at hpc ⊢
      exact (SimRun.of_steps_val acc.reverse (Steps.refl s)).conseq le_rfl (by
        rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
        exact ⟨hpc, fun _ _ => rfl, fun _ _ => rfl, haccA, le_rfl, le_rfl⟩)
    | cons _ _ => simp at hlen
  | succ rem' ih =>
    intro p rest acc hpN hlen hacc s hpc haccA hrestA h19 h20 h21 h23 h24
    rcases rest with _ | ⟨l, _ | ⟨r, rest'⟩⟩
    · simp at hlen
    · simp at hlen; omega
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hp8 : p < 8 := by omega
    have h64p : (ADDR_BGS_TOP + (BitVec.ofNat 64 p <<< 6)) = ADDR_BGS_TOP + BitVec.ofNat 64 (64 * p) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have htop64 : ∀ off : Nat, off ≤ 48 → off % 8 = 0 →
        (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * p) + BitVec.ofNat 64 off).toNat = 0x5c000 + 64 * p + off := fun off ho _ => by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega
    have hblkPre := symRun_reloc bsMkPPreSym bsIndepMkPPre (CodeAt.sub hc.bgsSign 108 13 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, bsMkPPreSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]
          refine ⟨bgsAccessValid8 (by rw [htop64 48 (by omega) rfl]; omega) (by rw [htop64 48 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [htop64 40 (by omega) rfl]; omega) (by rw [htop64 40 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [htop64 32 (by omega) rfl]; omega) (by rw [htop64 32 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [htop64 16 (by omega) rfl]; omega) (by rw [htop64 16 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [htop64 8 (by omega) rfl]; omega) (by rw [htop64 8 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [htop64 0 (by omega) rfl]; omega) (by rw [htop64 0 (by omega) rfl]; omega)⟩)
    set s1 := bsMkPPreSym.res.st.toState s (bsMkPPreSym.res.pc.eval s + ((base + 0x1b0#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x1e4#64 := by
      rw [SymState.toState_pc]; dsimp only [bsMkPPreSym.res, E.eval]
      exact bv_reloc_off base 0x1b0#64 0x1034#64 0x1e4#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s s1 :=
      regsPreserved_of_sym bsPresMkPPre s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemMkPPre s _
    have hjal1 := bs_jal hc.bgsSign 121 0xbfdfe0ef#32 0x1febfc#21 rfl rfl s1 hs1pc
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1febfc#21)
    have hs2pc : s2.pc = SG_PC_hash_merge_m := by dsimp only [s2, MachineState.setPC]; rw [hs1pc]; decide
    have hs2_ra : s2.getReg .x1 = base + 0x1e8#64 := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc]; decide
    have hs2m : MemEqOutside [] s s2 :=
      hs1m.trans (fun _ _ => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
    have hl_nd : NodeAt s (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * p)) l := by
      have h0 := hrestA.2 0 (by omega); simpa using h0
    have hr_nd : NodeAt s (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * p) + 32#64) r := by
      have h1 := hrestA.2 1 (by omega); simpa using h1
    have hword1 : bgsWord1 pos 0 0 = pos := by
      unfold bgsWord1; rw [Nat.mod_eq_of_lt hpos]; simp [Nat.zero_shiftLeft]
    have hhm := hashMergeM_spec hc.hmm s2 hs2pc KIND_BGS_MERKLE 0 (bgsWord1 pos 0 0) p k l r
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [sh_16, sh_28, h19, h20, BitVec.or_comm (BitVec.ofNat 64 p <<< 16) (1536#64 : Word)]; exact packHdr0_bgsMerkle p k hp8 hk)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval]; rw [h24, hword1])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]; exact hl_nd.1)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]; exact hl_nd.2.1)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]; exact hl_nd.2.2)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]; exact hr_nd.1)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]; simpa [BitVec.add_assoc] using hr_nd.2.1)
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            SymState.toState_getReg]; dsimp only [bsMkPPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
          rw [sh_6, h19, h23, h64p]; simpa [BitVec.add_assoc] using hr_nd.2.2)
    have hrun1 := SimRun.steps_then (hblkPre.trans hjal1) hhm
    have hbind := hrun1.bind
      (ideal₂ := fun ans => bgsMerklePairM pos k (p + 1) rest' (merkleNodeOf ans :: acc))
      (m₂ := 21 + rem' * 60)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x208#64 ∧
        RegsPreserved bsMkPClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c000 + 32 * p, 0x5c000 + 32 * nextN)] s t ∧
        NodeArrayAt t ADDR_BGS_TOP nextN res ∧
        c2.steps ≤ 21 + rem' * 60 ∧
        c2.cycles ≤ 24 + rem' * (65 + ORACLE_QUERY_RISCV_CYCLES))
      (fun s3 ans _ hP3 _ => by
        obtain ⟨c3', ⟨hs3pc, hm0, hm8, hm16, _, hs3pr2, hs3m2, _⟩, _, rfl⟩ := hP3
        have hs3pc' : s3.pc = base + 0x1e8#64 := by rw [hs3pc, hs2_ra]; decide
        have hjal2 := bs_jal hc.bgsSign 122 0xbc5fe0ef#32 0x1febc4#21 rfl rfl s3 hs3pc'
        set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1febc4#21)
        have hs4pc : s4.pc = SG_PC_hout_nodem := by dsimp only [s4, MachineState.setPC]; rw [hs3pc']; decide
        have hs4_ra : s4.getReg .x1 = base + 0x1ec#64 := by
          dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc']; decide
        obtain ⟨s5, hstH, hs5pc, hs5_10, hs5_11, hs5_12, hs5pr4, hs5m4⟩ :=
          houtNodeM_spec hc.hnm s4 hs4pc ans
            (by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm0)
            (by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm8)
            (by dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm16)
        have hs5pc' : s5.pc = base + 0x1ec#64 := by rw [hs5pc, hs4_ra]; decide
        have hs5pr : RegsPreserved bsMkPClob s s5 := by
          intro r hr
          have hr' : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 ∧ r ≠ .x17 := by
            simp only [bsMkPClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr; tauto
          have hrH1 : r ∉ hashMergeMClob := by revert hr; cases r <;> decide
          have hrH2 : r ∉ houtNodeC1Clob := by revert hr; cases r <;> decide
          rw [hs5pr4 r hrH2]; dsimp only [s4]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.1.symm, hs3pr2 r hrH1]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr'.1.symm]
          exact hs1pr r (by simp [hr'])
        have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 p := by
          rw [hs5pr4 .x19 (by decide)]; dsimp only [s4]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3pr2 .x19 (by decide)]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hs1pr .x19 (by simp), h19]
        have hs5_21 : s5.getReg .x21 = BitVec.ofNat 64 nextN := (hs5pr .x21 (by decide)).trans h21
        have hs5_23 : s5.getReg .x23 = ADDR_BGS_TOP := (hs5pr .x23 (by decide)).trans h23
        have h32p : ADDR_BGS_TOP + (BitVec.ofNat 64 p <<< 5) = ADDR_BGS_TOP + BitVec.ofNat 64 (32 * p) :=
          bv_outptr_eq ADDR_BGS_TOP p (by omega)
        have htop32 : ∀ off : Nat, off ≤ 16 → off % 8 = 0 →
            (ADDR_BGS_TOP + BitVec.ofNat 64 (32 * p) + BitVec.ofNat 64 off).toNat = 0x5c000 + 32 * p + off := fun off ho _ => by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega
        have hblkPost := symRun_reloc bsMkPPostSym bsIndepMkPPost (CodeAt.sub hc.bgsSign 123 7 (by decide)) s5 hs5pc'
          (by dsimp only [Result.obligs, Oblig.all, bsMkPPostSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [sh_5, hs5_19, hs5_23, h32p]
              refine ⟨bgsAccessValid8 (by rw [htop32 16 (by omega) rfl]; omega) (by rw [htop32 16 (by omega) rfl]; omega),
                      bgsAccessValid8 (by rw [htop32 8 (by omega) rfl]; omega) (by rw [htop32 8 (by omega) rfl]; omega),
                      bgsAccessValid8 (by rw [htop32 0 (by omega) rfl]; omega) (by rw [htop32 0 (by omega) rfl]; omega)⟩)
        set s6 := bsMkPPostSym.res.st.toState s5 (bsMkPPostSym.res.pc.eval s5 + ((base + 0x1ec#64) - 0x1000#64))
        have hs6pr5 : RegsPreserved [.x5, .x19] s5 s6 := regsPreserved_of_sym bsPresMkPPost s5 _
        have hs6pr : RegsPreserved bsMkPClob s s6 := hs5pr.sgComp (hs6pr5.sgWeaken (by decide))
        have hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 (p + 1) := by
          rw [SymState.toState_getReg]; dsimp only [bsMkPPostSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs5_19]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
            bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hs6pc : s6.pc = base + (if rem' = 0 then 0x208#64 else 0x1b0#64) := by
          rw [SymState.toState_pc]; dsimp only [bsMkPPostSym.res]
          have hN_lt : nextN < 2 ^ 64 := by omega
          by_cases hr0 : rem' = 0
          · rw [if_pos hr0, sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_19, hs5_21]
              have h1 : (BitVec.ofNat 64 p + 1#64).toNat = nextN := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, h1, bv_ofNat_toNat_of_lt hN_lt])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1ec#64 0x101c#64 0x208#64 (by decide)
          · rw [if_neg hr0, sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5_19, hs5_21]
              have h1 : (BitVec.ofNat 64 p + 1#64).toNat = p + 1 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, h1, bv_ofNat_toNat_of_lt hN_lt]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x1ec#64 0x0fc4#64 0x1b0#64 (by decide)
        have hs5m_s : MemEqOutside [(0x1000, 0x1060)] s s5 :=
          ((sgMemEq_nil_weaken hs2m).trans hs3m2).trans
            (fun a _ => by rw [hs5m4 a]; dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg])
        have hs6m5 : MemEqOutside [(0x5c000 + 32 * p, 0x5c000 + 32 * p + 24)] s5 s6 := by
          apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bsMkPPostSym.res] at hkv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl | rfl | rfl <;> (
            dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p]; intro heq; subst heq
            rcases ha _ (List.mem_cons_self ..) with h | h <;> (
              dsimp only at h
              (first | rw [htop32 16 (by omega) rfl] at h | rw [htop32 8 (by omega) rfl] at h | rw [htop32 0 (by omega) rfl] at h)
              omega))
        have hs6m_one : MemEqOutside [(0x1000, 0x1060), (0x5c000 + 32 * p, 0x5c000 + 32 * p + 24)] s s6 :=
          (hs5m_s.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans
            (hs6m5.sgWeaken (by intro r hr; simp at hr; subst hr; exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
        have hs6_nd : NodeAt s6 (ADDR_BGS_TOP + BitVec.ofNat 64 (32 * p)) (merkleNodeOf ans) := by
          have hne := bv_add_ne_of_ne (ADDR_BGS_TOP + BitVec.ofNat 64 (32 * p))
          refine ⟨?_, ?_, ?_⟩
          · rw [SymState.toState_getMem]; dsimp only [bsMkPPostSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p]
                                      simpa using hne 0#64 16#64 (by decide)),
                sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p]
                                      simpa using hne 0#64 8#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p, BitVec.add_zero])]
            exact hs5_10
          · rw [SymState.toState_getMem]; dsimp only [bsMkPPostSym.res]
            rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p]
                                      exact hne 8#64 16#64 (by decide)),
                sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p])]
            exact hs5_11
          · rw [SymState.toState_getMem]; dsimp only [bsMkPPostSym.res]
            rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [sh_5, hs5_19, hs5_23, h32p])]
            exact hs5_12
        have hs6acc : NodeArrayAt s6 ADDR_BGS_TOP (p + 1) (merkleNodeOf ans :: acc).reverse := by
          rw [List.reverse_cons]
          have hold := haccA.of_memEqOutside hs6m_one (by simp [ADDR_BGS_TOP]; omega)
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl <;> (simp [ADDR_BGS_TOP]; try omega))
          exact nodeArrayAt_append hold (nodeArrayAt_singleton hs6_nd)
        have hs6rest : NodeArrayAt s6 (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * (p + 1))) (2 * rem') rest' := by
          refine ⟨by simp at hlen; omega, fun i hi => ?_⟩
          have hsh : ADDR_BGS_TOP + BitVec.ofNat 64 (64 * (p + 1)) + BitVec.ofNat 64 (32 * i) =
              ADDR_BGS_TOP + BitVec.ofNat 64 (64 * p) + BitVec.ofNat 64 (32 * (i + 2)) := by
            apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega
          have hnd_s : NodeAt s (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * (p + 1)) + BitVec.ofNat 64 (32 * i)) (rest'.getD i 0) := by
            rw [hsh]; exact hrestA.2 (i + 2) (by omega)
          have haddr_lo : 0x5c000 + 32 * p + 24 ≤ (ADDR_BGS_TOP + BitVec.ofNat 64 (64 * (p + 1)) + BitVec.ofNat 64 (32 * i)).toNat := by
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega
          exact hnd_s.of_memEqOutside hs6m_one
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl <;> omega)
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega))
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega))
        have hrec := ih (p + 1) rest' (merkleNodeOf ans :: acc) (by omega) (by simp at hlen; omega) (by simp [hacc])
          s6 hs6pc hs6acc hs6rest hs6_19 ((hs6pr .x20 (by decide)).trans h20)
          ((hs6pr .x21 (by decide)).trans h21) ((hs6pr .x23 (by decide)).trans h23)
          ((hs6pr .x24 (by decide)).trans h24)
        exact (SimRun.steps_then ((hjal2.trans hstH).trans hblkPost) hrec).conseq
          (by dsimp only [bsMkPPostSym.res]; omega) (by
            rintro t res c ⟨c', ⟨htpc, htpr, htm, htarr, hst', hcyc'⟩, _, rfl⟩ _
            exact ⟨htpc, hs6pr.sgComp htpr,
              (hs6m_one.sgWeaken (by
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)).trans
              (htm.sgWeaken (by
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, le_rfl⟩)),
              htarr,
              by dsimp only [ExecCost.add, bsMkPPostSym.res] at *; omega,
              by dsimp only [ExecCost.add, bsMkPPostSym.res] at *; omega⟩))
    refine hbind.conseq (m₂ := (rem' + 1) * 60) (by dsimp only [bsMkPPreSym.res]; omega) ?_
    rintro t res c ⟨_, ans, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, hc1eq⟩, _, rfl⟩, _,
      ⟨htpc, htpr, htm, htarr, hst2, hcyc2⟩, _, rfl⟩ _
    subst hc1eq
    exact ⟨htpc, htpr, htm, htarr,
      by dsimp only [ExecCost.add, bsMkPPreSym.res] at *; omega,
      by dsimp only [ExecCost.add, bsMkPPreSym.res] at *; rw [Nat.add_mul, Nat.one_mul]; omega⟩

theorem bs_mk_lvl_spec {image : Image} (hc : BgsSignCode image)
    (pos uInit : Nat) (hpos : pos < 2 ^ 40) (hu : uInit < 16) :
    ∀ (rem : Nat) (cur auth : List Node),
      rem ≤ 3 → cur.length = 2 ^ (rem + 1) → auth.length = 3 - rem →
      ∀ (s : MachineState),
        let k := 3 - rem
        s.pc = SG_PC_bgs_sign + (if rem = 0 then 0x214#64 else 0x178#64) →
        NodeArrayAt s ADDR_BGS_TOP (2 ^ (rem + 1)) cur →
        NodeArrayAt s (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) k auth.reverse →
        s.getReg .x18 = BitVec.ofNat 64 uInit →
        s.getReg .x20 = BitVec.ofNat 64 k →
        s.getReg .x21 = BitVec.ofNat 64 (2 ^ (rem + 1)) →
        s.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * 134) →
        s.getReg .x23 = ADDR_BGS_TOP →
        s.getReg .x24 = BitVec.ofNat 64 pos →
        SimRun image s (bgsMerkleReduceM pos rem k (uInit / 2 ^ k) cur auth) (rem * 520)
          (fun t res c =>
            t.pc = SG_PC_bgs_sign + 0x214#64 ∧
            RegsPreserved bsMkLvlClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * 134, 0x2000 + 32 * 137), (0x5c000, 0x5c200)] s t ∧
            NodeArrayAt t ADDR_BGS_TOP 2 res.1 ∧
            NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 3 res.2 ∧
            c.steps ≤ rem * 520 ∧
            c.cycles ≤ rem * (550 + 8 * ORACLE_QUERY_RISCV_CYCLES)) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_sign
  intro rem
  induction rem with
  | zero =>
    intro cur auth _ hcur hauth s k hpc hcurA hauthA _ _ _ _ _ _
    simp only [Nat.sub_zero, Nat.zero_add, pow_one, ↓reduceIte, Nat.zero_mul] at hpc hcurA hauthA ⊢
    exact (SimRun.of_steps_val (cur, auth.reverse) (Steps.refl s)).conseq le_rfl (by
      rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, fun _ _ => rfl, fun _ _ => rfl, hcurA, hauthA, le_rfl, le_rfl⟩)
  | succ rem' ih =>
    intro cur auth hrem hcur hauth s k hpc hcurA hauthA h18 h20 h21 h22 h23 h24
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hpc
    have hk3 : k < 3 := by omega
    have hpow_le : 2 ^ (rem' + 1) ≤ 8 := by
      rcases (show rem' = 0 ∨ rem' = 1 ∨ rem' = 2 by omega) with rfl | rfl | rfl <;> decide
    have hpow2_le : 2 ^ (rem' + 2) ≤ 16 := by
      rcases (show rem' = 0 ∨ rem' = 1 ∨ rem' = 2 by omega) with rfl | rfl | rfl <;> decide
    set sibIdx := (uInit / 2 ^ k) ^^^ 1
    have hsib_lt : sibIdx < 2 ^ (rem' + 2) := by
      have hdiv : uInit / 2 ^ k < 2 ^ (rem' + 2) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, show rem' + 2 + k = 4 by omega]; exact hu
      exact Nat.xor_lt_two_pow (n := rem' + 2) hdiv (by rcases (show rem' = 0 ∨ rem' = 1 ∨ rem' = 2 by omega) with rfl | rfl | rfl <;> decide)
    have hsib16 : sibIdx < 16 := lt_of_lt_of_le hsib_lt hpow2_le
    have hsrl_eq : ((BitVec.ofNat 64 uInit >>> ((BitVec.ofNat 64 k).toNat % 64)) ^^^ 1#64) = BitVec.ofNat 64 sibIdx := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega : k < 64), Nat.shiftRight_eq_div_pow,
        bv_ofNat_toNat_of_lt (by omega)]
    have hsrc_eq : ADDR_BGS_TOP + (BitVec.ofNat 64 sibIdx <<< 5) = ADDR_BGS_TOP + BitVec.ofNat 64 (32 * sibIdx) :=
      bv_outptr_eq ADDR_BGS_TOP sibIdx (by omega)
    have hdst_eq : (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) + (BitVec.ofNat 64 k <<< 5) =
        ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) := by
      rw [bv_outptr_eq _ k (by omega)]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hsrc_n : ∀ off : Nat, off ≤ 16 → off % 8 = 0 →
        (ADDR_BGS_TOP + BitVec.ofNat 64 (32 * sibIdx) + BitVec.ofNat 64 off).toNat = 0x5c000 + 32 * sibIdx + off := fun off ho _ => by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega
    have hdst_n : ∀ off : Nat, off ≤ 16 → off % 8 = 0 →
        (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) + BitVec.ofNat 64 off).toNat = 0x2000 + 32 * (134 + k) + off := fun off ho _ => by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
    have hblkLd := symRun_reloc bsMkSibLdSym bsIndepMkSibLd (CodeAt.sub hc.bgsSign 94 9 (by decide)) s hpc
      (by dsimp only [Result.obligs, Oblig.all, bsMkSibLdSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
          rw [sh_5, h18, h20, h23, hsrl_eq, hsrc_eq]
          refine ⟨bgsAccessValid8 (by rw [hsrc_n 16 (by omega) rfl]; omega) (by rw [hsrc_n 16 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [hsrc_n 8 (by omega) rfl]; omega) (by rw [hsrc_n 8 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [hsrc_n 0 (by omega) rfl]; omega) (by rw [hsrc_n 0 (by omega) rfl]; omega)⟩)
    set s1 := bsMkSibLdSym.res.st.toState s (bsMkSibLdSym.res.pc.eval s + ((base + 0x178#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x19c#64 := by
      rw [SymState.toState_pc]; dsimp only [bsMkSibLdSym.res, E.eval]
      exact bv_reloc_off base 0x178#64 0x1024#64 0x19c#64 (by decide)
    have hs1pr : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := regsPreserved_of_sym bsPresMkSibLd s _
    have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemMkSibLd s _
    have hs1_6 : s1.getReg .x6 = ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) := by
      rw [SymState.toState_getReg]; dsimp only [bsMkSibLdSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_5, h20, h22]; exact hdst_eq
    have hsib_nd : NodeAt s (ADDR_BGS_TOP + BitVec.ofNat 64 (32 * sibIdx)) (cur.getD sibIdx 0) :=
      hcurA.2 sibIdx hsib_lt
    have hs1_7 : s1.getReg .x7 = nodeLo0 (cur.getD sibIdx 0) := by
      rw [SymState.toState_getReg]; dsimp only [bsMkSibLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_5, h18, h20, h23, hsrl_eq, hsrc_eq]; exact hsib_nd.1
    have hs1_28 : s1.getReg .x28 = nodeLo1 (cur.getD sibIdx 0) := by
      rw [SymState.toState_getReg]; dsimp only [bsMkSibLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_5, h18, h20, h23, hsrl_eq, hsrc_eq]; exact hsib_nd.2.1
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (nodeHiBit (cur.getD sibIdx 0)) := by
      rw [SymState.toState_getReg]; dsimp only [bsMkSibLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
      rw [sh_5, h18, h20, h23, hsrl_eq, hsrc_eq]; exact hsib_nd.2.2
    have hblkSt := symRun_reloc bsMkSibStSym bsIndepMkSibSt (CodeAt.sub hc.bgsSign 103 5 (by decide)) s1 hs1pc
      (by dsimp only [Result.obligs, Oblig.all, bsMkSibStSym.res, Oblig.holds, Addr.eval, E.eval]
          rw [hs1_6]
          refine ⟨bgsAccessValid8 (by rw [hdst_n 16 (by omega) rfl]; omega) (by rw [hdst_n 16 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [hdst_n 8 (by omega) rfl]; omega) (by rw [hdst_n 8 (by omega) rfl]; omega),
                  bgsAccessValid8 (by rw [hdst_n 0 (by omega) rfl]; omega) (by rw [hdst_n 0 (by omega) rfl]; omega)⟩)
    set s2 := bsMkSibStSym.res.st.toState s1 (bsMkSibStSym.res.pc.eval s1 + ((base + 0x19c#64) - 0x1000#64))
    have hs2pc : s2.pc = base + 0x1b0#64 := by
      rw [SymState.toState_pc]; dsimp only [bsMkSibStSym.res, E.eval]
      exact bv_reloc_off base 0x19c#64 0x1014#64 0x1b0#64 (by decide)
    have hs2pr1 : RegsPreserved [.x19, .x21] s1 s2 := regsPreserved_of_sym bsPresMkSibSt s1 _
    have hs2m1 : MemEqOutside [(0x2000 + 32 * (134 + k), 0x2000 + 32 * (134 + k) + 24)] s1 s2 := by
      apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bsMkSibStSym.res] at hkv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> (
        dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro heq; subst heq
        rcases ha _ (List.mem_cons_self ..) with h | h <;> (
          dsimp only at h
          (first | rw [hdst_n 16 (by omega) rfl] at h | rw [hdst_n 8 (by omega) rfl] at h | rw [hdst_n 0 (by omega) rfl] at h)
          omega))
    have hs2m_st : MemEqOutside [(0x2000 + 32 * (134 + k), 0x2000 + 32 * (134 + k) + 24)] s s2 :=
      (sgMemEq_nil_weaken hs1m).trans hs2m1
    have hs2_sib : NodeAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k))) (cur.getD sibIdx 0) := by
      have hne := bv_add_ne_of_ne (ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)))
      refine ⟨?_, ?_, ?_⟩
      · rw [SymState.toState_getMem]; dsimp only [bsMkSibStSym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_6]; simpa using hne 0#64 16#64 (by decide)),
            sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_6]; simpa using hne 0#64 8#64 (by decide)),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_6, BitVec.add_zero])]; exact hs1_7
      · rw [SymState.toState_getMem]; dsimp only [bsMkSibStSym.res]
        rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_6]; exact hne 8#64 16#64 (by decide)),
            sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]; exact hs1_28
      · rw [SymState.toState_getMem]; dsimp only [bsMkSibStSym.res]
        rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]; exact hs1_29
    have hs2_21 : s2.getReg .x21 = BitVec.ofNat 64 (2 ^ (rem' + 1)) := by
      rw [SymState.toState_getReg]; dsimp only [bsMkSibStSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [hs1pr .x21 (by simp), h21]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat % 64 = 1 from rfl,
        Nat.shiftRight_eq_div_pow, pow_one, bv_ofNat_toNat_of_lt (by omega), Nat.pow_succ]; omega
    have hs2_auth : NodeArrayAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) (k + 1) (cur.getD sibIdx 0 :: auth).reverse := by
      rw [List.reverse_cons]
      have hold := hauthA.of_memEqOutside hs2m_st
        (by simp [ADDR_NARR]; omega)
        (fun r hr => by simp at hr; subst hr; right; simp [ADDR_NARR]; omega)
      have haddr : ADDR_NARR + BitVec.ofNat 64 (32 * 134) + BitVec.ofNat 64 (32 * k) =
          ADDR_NARR + BitVec.ofNat 64 (32 * (134 + k)) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega
      exact nodeArrayAt_append hold (nodeArrayAt_singleton (by rw [haddr]; exact hs2_sib))
    have hp_run := bs_mk_p_spec hc pos k (2 ^ (rem' + 1)) hpos hk3 hpow_le
      (2 ^ (rem' + 1)) 0 cur [] (by omega) (by rw [hcur, Nat.pow_succ]; ring) rfl s2
      (by simp [pow_ne_zero _ (by decide : 2 ≠ 0)]; exact hs2pc)
      (nodeArrayAt_nil s2 ADDR_BGS_TOP)
      (by simpa [Nat.pow_succ, Nat.mul_comm] using hcurA.of_memEqOutside hs2m_st
            (by simp [ADDR_BGS_TOP]; omega) (fun r hr => by simp at hr; subst hr; left; simp [ADDR_BGS_TOP]; omega))
      (by rw [SymState.toState_getReg]; rfl)
      ((hs2pr1 .x20 (by simp)).trans ((hs1pr .x20 (by simp)).trans h20))
      hs2_21 ((hs2pr1 .x23 (by simp)).trans ((hs1pr .x23 (by simp)).trans h23))
      ((hs2pr1 .x24 (by simp)).trans ((hs1pr .x24 (by simp)).trans h24))
    have hrun1 := SimRun.steps_then (hblkLd.trans hblkSt) hp_run
    have hbind := hrun1.bind
      (ideal₂ := fun nxt => bgsMerkleReduceM pos rem' (k + 1) (uInit / 2 ^ k / 2) nxt (cur.getD sibIdx 0 :: auth))
      (m₂ := 3 + rem' * 520)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + 0x214#64 ∧
        RegsPreserved bsMkLvlClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * 134, 0x2000 + 32 * 137), (0x5c000, 0x5c200)] s t ∧
        NodeArrayAt t ADDR_BGS_TOP 2 res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) 3 res.2 ∧
        c2.steps ≤ 3 + rem' * 520 ∧
        c2.cycles ≤ 3 + rem' * (550 + 8 * ORACLE_QUERY_RISCV_CYCLES))
      (fun s3 nxt _ hP3 _ => by
        obtain ⟨c3', ⟨hs3pc, hs3pr2, hs3m2, hs3top, _, _⟩, _, rfl⟩ := hP3
        have hs3pr : RegsPreserved bsMkLvlClob s s3 :=
          ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
        have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 k :=
          (hs3pr2 .x20 (by decide)).trans ((hs2pr1 .x20 (by simp)).trans ((hs1pr .x20 (by simp)).trans h20))
        have hblkN := symRun_reloc bsMkLvlNxtSym bsIndepMkLvlNxt (CodeAt.sub hc.bgsSign 130 3 (by decide)) s3 hs3pc (by trivial)
        set s4 := bsMkLvlNxtSym.res.st.toState s3 (bsMkLvlNxtSym.res.pc.eval s3 + ((base + 0x208#64) - 0x1000#64))
        have hs4pr3 : RegsPreserved [.x5, .x20] s3 s4 := regsPreserved_of_sym bsPresMkLvlNxt s3 _
        have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bsMemMkLvlNxt s3 _
        have hs4pr : RegsPreserved bsMkLvlClob s s4 := hs3pr.sgComp (hs4pr3.sgWeaken (by decide))
        have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (3 - rem') := by
          rw [SymState.toState_getReg]; dsimp only [bsMkLvlNxtSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hs3_20]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
            bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hs4pc : s4.pc = base + (if rem' = 0 then 0x214#64 else 0x178#64) := by
          rw [SymState.toState_pc]; dsimp only [bsMkLvlNxtSym.res]
          by_cases hr0 : rem' = 0
          · rw [if_pos hr0, sgEval_ite_false (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_20]
              have : (BitVec.ofNat 64 k + 1#64).toNat = 3 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this])]
            dsimp only [E.eval]; exact bv_reloc_off base 0x208#64 0x100c#64 0x214#64 (by decide)
          · rw [if_neg hr0, sgEval_ite_true (by
              dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs3_20]
              have : (BitVec.ofNat 64 k + 1#64).toNat = k + 1 := by
                rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
              simp [BitVec.ult, this]; omega)]
            dsimp only [E.eval]; exact bv_reloc_off base 0x208#64 0x0f70#64 0x178#64 (by decide)
        have hs4m : MemEqOutside [(0x1000, 0x1060), (0x2000 + 32 * 134, 0x2000 + 32 * 137), (0x5c000, 0x5c200)] s s4 :=
          (hs2m_st.sgWeaken (by intro r hr; simp at hr; subst hr
                                exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega, by omega⟩)).trans
          ((hs3m2.sgWeaken (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                               rcases hr with rfl | rfl
                               · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                               · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), by omega, by omega⟩)).trans
            (sgMemEq_nil_weaken hs4m3))
        have hs4_auth : NodeArrayAt s4 (ADDR_NARR + BitVec.ofNat 64 (32 * 134)) (3 - rem') (cur.getD sibIdx 0 :: auth).reverse := by
          rw [show 3 - rem' = k + 1 by omega]
          exact (hs2_auth.of_memEqOutside hs3m2 (by simp [ADDR_NARR]; omega)
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl <;> (simp [ADDR_NARR]; try omega))).of_memEqOutside hs4m3 (by simp [ADDR_NARR]; omega) (by simp)
        have hdiv_eq : uInit / 2 ^ k / 2 = uInit / 2 ^ (3 - rem') := by
          rw [Nat.div_div_eq_div_mul, show 2 ^ k * 2 = 2 ^ (3 - rem') by rw [← Nat.pow_succ]; congr 1; omega]
        have hk_eq : k + 1 = 3 - rem' := by omega
        rw [hdiv_eq, hk_eq]
        have hrec := ih nxt (cur.getD sibIdx 0 :: auth) (by omega) hs3top.1 (by simp [hauth]; omega) s4 hs4pc
          (hs3top.of_memEqOutside hs4m3 (by simp [ADDR_BGS_TOP]; omega) (by simp))
          hs4_auth
          ((hs4pr .x18 (by decide)).trans h18) hs4_20
          ((hs4pr3 .x21 (by simp)).trans ((hs3pr2 .x21 (by decide)).trans hs2_21))
          ((hs4pr .x22 (by decide)).trans h22) ((hs4pr .x23 (by decide)).trans h23)
          ((hs4pr .x24 (by decide)).trans h24)
        exact (SimRun.steps_then hblkN hrec).conseq (by dsimp only [bsMkLvlNxtSym.res]; omega) (by
          rintro t res c ⟨c', ⟨htpc, htpr, htm, httop, htauth, hst', hcyc'⟩, _, rfl⟩ _
          exact ⟨htpc, hs4pr.sgComp htpr, hs4m.trans htm, httop, htauth,
            by dsimp only [ExecCost.add, bsMkLvlNxtSym.res] at *; omega,
            by dsimp only [ExecCost.add, bsMkLvlNxtSym.res] at *; omega⟩))
    have hmul_st : 2 ^ (rem' + 1) * 60 ≤ 480 := by nlinarith
    have hmul_cyc : 2 ^ (rem' + 1) * (65 + ORACLE_QUERY_RISCV_CYCLES) ≤ 520 + 8 * ORACLE_QUERY_RISCV_CYCLES := by nlinarith
    refine hbind.conseq (m₂ := (rem' + 1) * 520)
      (by dsimp only [bsMkSibLdSym.res, bsMkSibStSym.res]; omega) ?_
    rintro t res c ⟨_, nxt, c1, c2, ⟨c1', ⟨_, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
      ⟨htpc, htpr, htm, httop, htauth, hst2, hcyc2⟩, _, rfl⟩ _
    exact ⟨htpc, htpr, htm, httop, htauth,
      by dsimp only [ExecCost.add, bsMkSibLdSym.res, bsMkSibStSym.res] at *; omega,
      by dsimp only [ExecCost.add, bsMkSibLdSym.res, bsMkSibStSym.res] at *
         rw [Nat.add_mul, Nat.one_mul]; omega⟩

-- ============================================================================
-- Top Sibling + Return + Epilogue (`150..177`)
-- ============================================================================

theorem bs_epilogue {image : Image} (hc : BgsSignCode image)
    (sp sp' : Word) (uInit : Nat) (top2 : List Node) (s0 s : MachineState)
    (hsp' : sp' = sp + 0xffffffffffffffb0#64) (hsp0 : s0.getReg .x2 = sp)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0xf0200 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hu : uInit < 16)
    (hpc : s.pc = SG_PC_bgs_sign + 0x214#64)
    (hsp_s : s.getReg .x2 = sp')
    (h3 : s.getReg .x3 = s0.getReg .x3) (h4 : s.getReg .x4 = s0.getReg .x4)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 uInit)
    (h22 : s.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * 134))
    (h23 : s.getReg .x23 = ADDR_BGS_TOP)
    (h25 : s.getReg .x25 = s0.getReg .x25) (h26 : s.getReg .x26 = s0.getReg .x26) (h27 : s.getReg .x27 = s0.getReg .x27)
    (htop2 : NodeArrayAt s ADDR_BGS_TOP 2 top2)
    (hframe : bsFrameSaved s0 s sp') :
    let topSib := top2.getD ((uInit / 8) ^^^ 1) 0
    ∃ t : MachineState,
      Steps image s 28 28 t ∧
      t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved callerClob s0 t ∧
      t.getReg .x2 = sp ∧
      t.getReg .x10 = nodeLo0 (top2.getD 0 0) ∧
      t.getReg .x11 = nodeLo1 (top2.getD 0 0) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (top2.getD 0 0)) ∧
      t.getReg .x13 = nodeLo0 (top2.getD 1 0) ∧
      t.getReg .x14 = nodeLo1 (top2.getD 1 0) ∧
      t.getReg .x15 = BitVec.ofNat 64 (nodeHiBit (top2.getD 1 0)) ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 137)) topSib ∧
      MemEqOutside [(0x2000 + 32 * 137, 0x2000 + 32 * 137 + 24)] s t := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfff720 := rfl
  set base := SG_PC_bgs_sign
  set sibIdx := (uInit / 8) ^^^ 1
  have hsib_lt : sibIdx < 2 := by
    have : uInit / 8 < 2 := by omega
    exact Nat.xor_lt_two_pow (n := 1) this (by decide)
  have hsp'_n : sp'.toNat = sp.toNat - 80 := by
    have h := sp80_neg_off_toNat sp 0xffffffffffffffb0#64 0 hspLo rfl (by decide)
    rw [hsp']; omega
  have hsp'_off : ∀ off : Nat, off ≤ 72 → (sp' + BitVec.ofNat 64 off).toNat = sp'.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsrl : ((BitVec.ofNat 64 uInit >>> 3) ^^^ 1#64) = BitVec.ofNat 64 sibIdx := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega),
      show (1#64 : Word).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  have hsrc_eq : ADDR_BGS_TOP + (BitVec.ofNat 64 sibIdx <<< 5) = ADDR_BGS_TOP + BitVec.ofNat 64 (32 * sibIdx) :=
    bv_outptr_eq ADDR_BGS_TOP sibIdx (by omega)
  have hsrc_n : ∀ off : Nat, off ≤ 16 → off % 8 = 0 →
      (ADDR_BGS_TOP + BitVec.ofNat 64 (32 * sibIdx) + BitVec.ofNat 64 off).toNat = 0x5c000 + 32 * sibIdx + off := fun off ho _ => by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_BGS_TOP]; omega
  have hblkLd := symRun_reloc bsTopSibLdSym bsIndepTopSibLd (CodeAt.sub hc.bgsSign 133 7 (by decide)) s hpc
    (by dsimp only [Result.obligs, Oblig.all, bsTopSibLdSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
        rw [sh_3, sh_5, h18, h23, hsrl, hsrc_eq]
        refine ⟨bgsAccessValid8 (by rw [hsrc_n 16 (by omega) rfl]; omega) (by rw [hsrc_n 16 (by omega) rfl]; omega),
                bgsAccessValid8 (by rw [hsrc_n 8 (by omega) rfl]; omega) (by rw [hsrc_n 8 (by omega) rfl]; omega),
                bgsAccessValid8 (by rw [hsrc_n 0 (by omega) rfl]; omega) (by rw [hsrc_n 0 (by omega) rfl]; omega)⟩)
  set s1 := bsTopSibLdSym.res.st.toState s (bsTopSibLdSym.res.pc.eval s + ((base + 0x214#64) - 0x1000#64))
  have hs1pc : s1.pc = base + 0x230#64 := by
    rw [SymState.toState_pc]; dsimp only [bsTopSibLdSym.res, E.eval]
    exact bv_reloc_off base 0x214#64 0x101c#64 0x230#64 (by decide)
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x28] s s1 := regsPreserved_of_sym bsPresTopSibLd s _
  have hs1m : MemEqOutside [] s s1 := memEqOutside_of_sym_empty bsMemTopSibLd s _
  have hsib_nd := htop2.2 sibIdx hsib_lt
  have hs1_6 : s1.getReg .x6 = nodeLo0 (top2.getD sibIdx 0) := by
    rw [SymState.toState_getReg]; dsimp only [bsTopSibLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sh_3, sh_5, h18, h23, hsrl, hsrc_eq]; exact hsib_nd.1
  have hs1_7 : s1.getReg .x7 = nodeLo1 (top2.getD sibIdx 0) := by
    rw [SymState.toState_getReg]; dsimp only [bsTopSibLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sh_3, sh_5, h18, h23, hsrl, hsrc_eq]; exact hsib_nd.2.1
  have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (nodeHiBit (top2.getD sibIdx 0)) := by
    rw [SymState.toState_getReg]; dsimp only [bsTopSibLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [sh_3, sh_5, h18, h23, hsrl, hsrc_eq]; exact hsib_nd.2.2
  have hs1_22 : s1.getReg .x22 = ADDR_NARR + BitVec.ofNat 64 (32 * 134) := (hs1pr .x22 (by simp)).trans h22
  have hblkSt := symRun_reloc bsTopSibStSym bsIndepTopSibSt (CodeAt.sub hc.bgsSign 140 3 (by decide)) s1 hs1pc
    (by dsimp only [Result.obligs, Oblig.all, bsTopSibStSym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs1_22]; decide)
  set s2 := bsTopSibStSym.res.st.toState s1 (bsTopSibStSym.res.pc.eval s1 + ((base + 0x230#64) - 0x1000#64))
  have hs2pc : s2.pc = base + 0x23c#64 := by
    rw [SymState.toState_pc]; dsimp only [bsTopSibStSym.res, E.eval]
    exact bv_reloc_off base 0x230#64 0x100c#64 0x23c#64 (by decide)
  have hs2pr1 : RegsPreserved [] s1 s2 := regsPreserved_of_sym bsPresTopSibSt s1 _
  have hs2m1 : MemEqOutside [(0x2000 + 32 * 137, 0x2000 + 32 * 137 + 24)] s1 s2 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [bsTopSibStSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; rw [hs1_22]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> simp [ADDR_NARR] at h)
  have hs2m : MemEqOutside [(0x2000 + 32 * 137, 0x2000 + 32 * 137 + 24)] s s2 :=
    (sgMemEq_nil_weaken hs1m).trans hs2m1
  have hs2_sib : NodeAt s2 (ADDR_NARR + BitVec.ofNat 64 (32 * 137)) (top2.getD sibIdx 0) := by
    have h96 : ADDR_NARR + BitVec.ofNat 64 (32 * 134) + 96#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 137) := by decide
    have h104 : ADDR_NARR + BitVec.ofNat 64 (32 * 134) + 104#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 137) + 8#64 := by decide
    have h112 : ADDR_NARR + BitVec.ofNat 64 (32 * 134) + 112#64 = ADDR_NARR + BitVec.ofNat 64 (32 * 137) + 16#64 := by decide
    refine ⟨?_, ?_, ?_⟩
    · rw [SymState.toState_getMem]; dsimp only [bsTopSibStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_22]; decide),
          sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_22]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_22]; exact h96.symm)]; exact hs1_6
    · rw [SymState.toState_getMem]; dsimp only [bsTopSibStSym.res]
      rw [sgMemEval_cons_ne (by dsimp only [Addr.eval, E.eval]; rw [hs1_22]; decide),
          sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_22]; exact h104.symm)]; exact hs1_7
    · rw [SymState.toState_getMem]; dsimp only [bsTopSibStSym.res]
      rw [sgMemEval_cons_eq (by dsimp only [Addr.eval, E.eval]; rw [hs1_22]; exact h112.symm)]; exact hs1_28
  have hs2_23 : s2.getReg .x23 = ADDR_BGS_TOP := (hs2pr1 .x23 (by simp)).trans ((hs1pr .x23 (by simp)).trans h23)
  have hblkRet := symRun_reloc bsRetLdSym bsIndepRetLd (CodeAt.sub hc.bgsSign 143 6 (by decide)) s2 hs2pc
    (by dsimp only [Result.obligs, Oblig.all, bsRetLdSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs2_23]; decide)
  set s3 := bsRetLdSym.res.st.toState s2 (bsRetLdSym.res.pc.eval s2 + ((base + 0x23c#64) - 0x1000#64))
  have hs3pc : s3.pc = base + 0x254#64 := by
    rw [SymState.toState_pc]; dsimp only [bsRetLdSym.res, E.eval]
    exact bv_reloc_off base 0x23c#64 0x1018#64 0x254#64 (by decide)
  have hs3pr2 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15] s2 s3 := regsPreserved_of_sym bsPresRetLd s2 _
  have hs3m2 : MemEqOutside [] s2 s3 := memEqOutside_of_sym_empty bsMemRetLd s2 _
  have hs2_top2 := htop2.of_memEqOutside hs2m (by decide) (fun r hr => by simp at hr; subst hr; left; decide)
  have ht0 := hs2_top2.2 0 (by decide)
  have ht1 := hs2_top2.2 1 (by decide)
  have hs3_10 : s3.getReg .x10 = nodeLo0 (top2.getD 0 0) := by
    rw [SymState.toState_getReg]; dsimp only [bsRetLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs2_23]; simpa using ht0.1
  have hs3_11 : s3.getReg .x11 = nodeLo1 (top2.getD 0 0) := by
    rw [SymState.toState_getReg]; dsimp only [bsRetLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs2_23]; simpa using ht0.2.1
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (top2.getD 0 0)) := by
    rw [SymState.toState_getReg]; dsimp only [bsRetLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs2_23]; simpa using ht0.2.2
  have hs3_13 : s3.getReg .x13 = nodeLo0 (top2.getD 1 0) := by
    rw [SymState.toState_getReg]; dsimp only [bsRetLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs2_23]; simpa using ht1.1
  have hs3_14 : s3.getReg .x14 = nodeLo1 (top2.getD 1 0) := by
    rw [SymState.toState_getReg]; dsimp only [bsRetLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs2_23]; simpa [BitVec.add_assoc] using ht1.2.1
  have hs3_15 : s3.getReg .x15 = BitVec.ofNat 64 (nodeHiBit (top2.getD 1 0)) := by
    rw [SymState.toState_getReg]; dsimp only [bsRetLdSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs2_23]; simpa [BitVec.add_assoc] using ht1.2.2
  have hs3_sp : s3.getReg .x2 = sp' := (hs3pr2 .x2 (by simp)).trans ((hs2pr1 .x2 (by simp)).trans ((hs1pr .x2 (by simp)).trans hsp_s))
  have hs3_frame : bsFrameSaved s0 s3 sp' :=
    bsFrameSaved_of_memEq (by omega) (bsFrameSaved_of_memEq (by omega) hframe hs2m (fun r hr => by simp at hr; subst hr; left; omega))
      hs3m2 (by simp)
  have hval_e : ∀ c : Nat, c ≤ 72 → c % 8 = 0 → accessValid (sp' + BitVec.ofNat 64 c) 8 = true := fun c hc hc8 =>
    bgsAccessValid8 (by rw [hsp'_off c hc]; omega) (by rw [hsp'_off c hc]; omega)
  have hblkEA := symRun_reloc bsEpilASym bsIndepEpilA (CodeAt.sub hc.bgsSign 149 5 (by decide)) s3 hs3pc
    (by dsimp only [Result.obligs, Oblig.all, bsEpilASym.res, Oblig.holds, Addr.eval, E.eval]
        rw [hs3_sp, BitVec.add_zero]
        exact ⟨hval_e 32 (by decide) rfl, hval_e 24 (by decide) rfl, hval_e 16 (by decide) rfl,
               hval_e 8 (by decide) rfl, bgsAccessValid8 (by omega) (by omega)⟩)
  set s4 := bsEpilASym.res.st.toState s3 (bsEpilASym.res.pc.eval s3 + ((base + 0x254#64) - 0x1000#64))
  have hs4pc : s4.pc = base + 0x268#64 := by
    rw [SymState.toState_pc]; dsimp only [bsEpilASym.res, E.eval]
    exact bv_reloc_off base 0x254#64 0x1014#64 0x268#64 (by decide)
  have hs4pr3 : RegsPreserved [.x1, .x8, .x9, .x18, .x19] s3 s4 := regsPreserved_of_sym bsPresEpilA s3 _
  have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bsMemEpilA s3 _
  have hs4_sp : s4.getReg .x2 = sp' := (hs4pr3 .x2 (by simp)).trans hs3_sp
  have hs4_frame : bsFrameSaved s0 s4 sp' := bsFrameSaved_of_memEq (by omega) hs3_frame hs4m3 (by simp)
  have hblkEB := symRun_reloc bsEpilBSym bsIndepEpilB (CodeAt.sub hc.bgsSign 154 6 (by decide)) s4 hs4pc
    (by dsimp only [Result.obligs, Oblig.all, bsEpilBSym.res, Oblig.holds, Addr.eval, E.eval]; rw [hs4_sp]
        exact ⟨hval_e 72 (by decide) rfl, hval_e 64 (by decide) rfl, hval_e 56 (by decide) rfl,
               hval_e 48 (by decide) rfl, hval_e 40 (by decide) rfl⟩)
  set s5 := bsEpilBSym.res.st.toState s4 (bsEpilBSym.res.pc.eval s4 + ((base + 0x268#64) - 0x1000#64))
  have hs5pc : s5.pc = base + 0x280#64 := by
    rw [SymState.toState_pc]; dsimp only [bsEpilBSym.res, E.eval]
    exact bv_reloc_off base 0x268#64 0x1018#64 0x280#64 (by decide)
  have hs5pr4 : RegsPreserved [.x2, .x20, .x21, .x22, .x23, .x24] s4 s5 := regsPreserved_of_sym bsPresEpilB s4 _
  have hs5m4 : MemEqOutside [] s4 s5 := memEqOutside_of_sym_empty bsMemEpilB s4 _
  have hret := Steps.of_ret hc.bgsSign 160 rfl s5 hs5pc
  set t := s5.setPC (s5.getReg .x1 &&& ~~~1#64)
  have hs4_1 : s4.getReg .x1 = s0.getReg .x1 := by
    rw [SymState.toState_getReg]; dsimp only [bsEpilASym.res, RegFile.get, E.eval, Addr.eval]; rw [hs3_sp]; exact hs3_frame.1
  have ht_sp : t.getReg .x2 = sp := by
    dsimp only [t]; rw [MachineState.getReg_setPC, SymState.toState_getReg]
    dsimp only [bsEpilBSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs4_sp, hsp', BitVec.add_assoc]
    rw [show (0xffffffffffffffb0#64 + 80#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have ht_pr : RegsPreserved callerClob s0 t := by
    intro r hr
    have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨
        r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
      revert hr; cases r <;> decide
    dsimp only [t]; rw [MachineState.getReg_setPC]
    rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [MachineState.getReg]
    · rw [← MachineState.getReg_setPC (s := s5) (r := .x2)]; exact ht_sp.trans hsp0.symm
    · exact (hs5pr4 .x3 (by simp)).trans ((hs4pr3 .x3 (by simp)).trans ((hs3pr2 .x3 (by simp)).trans ((hs2pr1 .x3 (by simp)).trans ((hs1pr .x3 (by simp)).trans h3))))
    · exact (hs5pr4 .x4 (by simp)).trans ((hs4pr3 .x4 (by simp)).trans ((hs3pr2 .x4 (by simp)).trans ((hs2pr1 .x4 (by simp)).trans ((hs1pr .x4 (by simp)).trans h4))))
    · rw [hs5pr4 .x8 (by simp), SymState.toState_getReg]; dsimp only [bsEpilASym.res, RegFile.get, E.eval, Addr.eval]; rw [hs3_sp]; exact hs3_frame.2.1
    · rw [hs5pr4 .x9 (by simp), SymState.toState_getReg]; dsimp only [bsEpilASym.res, RegFile.get, E.eval, Addr.eval]; rw [hs3_sp]; exact hs3_frame.2.2.1
    · rw [hs5pr4 .x18 (by simp), SymState.toState_getReg]; dsimp only [bsEpilASym.res, RegFile.get, E.eval, Addr.eval]; rw [hs3_sp]; exact hs3_frame.2.2.2.1
    · rw [hs5pr4 .x19 (by simp), SymState.toState_getReg]; dsimp only [bsEpilASym.res, RegFile.get, E.eval, Addr.eval]; rw [hs3_sp]; exact hs3_frame.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bsEpilBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs4_sp]; exact hs4_frame.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bsEpilBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs4_sp]; exact hs4_frame.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bsEpilBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs4_sp]; exact hs4_frame.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bsEpilBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs4_sp]; exact hs4_frame.2.2.2.2.2.2.2.2.1
    · rw [SymState.toState_getReg]; dsimp only [bsEpilBSym.res, RegFile.get, E.eval, Addr.eval]; rw [hs4_sp]; exact hs4_frame.2.2.2.2.2.2.2.2.2
    · exact (hs5pr4 .x25 (by simp)).trans ((hs4pr3 .x25 (by simp)).trans ((hs3pr2 .x25 (by simp)).trans ((hs2pr1 .x25 (by simp)).trans ((hs1pr .x25 (by simp)).trans h25))))
    · exact (hs5pr4 .x26 (by simp)).trans ((hs4pr3 .x26 (by simp)).trans ((hs3pr2 .x26 (by simp)).trans ((hs2pr1 .x26 (by simp)).trans ((hs1pr .x26 (by simp)).trans h26))))
    · exact (hs5pr4 .x27 (by simp)).trans ((hs4pr3 .x27 (by simp)).trans ((hs3pr2 .x27 (by simp)).trans ((hs2pr1 .x27 (by simp)).trans ((hs1pr .x27 (by simp)).trans h27))))
  have htm_tail : MemEqOutside [] s2 t :=
    (hs3m2.trans hs4m3).trans (hs5m4.trans (fun _ _ => by dsimp only [t]; rw [MachineState.getMem_setPC]))
  have hret_r : ∀ r, r ∈ [.x10, .x11, .x12, .x13, .x14, .x15] → t.getReg r = s3.getReg r := fun r hr => by
    dsimp only [t]; rw [MachineState.getReg_setPC]
    rcases (by revert hr; cases r <;> decide : r = .x10 ∨ r = .x11 ∨ r = .x12 ∨ r = .x13 ∨ r = .x14 ∨ r = .x15)
      with rfl | rfl | rfl | rfl | rfl | rfl <;> exact (hs5pr4 _ (by simp)).trans (hs4pr3 _ (by simp))
  refine ⟨t, (((((hblkLd.trans hblkSt).trans hblkRet).trans hblkEA).trans hblkEB).trans hret),
    by dsimp only [t, MachineState.setPC]; rw [hs5pr4 .x1 (by simp), hs4_1],
    ht_pr, ht_sp,
    (hret_r .x10 (by simp)).trans hs3_10, (hret_r .x11 (by simp)).trans hs3_11, (hret_r .x12 (by simp)).trans hs3_12,
    (hret_r .x13 (by simp)).trans hs3_13, (hret_r .x14 (by simp)).trans hs3_14, (hret_r .x15 (by simp)).trans hs3_15,
    hs2_sib.of_memEqOutside htm_tail (by simp) (by simp) (by simp),
    hs2m.trans (sgMemEq_nil_weaken htm_tail)⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignMerkle
