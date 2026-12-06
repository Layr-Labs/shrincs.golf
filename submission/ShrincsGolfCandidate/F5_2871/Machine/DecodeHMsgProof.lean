import ShrincsGolfCandidate.F5_2871.Machine.UnrankProof

namespace ShrincsGolfCandidate.F5_2871.Machine.CommonSub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.OccOwner
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 4: `decode_hmsg` (`CODE_decode_hmsg`, 60 insns)

    `[0..12]` prologue (`tp = ra`, `pos`, `uInit`, `owners[0]`), `[13..21]` edges/owners loop,
    `[22..23]` `edge11`, `[24..30]` `a7 = w2 % BGS_M2` and round-0 arguments, `[31]` call `dec_dig`,
    `[32..33]` round-1 setup, `[34..48]` GL loop (rounds 1..4, 6..7, reload `a7 = w3 % BGS_M3` when
    `a2` reaches `0x1400`, rounds 8..10), `[49..52]` round 5, `[53..56]` round 11 with `ra = tp`, falling
    into `dec_dig` (`[57..59]`: `a1 = a7 % t2; a7 = a7 / t2; j unrank_shape`).
    ============================================================================ -/

/-- Decoded `HMsgDecoded` state in RAM (`0x1100..0x1500`). -/
def DecodedInMem (s : MachineState) (d : HMsgDecoded) : Prop :=
  s.getMem ADDR_POS = BitVec.ofNat 64 d.pos.val ∧
  s.getMem ADDR_UINIT = BitVec.ofNat 64 d.uInit.val ∧
  (∀ r : Fin 11, s.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * r.val)) = BitVec.ofNat 64 (d.edges11 r).val) ∧
  s.getMem (ADDR_EDGES + 88#64) = BitVec.ofNat 64 d.edge11.val ∧
  (∀ ri : Fin 12, s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val)) = BitVec.ofNat 64 (bgsOwner d ri).addr) ∧
  (∀ j : Fin 4, s.getMem (ADDR_DIGS + BitVec.ofNat 64 (8 * j.val)) = BitVec.ofNat 64 (r0Digit d.rk0 j)) ∧
  (∀ (ri : Fin 12) (_h0 : ri.val ≠ 0) (_h5 : ri.val ≠ 5) (_h11 : ri.val ≠ 11) (j : Fin 4),
    s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j.val)) =
      BitVec.ofNat 64 (rglDigit (d.rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩) j)) ∧
  (∀ j : Fin 5, s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * 5 + 8 * j.val)) = BitVec.ofNat 64 (rgDigit d.rkG5 j)) ∧
  (∀ j : Fin 4, s.getMem (ADDR_DIGS + BitVec.ofNat 64 (64 * 11 + 8 * j.val)) = BitVec.ofNat 64 (rlDigit d.rkL j))

theorem DecodedInMem.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {d : HMsgDecoded} (hd : DecodedInMem s d) (hm : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1100 ∨ 0x1500 ≤ rng.1) : DecodedInMem t d := by
  have hget : ∀ a : Word, 0x1100 ≤ a.toNat → a.toNat < 0x1500 → t.getMem a = s.getMem a := fun a h1 h2 =>
    hm a (fun rng hrng => by rcases hdisj rng hrng with h | h <;> omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hget _ (by decide) (by decide)]; exact hd.1
  · rw [hget _ (by decide) (by decide)]; exact hd.2.1
  · intro r; rw [hget _ (by simp [ADDR_EDGES, BitVec.toNat_add]; omega)
      (by have := r.isLt; simp [ADDR_EDGES, BitVec.toNat_add]; omega)]; exact hd.2.2.1 r
  · rw [hget _ (by decide) (by decide)]; exact hd.2.2.2.1
  · intro ri; rw [hget _ (by simp [ADDR_OWNERS, BitVec.toNat_add]; omega)
      (by have := ri.isLt; simp [ADDR_OWNERS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.1 ri
  · intro j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.2.1 j
  · intro ri h0 h5 h11 j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := ri.isLt; have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]
    exact hd.2.2.2.2.2.2.1 ri h0 h5 h11 j
  · intro j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.2.2.2.1 j
  · intro j; rw [hget _ (by simp [ADDR_DIGS, BitVec.toNat_add]; omega)
      (by have := j.isLt; simp [ADDR_DIGS, BitVec.toNat_add]; omega)]; exact hd.2.2.2.2.2.2.2.2 j

private def decBlkPro : List (BitVec 32) := CODE_decode_hmsg.take 13
private def decBlkEdge : List (BitVec 32) := (CODE_decode_hmsg.drop 13).take 9
private def decBlkW2a : List (BitVec 32) := (CODE_decode_hmsg.drop 22).take 2
private def decBlkW2b : List (BitVec 32) := (CODE_decode_hmsg.drop 24).take 7
private def decBlkR1 : List (BitVec 32) := (CODE_decode_hmsg.drop 32).take 2
private def decBlkGlHd : List (BitVec 32) := (CODE_decode_hmsg.drop 34).take 1
private def decBlkGlA : List (BitVec 32) := (CODE_decode_hmsg.drop 36).take 4
private def decBlkGlSkip : List (BitVec 32) := (CODE_decode_hmsg.drop 40).take 1
private def decBlkGlB : List (BitVec 32) := (CODE_decode_hmsg.drop 41).take 2
private def decBlkGlRl : List (BitVec 32) := (CODE_decode_hmsg.drop 43).take 4
private def decBlkGlC : List (BitVec 32) := (CODE_decode_hmsg.drop 47).take 2
private def decBlkR5 : List (BitVec 32) := (CODE_decode_hmsg.drop 49).take 3
private def decBlkR11 : List (BitVec 32) := (CODE_decode_hmsg.drop 53).take 4
private def decBlkDig : List (BitVec 32) := (CODE_decode_hmsg.drop 57).take 3

shrincs_block decSymPro := symRun {} decBlkPro 0x1000#64 16
shrincs_block decSymEdge := symRun {} decBlkEdge 0x1000#64 12
shrincs_block decSymW2a := symRun {} decBlkW2a 0x1000#64 4
shrincs_block decSymW2b := symRun {} decBlkW2b 0x1000#64 10
shrincs_block decSymR1 := symRun {} decBlkR1 0x1000#64 4
shrincs_block decSymGlHd := symRun {} decBlkGlHd 0x1000#64 3
shrincs_block decSymGlA := symRun {} decBlkGlA 0x1000#64 6
shrincs_block decSymGlSkip := symRun {} decBlkGlSkip 0x1000#64 3
shrincs_block decSymGlB := symRun {} decBlkGlB 0x1000#64 4
shrincs_block decSymGlRl := symRun {} decBlkGlRl 0x1000#64 6
shrincs_block decSymGlC := symRun {} decBlkGlC 0x1000#64 4
shrincs_block decSymR5 := symRun {} decBlkR5 0x1000#64 5
shrincs_block decSymR11 := symRun {} decBlkR11 0x1000#64 6
shrincs_block decSymDig := symRun {} decBlkDig 0x1000#64 5

private theorem decIndepPro : allPcIndep decBlkPro = true := by decide
private theorem decIndepEdge : allPcIndep decBlkEdge = true := by decide
private theorem decIndepW2a : allPcIndep decBlkW2a = true := by decide
private theorem decIndepW2b : allPcIndep decBlkW2b = true := by decide
private theorem decIndepR1 : allPcIndep decBlkR1 = true := by decide
private theorem decIndepGlHd : allPcIndep decBlkGlHd = true := by decide
private theorem decIndepGlA : allPcIndep decBlkGlA = true := by decide
private theorem decIndepGlSkip : allPcIndep decBlkGlSkip = true := by decide
private theorem decIndepGlB : allPcIndep decBlkGlB = true := by decide
private theorem decIndepGlRl : allPcIndep decBlkGlRl = true := by decide
private theorem decIndepGlC : allPcIndep decBlkGlC = true := by decide
private theorem decIndepR5 : allPcIndep decBlkR5 = true := by decide
private theorem decIndepR11 : allPcIndep decBlkR11 = true := by decide
private theorem decIndepDig : allPcIndep decBlkDig = true := by decide

private theorem decMemNilW2b : decSymW2b.res.st.mem = [] := rfl
private theorem decMemNilR1 : decSymR1.res.st.mem = [] := rfl
private theorem decMemNilGlHd : decSymGlHd.res.st.mem = [] := rfl
private theorem decMemNilGlA : decSymGlA.res.st.mem = [] := rfl
private theorem decMemNilGlSkip : decSymGlSkip.res.st.mem = [] := rfl
private theorem decMemNilGlB : decSymGlB.res.st.mem = [] := rfl
private theorem decMemNilGlRl : decSymGlRl.res.st.mem = [] := rfl
private theorem decMemNilGlC : decSymGlC.res.st.mem = [] := rfl
private theorem decMemNilR5 : decSymR5.res.st.mem = [] := rfl
private theorem decMemNilR11 : decSymR11.res.st.mem = [] := rfl
private theorem decMemNilDig : decSymDig.res.st.mem = [] := rfl

def decodeHMsgClob : List Reg :=
  [.x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Registers written after the prologue (`tp` keeps the caller's `ra` from there on). -/
private def decMidClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30]

private theorem bv_bne_false {a b : Nat} (h : a = b) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = false := by subst h; simp

private theorem bv_bne_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = true := by
  simp only [bne_iff_ne, ne_eq]
  intro heq; apply h
  have := congrArg BitVec.toNat heq
  rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this

private theorem decRetAlign {image : Image} {base : Word}
    (hcodeD : CodeAt image base CODE_decode_hmsg) (idx : Nat) (hidx : idx < CODE_decode_hmsg.length) :
    (base + BitVec.ofNat 64 (4 * idx)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * idx) := by
  have hbase_al := hcodeD.2.1; have hbase_hi := hcodeD.2.2.1
  have hlo : (base + BitVec.ofNat 64 (4 * idx)).toNat % 2 = 0 := by
    have h1 : 4 * idx < 2 ^ 64 := by have : CODE_decode_hmsg.length = 60 := rfl; omega
    have hsum : base.toNat + 4 * idx < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hsum]; omega
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, hbit, decide_true, Bool.true_and]
  cases bit with
  | zero =>
    simp only [Nat.testBit_zero, Nat.one_mod, decide_true, Bool.not_true, Bool.and_false]
    rw [BitVec.getLsbD, Nat.testBit_zero, hlo]; rfl
  | succ k' =>
    have h0 : Nat.testBit 1 (k' + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k'); simp at this; omega)]; rfl
    simp [h0]

private theorem decodeHMsg_rkGL_lt5 (ans : BitVec 256) (ri : Fin 12)
    (_h0 : ri.val ≠ 0) (hlt5 : ri.val < 5) :
    ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; split <;> omega⟩).val =
      (((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0 / BGS_NGL ^ (ri.val - 1)) % BGS_NGL := by
  simp only [decodeHMsg, decodeHMsgWords, unpackW2, glRankIdx, hlt5, ↓reduceIte,
    show ri.val - 1 < 6 by omega, ↓reduceDIte]

private theorem decodeHMsg_rkGL_lt8 (ans : BitVec 256) (ri : Fin 12)
    (_h5 : ri.val ≠ 5) (hge5 : ¬ (ri.val < 5)) (hlt8 : ri.val < 8) :
    ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; split <;> omega⟩).val =
      (((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0 / BGS_NGL ^ (ri.val - 2)) % BGS_NGL := by
  simp only [decodeHMsg, decodeHMsgWords, unpackW2, glRankIdx, hge5, ↓reduceIte,
    show ri.val - 2 < 6 by omega, ↓reduceDIte]

private theorem decodeHMsg_rkGL_ge8 (ans : BitVec 256) (ri : Fin 12)
    (h11 : ri.val ≠ 11) (hge8 : ¬ (ri.val < 8)) :
    ((decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩).val =
      (((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ (ri.val - 8)) % BGS_NGL := by
  have hge5 : ¬ (ri.val < 5) := by omega
  simp only [decodeHMsg, decodeHMsgWords, unpackW3, glRankIdx, hge5, ↓reduceIte,
    show ¬ (ri.val - 2 < 6) by omega, ↓reduceDIte, show ri.val - 2 - 6 = ri.val - 8 by omega]



private theorem decodeHMsg_pos (ans : BitVec 256) :
    (decodeHMsg ans).pos.val = (ans.extractLsb' 0 64).toNat % BGS_POS := rfl

private theorem decodeHMsg_uInit (ans : BitVec 256) :
    (decodeHMsg ans).uInit.val = ((ans.extractLsb' 64 64).toNat / 2 ^ 47) % BGS_U := rfl

private theorem decodeHMsg_edges11 (ans : BitVec 256) (r : Fin 11) :
    ((decodeHMsg ans).edges11 r).val = ((ans.extractLsb' 64 64).toNat / 2 ^ (4 * r.val)) % 16 := rfl

private theorem decodeHMsg_edge11 (ans : BitVec 256) :
    (decodeHMsg ans).edge11.val = ((ans.extractLsb' 64 64).toNat / 2 ^ 44) % 8 := rfl

private theorem decodeHMsg_rk0 (ans : BitVec 256) :
    (decodeHMsg ans).rk0.val = ((ans.extractLsb' 128 64).toNat % BGS_M2) % BGS_N0 := rfl

private theorem decodeHMsg_rkG5 (ans : BitVec 256) :
    (decodeHMsg ans).rkG5.val = ((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ 3 % BGS_NG := rfl

private theorem decodeHMsg_rkL (ans : BitVec 256) :
    (decodeHMsg ans).rkL.val = ((ans.extractLsb' 192 64).toNat % BGS_M3) / (BGS_NGL ^ 3 * BGS_NG) % BGS_NL := rfl


/-- Value of `a7` when the GL loop starts round `r` (`r = 11`: the value round 5 starts from). -/
private def glV (ans : BitVec 256) (r : Nat) : Nat :=
  if r < 8 then ((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0 / BGS_NGL ^ glRankIdx r
  else ((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ (r - 8)

/-- Round after GL round `r` (round 5 is skipped by the loop). -/
private def glNext (r : Nat) : Nat := if r = 4 then 6 else r + 1

private theorem glV_lt (ans : BitVec 256) (r : Nat) : glV ans r < 2 ^ 64 := by
  unfold glV; split
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _)))
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _))

private theorem glV_next (ans : BitVec 256) (r : Nat) (hr1 : 1 ≤ r) (hr10 : r ≤ 10) (_hr5 : r ≠ 5)
    (hr7 : r ≠ 7) : glV ans (glNext r) = glV ans r / BGS_NGL := by
  have key : ∀ (x a b : Nat), b = a + 1 → x / BGS_NGL ^ b = x / BGS_NGL ^ a / BGS_NGL := by
    intro x a b hb; subst hb; rw [Nat.div_div_eq_div_mul, pow_succ]
  unfold glV glNext glRankIdx
  split_ifs <;> first | (exfalso; omega) | exact key _ _ _ (by omega)

private theorem glV_eight (ans : BitVec 256) :
    glV ans (glNext 7) = (ans.extractLsb' 192 64).toNat % BGS_M3 := by
  simp [glV, glNext]

private theorem decodeHMsg_rkGL_glV (ans : BitVec 256) (ri : Fin 12)
    (h0 : ri.val ≠ 0) (h5 : ri.val ≠ 5) (h11 : ri.val ≠ 11) :
    (decodeHMsg ans).rkGL ⟨glRankIdx ri.val, by unfold glRankIdx; have := ri.isLt; split <;> omega⟩ =
      ⟨glV ans ri.val % BGS_NGL, Nat.mod_lt _ (by decide)⟩ := by
  apply Fin.ext
  show _ = glV ans ri.val % BGS_NGL
  by_cases hlt5 : ri.val < 5
  · rw [decodeHMsg_rkGL_lt5 ans ri h0 hlt5]
    unfold glV glRankIdx; rw [if_pos (by omega), if_pos hlt5]
  · by_cases hlt8 : ri.val < 8
    · rw [decodeHMsg_rkGL_lt8 ans ri h5 hlt5 hlt8]
      unfold glV glRankIdx; rw [if_pos hlt8, if_neg hlt5]
    · rw [decodeHMsg_rkGL_ge8 ans ri h11 hlt8]
      unfold glV; rw [if_neg hlt8]

/-- Edges/owners loop (`[13..21]`, `rem` iterations from round `r`). -/
private theorem dec_edges_loop {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_decode_hmsg) (d : HMsgDecoded) (w1 : Word)
    (he : ∀ r : Fin 11, (d.edges11 r).val = (w1.toNat / 2 ^ (4 * r.val)) % 16) :
    ∀ (rem r : Nat) (_hr : r + rem = 11) (_hpos : 0 < rem) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 13) →
      s.getReg .x6 = w1 >>> (4 * r) →
      s.getReg .x28 = BitVec.ofNat 64 (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr →
      s.getReg .x29 = BitVec.ofNat 64 (0x1110 + 8 * r) →
      s.getReg .x10 = 4456#64 →
      ∃ t,
        Steps image s (9 * rem) (9 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x6 = w1 >>> 44 ∧
        t.getReg .x29 = BitVec.ofNat 64 (0x1110 + 88) ∧
        (∀ (k : Nat) (_hk1 : r ≤ k) (hk2 : k < 11),
          t.getMem (BitVec.ofNat 64 (0x1110 + 8 * k)) = BitVec.ofNat 64 (d.edges11 ⟨k, hk2⟩).val ∧
          t.getMem (BitVec.ofNat 64 (0x1170 + 8 * (k + 1))) =
            BitVec.ofNat 64 (bgsOwner d ⟨k + 1, by unfold BGS_ROUNDS; omega⟩).addr) ∧
        RegsPreserved [.x6, .x11, .x28, .x29] s t ∧
        MemEqOutside [(0x1110 + 8 * r, 0x1110 + 88), (0x1170 + 8 * (r + 1), 0x1170 + 96)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ hpos; omega
  | succ m ih =>
    intro r hr _ s hpc h6 h28 h29 h10
    have hsubE : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) decBlkEdge := by
      simpa [decBlkEdge] using CodeAt.sub hcode 13 9 (by decide)
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have ha104 : BitVec.ofNat 64 (0x1110 + 8 * r) + 104#64 = BitVec.ofNat 64 (0x1170 + 8 * (r + 1)) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hoblE : decSymEdge.res.obligs s := by
      simp only [Result.obligs, decSymEdge.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        h29, BitVec.add_zero, ha104, and_true, true_and]
      refine ⟨?_, ?_⟩ <;> apply accessValid_of_nat <;>
        (simp only [MEMORY_BYTES, BitVec.toNat_ofNat]; omega)
    have hstE := symRun_reloc decSymEdge decIndepEdge hsubE s hpc hoblE
    set s1 := decSymEdge.res.st.toState s (decSymEdge.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 13)) - 0x1000#64)) with hs1
    have hregE : RegsPreserved [.x6, .x11, .x28, .x29] s s1 := SymState.regsPreserved (by decide) s _
    have hmemE_out : MemEqOutside [(0x1110 + 8 * r, 0x1110 + 8 * (r + 1)),
                                   (0x1170 + 8 * (r + 1), 0x1170 + 8 * (r + 2))] s s1 := by
      rw [hs1]; apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h0 := ha (0x1110 + 8 * r, 0x1110 + 8 * (r + 1)) (by simp)
      have h1 := ha (0x1170 + 8 * (r + 1), 0x1170 + 8 * (r + 2)) (by simp)
      simp only [decSymEdge.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (intro heq; simp only [Addr.eval, E.eval, h29, BitVec.add_zero, ha104] at heq
         have := congrArg BitVec.toNat heq
         rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)
    have hneEO : BitVec.ofNat 64 (0x1110 + 8 * r) ≠ BitVec.ofNat 64 (0x1170 + 8 * (r + 1)) := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have hedgeVal : (w1 >>> (4 * r)) &&& 15#64 = BitVec.ofNat 64 (d.edges11 ⟨r, by omega⟩).val := by
      apply BitVec.eq_of_toNat_eq
      rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, bv_and_mask_toNat _ 4 (by decide),
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 4 = 16 from rfl, ← he ⟨r, by omega⟩,
        bv_ofNat_toNat_of_lt (by have := (d.edges11 ⟨r, by omega⟩).isLt; omega)]
    have hnextOw : (((BitVec.ofNat 64 (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr &&& 15#64) <<< 4) |||
        ((w1 >>> (4 * r)) &&& 15#64)) =
        BitVec.ofNat 64 (bgsOwner d ⟨r + 1, by unfold BGS_ROUNDS; omega⟩).addr := by
      rw [hedgeVal, bgsOwner_succ d ⟨r, by omega⟩, Owner.shift_addr]
      have how_lt : (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr < 256 := Owner.addr_lt _
      have hmask : BitVec.ofNat 64 (bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr &&& 15#64 =
          BitVec.ofNat 64 ((bgsOwner d ⟨r, by unfold BGS_ROUNDS; omega⟩).addr % 16) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, bv_and_mask_toNat _ 4 (by decide),
          bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; rfl
      rw [hmask, BitVec.or_comm, bv_or_shift_eq_add (d.edges11 ⟨r, by omega⟩).isLt (by decide) (by omega)]
      congr 1; ring
    have hs1_edge : s1.getMem (BitVec.ofNat 64 (0x1110 + 8 * r)) = BitVec.ofNat 64 (d.edges11 ⟨r, by omega⟩).val := by
      rw [hs1, SymState.toState_getMem]; simp only [decSymEdge.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h6, h29, BitVec.add_zero, ha104, if_neg hneEO, hneEO, ↓reduceIte, hedgeVal]
    have hs1_ow : s1.getMem (BitVec.ofNat 64 (0x1170 + 8 * (r + 1))) =
        BitVec.ofNat 64 (bgsOwner d ⟨r + 1, by unfold BGS_ROUNDS; omega⟩).addr := by
      rw [hs1, SymState.toState_getMem]; simp only [decSymEdge.res, memEval, Addr.eval, E.eval, BinOp.eval,
        h6, h28, h29, hsh4, BitVec.add_zero, ha104, ↓reduceIte, hnextOw]
    have hs1_6 : s1.getReg .x6 = w1 >>> (4 * (r + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymEdge.res, RegFile.get, E.eval, BinOp.eval, h6, hsh4]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (bgsOwner d ⟨r + 1, by unfold BGS_ROUNDS; omega⟩).addr := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymEdge.res, RegFile.get, E.eval, BinOp.eval,
        h6, h28, hsh4, hnextOw]
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (0x1110 + 8 * (r + 1)) := by
      rw [hs1, SymState.toState_getReg]; simp only [decSymEdge.res, RegFile.get, E.eval, BinOp.eval, h29, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    cases m with
    | zero =>
      have hr10 : r = 10 := by omega
      have hcf : (BitVec.ofNat 64 (0x1110 + 8 * r) + 8#64 != 4456#64) = false := by
        rw [bv_ofNat_add]; exact bv_bne_false (by omega)
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hs1, SymState.toState_pc, decSymEdge.res, E.eval, BinOp.eval, CmpOp.eval,
          h29, h10, hcf, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨s1, Steps.of_eq hstE (by decide) (by decide), hs1_pc,
        by simpa [hr10] using hs1_6, by simpa [hr10] using hs1_29, ?_, hregE, ?_⟩
      · intro k hk1 hk2
        have hkr : k = r := by omega
        subst hkr; exact ⟨hs1_edge, hs1_ow⟩
      · exact hmemE_out.mono (fun a ha rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl
          · have h0 := ha (0x1110 + 8 * r, 0x1110 + 88) (by simp); dsimp only at h0 ⊢; omega
          · have h1 := ha (0x1170 + 8 * (r + 1), 0x1170 + 96) (by simp); dsimp only at h1 ⊢; omega)
    | succ m' =>
      have hct : (BitVec.ofNat 64 (0x1110 + 8 * r) + 8#64 != 4456#64) = true := by
        rw [bv_ofNat_add]; exact bv_bne_true (by omega) (by omega) (by omega)
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
        simp only [hs1, SymState.toState_pc, decSymEdge.res, E.eval, BinOp.eval, CmpOp.eval,
          h29, h10, hct, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstT, htpc, ht6, ht29, htmem, hreg1T, hmem1T⟩ :=
        ih (r + 1) (by omega) (by omega) s1 hs1_pc hs1_6 hs1_28 hs1_29
          (by rw [hregE .x10 (by decide), h10])
      refine ⟨t, Steps.of_eq (hstE.trans hstT) (by simp [decSymEdge.res]; omega)
          (by simp [decSymEdge.res]; omega), htpc, ht6, ht29, ?_,
        hregE.trans hreg1T (fun _ h => h) (fun _ h => h), ?_⟩
      · intro k hk1 hk2
        by_cases hkr : k = r
        · subst hkr
          refine ⟨?_, ?_⟩
          · rw [hmem1T _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;>
                (dsimp only; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
            exact hs1_edge
          · rw [hmem1T _ (fun rng hrng => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;>
                (dsimp only; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
            exact hs1_ow
        · exact htmem k (by omega) hk2
      · refine (hmemE_out.mono ?_).trans (hmem1T.mono ?_)
        · intro a ha rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl
          · have h0 := ha (0x1110 + 8 * r, 0x1110 + 88) (by simp); dsimp only at h0 ⊢; omega
          · have h1 := ha (0x1170 + 8 * (r + 1), 0x1170 + 96) (by simp); dsimp only at h1 ⊢; omega
        · intro a ha rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng; rcases hrng with rfl | rfl
          · have h0 := ha (0x1110 + 8 * r, 0x1110 + 88) (by simp); dsimp only at h0 ⊢; omega
          · have h1 := ha (0x1170 + 8 * (r + 1), 0x1170 + 96) (by simp); dsimp only at h1 ⊢; omega

/-- `dec_dig` (`[57..59]`): `a1 = a7 % t2; a7 = a7 / t2; j unrank_shape`. -/
private theorem dec_dig {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xbc#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 57))
    (sh : Fin 4) (val dv : Nat) (hval : val < 2 ^ 64) (hdv0 : 0 < dv) (hdv : dv < 2 ^ 64)
    (outPtr : Word) (hal : outPtr.toNat % 8 = 0) (hrng : outPtr.toNat + 8 * shapeLen sh ≤ DATA_BASE.toNat)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 dv) (h10 : s.getReg .x10 = BitVec.ofNat 64 sh.val)
    (h12 : s.getReg .x12 = outPtr) (h17 : s.getReg .x17 = BitVec.ofNat 64 val) :
    ∃ st t,
      st ≤ 3 + (13 + shapeLen sh * (13 + 7 * shapeSum sh)) ∧
      Steps image s st (st + 6) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x17 = BitVec.ofNat 64 (val / dv) ∧
      (∀ j : Fin (shapeLen sh), t.getMem (outPtr + BitVec.ofNat 64 (8 * j.val)) =
          BitVec.ofNat 64 ((shapeDigits sh (val % dv)).getD j.val 0)) ∧
      RegsPreserved (.x17 :: unrankShapeClob) s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * shapeLen sh)] s t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 57)) decBlkDig := by
    simpa [decBlkDig] using CodeAt.sub hcodeD 57 3 (by decide)
  have hst := symRun_reloc decSymDig decIndepDig hsub s hpc (by simp [Result.obligs, decSymDig.res, Oblig.all])
  set s1 := decSymDig.res.st.toState s (decSymDig.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 57)) - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base - 0xbc#64 := by
    rw [BitVec.sub_eq_add_neg]
    simp only [hs1, SymState.toState_pc, decSymDig.res, E.eval]
    exact bv_reloc_off base _ _ _ (by decide)
  have hreg1 : RegsPreserved [.x11, .x17] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil decMemNilDig s _
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (val % dv) := by
    rw [hs1, SymState.toState_getReg]; simp only [decSymDig.res, RegFile.get, E.eval, BinOp.eval, h7, h17]
    exact rv64_remu_ofNat _ _ hval hdv0 hdv
  have hs1_17 : s1.getReg .x17 = BitVec.ofNat 64 (val / dv) := by
    rw [hs1, SymState.toState_getReg]; simp only [decSymDig.res, RegFile.get, E.eval, BinOp.eval, h7, h17]
    exact rv64_divu_ofNat _ _ hval hdv0 hdv
  obtain ⟨stU, t, hstU_le, hstU, ht_pc, ht_mem, hregU, hmemU⟩ :=
    unrankShape_spec hcodeU s1 (rodataAt_of_memEq hro hmem1) hs1_pc sh (val % dv)
      (lt_of_le_of_lt (Nat.mod_le _ _) hval) outPtr hal hrng
      (by rw [hreg1 .x10 (by decide), h10]) hs1_11 (by rw [hreg1 .x12 (by decide), h12])
  refine ⟨3 + stU, t, by omega,
    Steps.of_eq (hst.trans hstU) (by simp [decSymDig.res]) (by simp [decSymDig.res]; omega),
    by rw [ht_pc, hreg1 .x1 (by decide)], by rw [hregU .x17 (by decide), hs1_17], ht_mem, ?_, ?_⟩
  · intro r hr
    rw [hregU r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha; rw [hmemU a ha, hmem1 a]

/-- `jal ra, dec_dig` at `[k]`, returning to `[k+1]`. -/
private theorem dec_call {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xbc#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (k : Nat) (hk : k + 1 < 60) (jalWord : BitVec 32) (jalImm : BitVec 21)
    (hjalAt : CODE_decode_hmsg[k]? = some jalWord)
    (hjalDec : decodeInstruction jalWord = some (.base (.JAL .x1 jalImm)))
    (hjalTgt : BitVec.ofNat 64 (4 * k) + signExtend21 jalImm = BitVec.ofNat 64 (4 * 57))
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k))
    (sh : Fin 4) (val dv : Nat) (hval : val < 2 ^ 64) (hdv0 : 0 < dv) (hdv : dv < 2 ^ 64)
    (outPtr : Word) (hal : outPtr.toNat % 8 = 0) (hrng : outPtr.toNat + 8 * shapeLen sh ≤ DATA_BASE.toNat)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 dv) (h10 : s.getReg .x10 = BitVec.ofNat 64 sh.val)
    (h12 : s.getReg .x12 = outPtr) (h17 : s.getReg .x17 = BitVec.ofNat 64 val) :
    ∃ st t,
      st ≤ 4 + (13 + shapeLen sh * (13 + 7 * shapeSum sh)) ∧
      Steps image s st (st + 6) t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (k + 1)) ∧
      t.getReg .x17 = BitVec.ofNat 64 (val / dv) ∧
      (∀ j : Fin (shapeLen sh), t.getMem (outPtr + BitVec.ofNat 64 (8 * j.val)) =
          BitVec.ofNat 64 ((shapeDigits sh (val % dv)).getD j.val 0)) ∧
      RegsPreserved (.x1 :: .x17 :: unrankShapeClob) s t ∧
      MemEqOutside [(outPtr.toNat, outPtr.toNat + 8 * shapeLen sh)] s t := by
  have hfJal : fetch image s = some (.base (.JAL .x1 jalImm)) := by
    rw [CodeAt.fetch_at hcodeD k jalWord hjalAt s hpc, hjalDec]
  have hstJal := Steps.of_jal_ra hfJal
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 jalImm) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 57) := by
    change s.pc + signExtend21 jalImm = _; rw [hpc, BitVec.add_assoc, hjalTgt]
  have hs1_ra : s1.getReg .x1 = base + BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hs1, jal_getReg_x1, hpc, BitVec.add_assoc, bv_ofNat_add]
    exact congrArg (base + BitVec.ofNat 64 ·) (by ring)
  obtain ⟨st, t, hst_le, hst, ht_pc, ht17, htmem, hreg, hmem⟩ :=
    dec_dig hcodeU hcodeD s1 (rodataAt_of_memEq hro (fun a => by rw [hs1, jal_getMem])) hs1_pc sh val dv
      hval hdv0 hdv outPtr hal hrng
      (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h7]) (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h10])
      (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h12]) (by rw [hs1, jal_getReg_ne _ _ _ (by decide), h17])
  rw [hs1_ra, decRetAlign hcodeD (k + 1) (by have : CODE_decode_hmsg.length = 60 := rfl; omega)] at ht_pc
  refine ⟨1 + st, t, by omega, Steps.of_eq (hstJal.trans hst) rfl (by omega), ht_pc, ht17, htmem, ?_, ?_⟩
  · intro r hr
    have hr1 : r ≠ .x1 := fun h => hr (by subst h; simp)
    rw [hreg r (fun hm => hr (List.mem_cons_of_mem _ hm)), hs1, jal_getReg_ne _ _ _ hr1]
  · intro a ha; rw [hmem a ha, hs1, jal_getMem]

/-- GL loop tail (`[41..48]`): reload `a7 = w3 % BGS_M3` when `a2 = 0x1400`, then loop back unless `a2 = 0x14c0`. -/
private theorem dec_gl_tail {image : Image} {base : Word}
    (hcodeD : CodeAt image base CODE_decode_hmsg) (w3 : Word) (r' : Nat) (hr'2 : 2 ≤ r') (hr'11 : r' ≤ 11)
    (v : Nat) (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 41))
    (hw3 : s.getMem (ADDR_DIG + 24#64) = w3)
    (h5 : s.getReg .x5 = 4096#64) (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * r'))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 v) :
    ∃ st cyc t, st ≤ 8 ∧ cyc ≤ 11 ∧ Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if r' = 11 then 49 else 34)) ∧
      t.getReg .x17 = BitVec.ofNat 64 (if r' = 8 then w3.toNat % BGS_M3 else v) ∧
      RegsPreserved [.x6, .x7, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  -- `[41..42]`: `t1 = t0 + 1024; bne a2, t1`
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 41)) decBlkGlB := by
    simpa [decBlkGlB] using CodeAt.sub hcodeD 41 2 (by decide)
  have hstB := symRun_reloc decSymGlB decIndepGlB hsubB s hpc (by simp [Result.obligs, decSymGlB.res, Oblig.all])
  set s1 := decSymGlB.res.st.toState s (decSymGlB.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 41)) - 0x1000#64)) with hs1
  have hreg1 : RegsPreserved [.x6] s s1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil decMemNilGlB s _
  obtain ⟨stR, cycR, s2, hstR_le, hcycR_le, hstR, hs2_pc, hs2_17, hreg2, hmem2⟩ :
      ∃ st cyc s2, st ≤ 4 ∧ cyc ≤ 7 ∧ Steps image s1 st cyc s2 ∧
        s2.pc = base + BitVec.ofNat 64 (4 * 47) ∧
        s2.getReg .x17 = BitVec.ofNat 64 (if r' = 8 then w3.toNat % BGS_M3 else v) ∧
        RegsPreserved [.x6, .x7, .x17] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
    by_cases h8 : r' = 8
    · have hcf1 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 4096#64 + 1024#64) = false := by
        rw [bv_ofNat_add]; exact bv_bne_false (by omega)
      have hcf2 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 5120#64) = false := bv_bne_false (by omega)
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 43) := by
        simp only [hs1, SymState.toState_pc, decSymGlB.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h12, hcf1, hcf2, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hs1_5 : s1.getReg .x5 = 4096#64 := by rw [hreg1 .x5 (by decide), h5]
      have hsubR : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) decBlkGlRl := by
        simpa [decBlkGlRl] using CodeAt.sub hcodeD 43 4 (by decide)
      have hstR := symRun_reloc decSymGlRl decIndepGlRl hsubR s1 hs1_pc
        (by simp only [Result.obligs, decSymGlRl.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1_5]; decide)
      set s2 := decSymGlRl.res.st.toState s1 (decSymGlRl.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 43)) - 0x1000#64)) with hs2
      have hbm3_lt : BGS_M3 < 2 ^ 64 := by decide
      have hw3a : s1.getMem (4096#64 + 120#64) = w3 := by rw [hmem1]; exact hw3
      have hw3b : s1.getMem 4216#64 = w3 := by rw [hmem1]; exact hw3
      have hm3 : s1.getMem 16776904#64 = BitVec.ofNat 64 BGS_M3 := by
        rw [hmem1]; exact (rodataAt_bgsConsts hro).2.2.2
      have hw3_rem : rv64_remu w3 (BitVec.ofNat 64 BGS_M3) = BitVec.ofNat 64 (w3.toNat % BGS_M3) := by
        apply BitVec.eq_of_toNat_eq
        rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hbm3_lt]; decide),
          bv_ofNat_toNat_of_lt hbm3_lt, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ bgs_m3_pos) hbm3_lt)]
      refine ⟨4, 7, s2, le_refl _, le_refl _, Steps.of_eq hstR rfl rfl, ?_, ?_,
        SymState.regsPreserved (by decide) s1 _, SymState.memEq_of_nil decMemNilGlRl s1 _⟩
      · simp only [hs2, SymState.toState_pc, decSymGlRl.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      · rw [if_pos h8, hs2, SymState.toState_getReg]
        simp only [decSymGlRl.res, RegFile.get, E.eval, BinOp.eval, hs1_5, hw3a, hw3b, hm3, hw3_rem]
    · have hct1 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 4096#64 + 1024#64) = true := by
        rw [bv_ofNat_add]; exact bv_bne_true (by omega) (by omega) (by omega)
      have hct2 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 5120#64) = true :=
        bv_bne_true (by omega) (by omega) (by omega)
      have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 47) := by
        simp only [hs1, SymState.toState_pc, decSymGlB.res, E.eval, BinOp.eval, CmpOp.eval,
          h5, h12, hct1, hct2, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨0, 0, s1, Nat.zero_le _, Nat.zero_le _, Steps.refl _, hs1_pc,
        by rw [if_neg h8, hreg1 .x17 (by decide), h17], fun _ _ => rfl, fun _ => rfl⟩
  -- `[47..48]`: `t1 = t0 + 1216; bne a2, t1`
  have hs2_5 : s2.getReg .x5 = 4096#64 := by rw [hreg2 .x5 (by decide), hreg1 .x5 (by decide), h5]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * r') := by
    rw [hreg2 .x12 (by decide), hreg1 .x12 (by decide), h12]
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) decBlkGlC := by
    simpa [decBlkGlC] using CodeAt.sub hcodeD 47 2 (by decide)
  have hstC := symRun_reloc decSymGlC decIndepGlC hsubC s2 hs2_pc (by simp [Result.obligs, decSymGlC.res, Oblig.all])
  set s3 := decSymGlC.res.st.toState s2 (decSymGlC.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 47)) - 0x1000#64)) with hs3
  have hreg3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil decMemNilGlC s2 _
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * (if r' = 11 then 49 else 34)) := by
    by_cases h11 : r' = 11
    · have hcf1 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 4096#64 + 1216#64) = false := by
        rw [bv_ofNat_add]; exact bv_bne_false (by omega)
      have hcf2 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 5312#64) = false := bv_bne_false (by omega)
      rw [if_pos h11]
      simp only [hs3, SymState.toState_pc, decSymGlC.res, E.eval, BinOp.eval, CmpOp.eval,
        hs2_5, hs2_12, hcf1, hcf2, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · have hct1 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 4096#64 + 1216#64) = true := by
        rw [bv_ofNat_add]; exact bv_bne_true (by omega) (by omega) (by omega)
      have hct2 : (BitVec.ofNat 64 (0x1200 + 64 * r') != 5312#64) = true :=
        bv_bne_true (by omega) (by omega) (by omega)
      rw [if_neg h11]
      simp only [hs3, SymState.toState_pc, decSymGlC.res, E.eval, BinOp.eval, CmpOp.eval,
        hs2_5, hs2_12, hct1, hct2, ↓reduceIte]
      exact bv_reloc_off base _ _ _ (by decide)
  refine ⟨2 + stR + 2, 2 + cycR + 2, s3, by omega, by omega,
    Steps.of_eq ((hstB.trans hstR).trans hstC) (by simp [decSymGlB.res, decSymGlC.res])
      (by simp [decSymGlB.res, decSymGlC.res]), hs3_pc,
    by rw [hreg3 .x17 (by decide), hs2_17], ?_, fun a => by rw [hmem3, hmem2, hmem1]⟩
  intro r hr
  rw [hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg2 r hr,
    hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm))]

/-- One GL round (`[34..48]`) from round `r`: digits of `v % BGS_NGL` at `0x1200 + 64 r`, then `a2` moves to
    round `glNext r` and `a7` to `v / BGS_NGL` (or to `w3 % BGS_M3` when the next round is 8). -/
private theorem dec_gl_step {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xbc#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (w3 : Word) (r : Nat) (hr1 : 1 ≤ r) (hr10 : r ≤ 10) (hr5 : r ≠ 5) (v : Nat) (hv : v < 2 ^ 64)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 34))
    (hw3 : s.getMem (ADDR_DIG + 24#64) = w3)
    (h10 : s.getReg .x10 = 1#64) (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * r))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 v) :
    ∃ st cyc t,
      st ≤ 340 ∧ cyc ≤ 360 ∧ Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if glNext r = 11 then 49 else 34)) ∧
      t.getReg .x10 = 1#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * glNext r) ∧
      t.getReg .x17 = BitVec.ofNat 64 (if glNext r = 8 then w3.toNat % BGS_M3 else v / BGS_NGL) ∧
      (∀ j : Fin 4, t.getMem (BitVec.ofNat 64 (0x1200 + 64 * r + 8 * j.val)) =
        BitVec.ofNat 64 (rglDigit ⟨v % BGS_NGL, Nat.mod_lt _ (by decide)⟩ j)) ∧
      RegsPreserved decMidClob s t ∧
      MemEqOutside [(0x1200 + 64 * r, 0x1200 + 64 * r + 32)] s t := by
  -- `[34]`: `li t2, 151`
  have hsubH : CodeAt image (base + BitVec.ofNat 64 (4 * 34)) decBlkGlHd := by
    simpa [decBlkGlHd] using CodeAt.sub hcodeD 34 1 (by decide)
  have hstH := symRun_reloc decSymGlHd decIndepGlHd hsubH s hpc (by simp [Result.obligs, decSymGlHd.res, Oblig.all])
  set s0 := decSymGlHd.res.st.toState s (decSymGlHd.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 34)) - 0x1000#64)) with hs0
  have hs0_pc : s0.pc = base + BitVec.ofNat 64 (4 * 35) := by
    simp only [hs0, SymState.toState_pc, decSymGlHd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg0 : RegsPreserved [.x7] s s0 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil decMemNilGlHd s _
  have hs0_7 : s0.getReg .x7 = BitVec.ofNat 64 BGS_NGL := by
    rw [hs0, SymState.toState_getReg]; simp only [decSymGlHd.res, RegFile.get, E.eval]; try rfl
  -- `[35]`: `jal ra, dec_dig`
  have hptr_lt : 0x1200 + 64 * r < 2 ^ 64 := by omega
  obtain ⟨stC, s1, hstC_le, hstC, hs1_pc, hs1_17, hs1_mem, hreg1, hmem1⟩ :=
    dec_call hcodeU hcodeD 35 (by decide) 0x058000ef#32 (BitVec.ofNat 21 88) rfl rfl (by decide)
      s0 (rodataAt_of_memEq hro hmem0) hs0_pc ⟨1, by decide⟩ v BGS_NGL hv (by decide) (by decide)
      (BitVec.ofNat 64 (0x1200 + 64 * r)) (by rw [bv_ofNat_toNat_of_lt hptr_lt]; omega)
      (by rw [bv_ofNat_toNat_of_lt hptr_lt]; simp only [shapeLen, DATA_BASE, BitVec.toNat_ofNat]; omega)
      hs0_7 (by rw [hreg0 .x10 (by decide), h10]; try rfl) (by rw [hreg0 .x12 (by decide), h12])
      (by rw [hreg0 .x17 (by decide), h17])
  have hstC_b : stC ≤ 321 := by simp [shapeLen, shapeSum] at hstC_le; omega
  have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * r) := by
    rw [hreg1 .x12 (by decide), hreg0 .x12 (by decide), h12]
  have hmem01 : ∀ a : Word, (a.toNat < 0x1200 + 64 * r ∨ 0x1200 + 64 * r + 32 ≤ a.toNat) →
      s1.getMem a = s.getMem a := fun a ha => by
    rw [hmem1 a (fun rng hrng => by
      simp only [List.mem_singleton] at hrng; subst hrng
      dsimp only; rw [bv_ofNat_toNat_of_lt hptr_lt]; simp only [shapeLen]; omega), hmem0 a]
  -- `[36..39]`: `a2 += 64; t0 = 0x1000; t1 = 0x1340; bne a2, t1`
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) decBlkGlA := by
    simpa [decBlkGlA] using CodeAt.sub hcodeD 36 4 (by decide)
  have hstA := symRun_reloc decSymGlA decIndepGlA hsubA s1 hs1_pc (by simp [Result.obligs, decSymGlA.res, Oblig.all])
  set s2 := decSymGlA.res.st.toState s1 (decSymGlA.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 36)) - 0x1000#64)) with hs2
  have hreg2 : RegsPreserved [.x5, .x6, .x12] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil decMemNilGlA s1 _
  have hs2_5 : s2.getReg .x5 = 4096#64 := by
    rw [hs2, SymState.toState_getReg]; simp only [decSymGlA.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * (r + 1)) := by
    rw [hs2, SymState.toState_getReg]; simp only [decSymGlA.res, RegFile.get, E.eval, BinOp.eval, hs1_12, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  -- `[40]` (only for `r = 4`): `a2 += 64`
  obtain ⟨stS, s3, hstS_le, hstS, hs3_pc, hs3_12, hreg3, hmem3⟩ :
      ∃ st s3, st ≤ 1 ∧ Steps image s2 st st s3 ∧ s3.pc = base + BitVec.ofNat 64 (4 * 41) ∧
        s3.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * glNext r) ∧
        RegsPreserved [.x12] s2 s3 ∧ (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases h4 : r = 4
    · have hcf : (BitVec.ofNat 64 (0x1200 + 64 * r) + 64#64 != 4928#64) = false := by
        rw [bv_ofNat_add]; exact bv_bne_false (by omega)
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 40) := by
        simp only [hs2, SymState.toState_pc, decSymGlA.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_12, hcf, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubK : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) decBlkGlSkip := by
        simpa [decBlkGlSkip] using CodeAt.sub hcodeD 40 1 (by decide)
      have hstK := symRun_reloc decSymGlSkip decIndepGlSkip hsubK s2 hs2_pc
        (by simp [Result.obligs, decSymGlSkip.res, Oblig.all])
      refine ⟨1, _, le_refl _, Steps.of_eq hstK rfl rfl, ?_, ?_, SymState.regsPreserved (by decide) s2 _,
        SymState.memEq_of_nil decMemNilGlSkip s2 _⟩
      · simp only [SymState.toState_pc, decSymGlSkip.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      · simp only [SymState.toState_getReg, decSymGlSkip.res, RegFile.get, E.eval, BinOp.eval, hs2_12,
          bv_ofNat_add, glNext, if_pos h4]
        subst h4; rfl
    · have hct : (BitVec.ofNat 64 (0x1200 + 64 * r) + 64#64 != 4928#64) = true := by
        rw [bv_ofNat_add]; exact bv_bne_true (by omega) (by omega) (by omega)
      have hs2_pc : s2.pc = base + BitVec.ofNat 64 (4 * 41) := by
        simp only [hs2, SymState.toState_pc, decSymGlA.res, E.eval, BinOp.eval, CmpOp.eval,
          hs1_12, hct, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      exact ⟨0, s2, Nat.zero_le _, Steps.refl _, hs2_pc, by rw [hs2_12, glNext, if_neg h4],
        fun _ _ => rfl, fun _ => rfl⟩
  have hnext2 : 2 ≤ glNext r := by unfold glNext; split <;> omega
  have hnext11 : glNext r ≤ 11 := by unfold glNext; split <;> omega
  have hro3 : RodataAt s3 := hro.of_getMem_eq (fun a ha => by
    rw [hmem3 a, hmem2 a, hmem01 a (by right; simp only [RODATA_LO] at ha; omega)])
  -- `[41..48]`
  obtain ⟨stT, cycT, t, hstT_le, hcycT_le, hstT, ht_pc, ht_17, hregT, hmemT⟩ :=
    dec_gl_tail hcodeD w3 (glNext r) hnext2 hnext11 (v / BGS_NGL) s3 hro3 hs3_pc
      (by rw [hmem3, hmem2, hmem01 _ (by left; simp [ADDR_DIG]; omega)]; exact hw3)
      (by rw [hreg3 .x5 (by decide), hs2_5]) hs3_12
      (by rw [hreg3 .x17 (by decide), hreg2 .x17 (by decide), hs1_17])
  refine ⟨1 + stC + 4 + stS + stT, 1 + (stC + 6) + 4 + stS + cycT, t, by omega, by omega,
    Steps.of_eq ((((hstH.trans hstC).trans hstA).trans hstS).trans hstT)
      (by simp [decSymGlHd.res, decSymGlA.res]) (by simp [decSymGlHd.res, decSymGlA.res]),
    ht_pc, ?_, by rw [hregT .x12 (by decide), hs3_12], ht_17, ?_, ?_, ?_⟩
  · rw [hregT .x10 (by decide), hreg3 .x10 (by decide), hreg2 .x10 (by decide), hreg1 .x10 (by decide),
      hreg0 .x10 (by decide), h10]
  · intro j
    have h1 := hs1_mem j
    rw [shapeDigits_eq] at h1
    rw [hmemT, hmem3, hmem2, ← bv_ofNat_add]
    exact h1
  · intro r hr
    rw [hregT r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg3 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg2 r (fun hm => hr (reg_mem_of_subset rfl hm)), hreg1 r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha
    have h0 := ha (0x1200 + 64 * r, 0x1200 + 64 * r + 32) (by simp)
    rw [hmemT, hmem3, hmem2, hmem01 a h0]

/-- The GL loop from round `r` to its exit at `[49]`. -/
private theorem dec_gl_loop {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xbc#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg) (ans : BitVec 256) :
    ∀ (n r : Nat), 11 - r ≤ n → 1 ≤ r → r ≤ 10 → r ≠ 5 → ∀ (s : MachineState), RodataAt s →
      s.pc = base + BitVec.ofNat 64 (4 * 34) →
      s.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64 →
      s.getReg .x10 = 1#64 →
      s.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * r) →
      s.getReg .x17 = BitVec.ofNat 64 (glV ans r) →
      ∃ st cyc t, st ≤ (11 - r) * 340 ∧ cyc ≤ (11 - r) * 360 ∧ Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 49) ∧
        t.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * 11) ∧
        t.getReg .x17 = BitVec.ofNat 64 (glV ans 11) ∧
        (∀ ri, r ≤ ri → ri < 11 → ri ≠ 5 → ∀ j : Fin 4,
          t.getMem (BitVec.ofNat 64 (0x1200 + 64 * ri + 8 * j.val)) =
            BitVec.ofNat 64 (rglDigit ⟨glV ans ri % BGS_NGL, Nat.mod_lt _ (by decide)⟩ j)) ∧
        RegsPreserved decMidClob s t ∧
        MemEqOutside [(0x1200 + 64 * r, 0x1200 + 704)] s t := by
  intro n
  induction n with
  | zero => intro r hn hr1 hr10; omega
  | succ m ih =>
    intro r hn hr1 hr10 hr5 s hro hpc hw3 h10 h12 h17
    obtain ⟨st1, cyc1, s1, hst1, hcyc1, hrun1, hs1_pc, hs1_10, hs1_12, hs1_17, hs1_dig, hreg1, hmem1⟩ :=
      dec_gl_step hcodeU hcodeD (ans.extractLsb' 192 64) r hr1 hr10 hr5 (glV ans r) (glV_lt ans r)
        s hro hpc hw3 h10 h12 h17
    have hnext_ge : r + 1 ≤ glNext r := by unfold glNext; split <;> omega
    have hnext5 : glNext r ≠ 5 := by unfold glNext; split <;> omega
    have hs1_17' : s1.getReg .x17 = BitVec.ofNat 64 (glV ans (glNext r)) := by
      rw [hs1_17]; congr 1
      by_cases h8 : glNext r = 8
      · have hr7 : r = 7 := by unfold glNext at h8; split at h8 <;> omega
        rw [if_pos h8, hr7, glV_eight]
      · have hr7 : r ≠ 7 := fun h => h8 (by rw [h]; rfl)
        rw [if_neg h8, glV_next ans r hr1 hr10 hr5 hr7]
    have hmem1' : ∀ a : Word, (a.toNat < 0x1200 + 64 * r ∨ 0x1200 + 64 * r + 32 ≤ a.toNat) →
        s1.getMem a = s.getMem a := fun a ha =>
      hmem1 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; exact ha)
    by_cases h10' : r = 10
    · subst h10'
      refine ⟨st1, cyc1, s1, by omega, by omega, hrun1, ?_, hs1_12, hs1_17', ?_, hreg1, ?_⟩
      · rw [hs1_pc]; rfl
      · intro ri hri1 hri2 _ j
        have : ri = 10 := by omega
        subst this; exact hs1_dig j
      · exact hmem1.mono (fun a ha rng hrng => by
          simp only [List.mem_singleton] at hrng; subst hrng
          have h0 := ha (0x1200 + 64 * 10, 0x1200 + 704) (by simp); dsimp only at h0 ⊢; omega)
    · have hnext10 : glNext r ≤ 10 := by unfold glNext; split <;> omega
      have hs1_pc' : s1.pc = base + BitVec.ofNat 64 (4 * 34) := by
        rw [hs1_pc, if_neg (show ¬ glNext r = 11 by omega)]
      have hro1 : RodataAt s1 := hro.of_getMem_eq (fun a ha => hmem1' a (by right; simp only [RODATA_LO] at ha; omega))
      obtain ⟨st2, cyc2, t, hst2, hcyc2, hrun2, ht_pc, ht_12, ht_17, ht_dig, hreg2, hmem2⟩ :=
        ih (glNext r) (by omega) (by omega) hnext10 hnext5 s1 hro1 hs1_pc'
          (by rw [hmem1' _ (by left; simp [ADDR_DIG]; omega)]; exact hw3) hs1_10 hs1_12 hs1_17'
      refine ⟨st1 + st2, cyc1 + cyc2, t, by omega, by omega, hrun1.trans hrun2, ht_pc, ht_12, ht_17, ?_,
        hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro ri hri1 hri2 hri5 j
        by_cases hrir : ri = r
        · subst hrir
          rw [hmem2 _ (fun rng hrng => by
            simp only [List.mem_singleton] at hrng; subst hrng; left; dsimp only
            have := j.isLt
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact hs1_dig j
        · have hge : glNext r ≤ ri := by unfold glNext; split <;> omega
          exact ht_dig ri hge hri2 hri5 j
      · intro a ha
        have h0 := ha (0x1200 + 64 * r, 0x1200 + 704) (by simp)
        dsimp only at h0
        rw [hmem2 a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega),
          hmem1' a (by omega)]

/-- `[0..30]`: prologue, edges/owners loop, `edge11`, and the round-0 arguments. -/
private theorem decodeHMsg_phaseA {image : Image} {base : Word}
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base) (ans : BitVec 256)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64) :
    ∃ t, Steps image s 121 124 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
      t.getReg .x4 = s.getReg .x1 ∧
      t.getReg .x7 = BitVec.ofNat 64 BGS_N0 ∧
      t.getReg .x10 = 0#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 0x1200 ∧
      t.getReg .x17 = BitVec.ofNat 64 ((ans.extractLsb' 128 64).toNat % BGS_M2) ∧
      t.getMem ADDR_POS = BitVec.ofNat 64 (decodeHMsg ans).pos.val ∧
      t.getMem ADDR_UINIT = BitVec.ofNat 64 (decodeHMsg ans).uInit.val ∧
      (∀ r : Fin 11, t.getMem (ADDR_EDGES + BitVec.ofNat 64 (8 * r.val)) =
        BitVec.ofNat 64 ((decodeHMsg ans).edges11 r).val) ∧
      t.getMem (ADDR_EDGES + 88#64) = BitVec.ofNat 64 (decodeHMsg ans).edge11.val ∧
      (∀ ri : Fin 12, t.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val)) =
        BitVec.ofNat 64 (bgsOwner (decodeHMsg ans) ri).addr) ∧
      RegsPreserved decodeHMsgClob s t ∧
      MemEqOutside [(0x1100, 0x1200)] s t := by
  have hbc := rodataAt_bgsConsts hro
  have hm0' : s.getMem 4192#64 = ans.extractLsb' 0 64 := hm0
  have hm1' : s.getMem 4200#64 = ans.extractLsb' 64 64 := hm1
  have hsh27 : (27#64 : Word).toNat % 64 = 27 := rfl
  have hsh47 : (47#64 : Word).toNat % 64 = 47 := rfl
  have hposEq : (ans.extractLsb' 0 64 <<< 27) >>> 27 = BitVec.ofNat 64 (decodeHMsg ans).pos.val := by
    rw [decodeHMsg_pos]; apply BitVec.eq_of_toNat_eq
    exact (bv_shl_shr_toNat _ 27 (by decide)).trans
      (bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))).symm
  have huInitEq : (ans.extractLsb' 64 64 >>> 47) &&& 63#64 = BitVec.ofNat 64 (decodeHMsg ans).uInit.val := by
    rw [decodeHMsg_uInit]; apply BitVec.eq_of_toNat_eq
    rw [show (63#64 : Word) = BitVec.ofNat 64 (2 ^ 6 - 1) from rfl, bv_and_mask_toNat _ 6 (by decide),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    rfl
  -- `[0..12]`
  have hsubP : CodeAt image base decBlkPro := by simpa [decBlkPro] using CodeAt.sub hcodeD 0 13 (by decide)
  have hstP := symRun_reloc decSymPro decIndepPro hsubP s hpc (by simp [Result.obligs, decSymPro.res, Oblig.all])
  set s1 := decSymPro.res.st.toState s (decSymPro.res.pc.eval s + (base - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [hs1, SymState.toState_pc, decSymPro.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregP : RegsPreserved [.x4, .x5, .x6, .x10, .x28, .x29] s s1 := SymState.regsPreserved (by decide) s _
  have hmemP : MemEqOutside [(0x1100, 0x1110), (0x1170, 0x1178)] s s1 := by
    rw [hs1]; apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1100, 0x1110) (by simp)
    have h1 := ha (0x1170, 0x1178) (by simp)
    simp only [decSymPro.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq
       have := congrArg BitVec.toNat heq; simp at this; dsimp only at h0 h1; omega)
  have hs1_pos : s1.getMem ADDR_POS = BitVec.ofNat 64 (decodeHMsg ans).pos.val := by
    rw [hs1, SymState.toState_getMem]; simp only [decSymPro.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_POS, hm0', hm1', hsh27, hposEq,
      show (4352#64 : Word) ≠ 4464#64 by decide, show (4352#64 : Word) ≠ 4360#64 by decide, ↓reduceIte]
  have hs1_uinit : s1.getMem ADDR_UINIT = BitVec.ofNat 64 (decodeHMsg ans).uInit.val := by
    rw [hs1, SymState.toState_getMem]; simp only [decSymPro.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_UINIT, hm0', hm1', hsh47, huInitEq, show (4360#64 : Word) ≠ 4464#64 by decide, ↓reduceIte]
  have hs1_ow0 : s1.getMem (BitVec.ofNat 64 (0x1170 + 8 * 0)) =
      BitVec.ofNat 64 (bgsOwner (decodeHMsg ans) ⟨0, by decide⟩).addr := by
    rw [bgsOwner_zero, initOwner_addr]
    rw [hs1, SymState.toState_getMem]; simp only [decSymPro.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hm0', hm1', hsh47, huInitEq, ↓reduceIte]
  have hs1_6 : s1.getReg .x6 = ans.extractLsb' 64 64 := by
    rw [hs1, SymState.toState_getReg]; simp only [decSymPro.res, RegFile.get, E.eval, hm1']
  have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (bgsOwner (decodeHMsg ans) ⟨0, by decide⟩).addr := by
    rw [bgsOwner_zero, initOwner_addr]
    rw [hs1, SymState.toState_getReg]; simp only [decSymPro.res, RegFile.get, E.eval, BinOp.eval, hm1', hsh47,
      huInitEq]
  -- `[13..21]` x 11
  obtain ⟨s2, hstE, hs2_pc, hs2_6, hs2_29, hs2_eo, hregE, hmemE⟩ :=
    dec_edges_loop hcodeD (decodeHMsg ans) (ans.extractLsb' 64 64) (decodeHMsg_edges11 ans) 11 0
      (by decide) (by decide) s1 hs1_pc (by rw [hs1_6]; simp) hs1_28
      (by rw [hs1, SymState.toState_getReg]; simp [decSymPro.res, RegFile.get, E.eval])
      (by rw [hs1, SymState.toState_getReg]; simp [decSymPro.res, RegFile.get, E.eval])
  -- `[22..23]`: `edge11`
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) decBlkW2a := by
    simpa [decBlkW2a] using CodeAt.sub hcodeD 22 2 (by decide)
  have hstA := symRun_reloc decSymW2a decIndepW2a hsubA s2 hs2_pc
    (by simp only [Result.obligs, decSymW2a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_29]; decide)
  set s3 := decSymW2a.res.st.toState s2 (decSymW2a.res.pc.eval s2 + ((base + BitVec.ofNat 64 (4 * 22)) - 0x1000#64)) with hs3
  have hs3_pc : s3.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hs3, SymState.toState_pc, decSymW2a.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregA : RegsPreserved [.x11] s2 s3 := SymState.regsPreserved (by decide) s2 _
  have hmemA : MemEqOutside [(0x1168, 0x1170)] s2 s3 := by
    rw [hs3]; apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h0 := ha (0x1168, 0x1170) (by simp)
    simp only [decSymW2a.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    intro heq; simp only [Addr.eval, E.eval, hs2_29, BitVec.add_zero] at heq
    have := congrArg BitVec.toNat heq; simp at this; dsimp only at h0; omega
  have hs3_e11 : s3.getMem (BitVec.ofNat 64 (0x1110 + 88)) = BitVec.ofNat 64 (decodeHMsg ans).edge11.val := by
    rw [decodeHMsg_edge11]
    rw [hs3, SymState.toState_getMem]; simp only [decSymW2a.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_29, hs2_6, BitVec.add_zero, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [show (7#64 : Word) = BitVec.ofNat 64 (2 ^ 3 - 1) from rfl, bv_and_mask_toNat _ 3 (by decide),
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]; rfl
  have hmem03 : MemEqOutside [(0x1100, 0x1200)] s s3 := fun a ha => by
    have h0 := ha (0x1100, 0x1200) (by simp)
    dsimp only at h0
    rw [hmemA a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega),
      hmemE a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> (dsimp only; omega)),
      hmemP a (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> (dsimp only; omega))]
  -- `[24..30]`: `a7 = w2 % BGS_M2; t2 = 262; a0 = 0; a2 = 0x1200`
  have hs3_5 : s3.getReg .x5 = 4096#64 := by
    rw [hregA .x5 (by decide), hregE .x5 (by decide), hs1, SymState.toState_getReg]
    simp only [decSymPro.res, RegFile.get, E.eval]
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) decBlkW2b := by
    simpa [decBlkW2b] using CodeAt.sub hcodeD 24 7 (by decide)
  have hstB := symRun_reloc decSymW2b decIndepW2b hsubB s3 hs3_pc
    (by simp only [Result.obligs, decSymW2b.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3_5]; decide)
  set s4 := decSymW2b.res.st.toState s3 (decSymW2b.res.pc.eval s3 + ((base + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hs4
  have hs4_pc : s4.pc = base + BitVec.ofNat 64 (4 * 31) := by
    simp only [hs4, SymState.toState_pc, decSymW2b.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregB : RegsPreserved [.x6, .x7, .x10, .x12, .x17] s3 s4 := SymState.regsPreserved (by decide) s3 _
  have hmemB : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil decMemNilW2b s3 _
  have hbm2_lt : BGS_M2 < 2 ^ 64 := by decide
  have hw2a : s3.getMem (4096#64 + 112#64) = ans.extractLsb' 128 64 := by
    rw [hmem03 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)]; exact hm2
  have hw2b : s3.getMem 4208#64 = ans.extractLsb' 128 64 := hw2a
  have hm2c : s3.getMem 16776888#64 = BitVec.ofNat 64 BGS_M2 := by
    rw [hmem03 _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)]; exact hbc.2.1
  have hw2_rem : rv64_remu (ans.extractLsb' 128 64) (BitVec.ofNat 64 BGS_M2) =
      BitVec.ofNat 64 ((ans.extractLsb' 128 64).toNat % BGS_M2) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by rw [bv_ofNat_toNat_of_lt hbm2_lt]; decide),
      bv_ofNat_toNat_of_lt hbm2_lt, bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ bgs_m2_pos) hbm2_lt)]
  refine ⟨s4, Steps.of_eq (((hstP.trans hstE).trans hstA).trans hstB)
      (by simp [decSymPro.res, decSymW2a.res, decSymW2b.res]) (by simp [decSymPro.res, decSymW2a.res, decSymW2b.res]),
    hs4_pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregB .x4 (by decide), hregA .x4 (by decide), hregE .x4 (by decide), hs1, SymState.toState_getReg]
    simp only [decSymPro.res, RegFile.get, E.eval]
  · rw [hs4, SymState.toState_getReg]; simp only [decSymW2b.res, RegFile.get, E.eval]; try rfl
  · rw [hs4, SymState.toState_getReg]; simp only [decSymW2b.res, RegFile.get, E.eval]
  · rw [hs4, SymState.toState_getReg]; simp only [decSymW2b.res, RegFile.get, E.eval, BinOp.eval, hs3_5]; try rfl
  · rw [hs4, SymState.toState_getReg]
    simp only [decSymW2b.res, RegFile.get, E.eval, BinOp.eval, hs3_5, hw2a, hw2b, hm2c, hw2_rem]
  · rw [hmemB, hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide),
      hmemE _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> decide)]
    exact hs1_pos
  · rw [hmemB, hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide),
      hmemE _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> decide)]
    exact hs1_uinit
  · intro r
    have hr := r.isLt
    rw [show ADDR_EDGES + BitVec.ofNat 64 (8 * r.val) = BitVec.ofNat 64 (0x1110 + 8 * r.val) from by
        rw [show ADDR_EDGES = BitVec.ofNat 64 0x1110 from rfl, bv_ofNat_add],
      hmemB, hmemA _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; left; dsimp only
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact (hs2_eo r.val (Nat.zero_le _) r.isLt).1
  · rw [show ADDR_EDGES + 88#64 = BitVec.ofNat 64 (0x1110 + 88) from rfl, hmemB]; exact hs3_e11
  · intro ri
    have hri := ri.isLt
    rw [show ADDR_OWNERS + BitVec.ofNat 64 (8 * ri.val) = BitVec.ofNat 64 (0x1170 + 8 * ri.val) from by
        rw [show ADDR_OWNERS = BitVec.ofNat 64 0x1170 from rfl, bv_ofNat_add],
      hmemB, hmemA _ (fun rng hrng => by
        simp only [List.mem_singleton] at hrng; subst hrng; right; dsimp only
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    cases hk : ri.val with
    | zero =>
      have hri0 : ri = ⟨0, by decide⟩ := Fin.ext hk; subst hri0
      rw [hmemE _ (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> decide)]
      exact hs1_ow0
    | succ k =>
      have hri' : ri = ⟨k + 1, by omega⟩ := Fin.ext hk
      rw [hri']; exact (hs2_eo k (Nat.zero_le _) (by omega)).2
  · intro r hr
    rw [hregB r (fun hm => hr (reg_mem_of_subset rfl hm)), hregA r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hregE r (fun hm => hr (reg_mem_of_subset rfl hm)), hregP r (fun hm => hr (reg_mem_of_subset rfl hm))]
  · intro a ha; rw [hmemB, hmem03 a ha]

/-- A single-range frame with a literal base, in plain `Nat` form. -/
private theorem memFrame1 {s t : MachineState} {lo n : Nat} (hlo : lo < 2 ^ 64)
    (h : MemEqOutside [((BitVec.ofNat 64 lo).toNat, (BitVec.ofNat 64 lo).toNat + 8 * n)] s t) :
    ∀ a : Word, (a.toNat < lo ∨ lo + 8 * n ≤ a.toNat) → t.getMem a = s.getMem a := fun a ha =>
  h a (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; dsimp only
    rw [bv_ofNat_toNat_of_lt hlo]; exact ha)

private theorem dec_notMem {c : List Reg} (hsub : ∀ x ∈ c, x ∈ Reg.x1 :: decodeHMsgClob) {r : Reg}
    (hr : r ∉ decodeHMsgClob) (h1 : r ≠ .x1) : r ∉ c := fun hm => by
  rcases List.mem_cons.mp (hsub r hm) with h | h
  · exact h1 h
  · exact hr h

private theorem glV_one (ans : BitVec 256) :
    glV ans 1 = ((ans.extractLsb' 128 64).toNat % BGS_M2) / BGS_N0 := by
  simp [glV, glRankIdx]

private theorem glV_eleven (ans : BitVec 256) :
    glV ans 11 = ((ans.extractLsb' 192 64).toNat % BGS_M3) / BGS_NGL ^ 3 := by
  simp only [glV, show ¬ (11 < 8) by decide, ↓reduceIte]

/-- Full specification of `decode_hmsg` (`CODE_decode_hmsg`, 60 insns). -/
theorem decodeHMsg_spec {image : Image} {base : Word}
    (hcodeU : CodeAt image (base - 0xbc#64) CODE_unrank_shape)
    (hcodeD : CodeAt image base CODE_decode_hmsg)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base)
    (sp : Word) (hsp : s.getReg .x2 = sp) (hspAl : sp.toNat % 8 = 0)
    (hspLo : 0x8000 ≤ sp.toNat) (hspHi : sp.toNat ≤ DATA_BASE.toNat)
    (ans : BitVec 256)
    (hm0 : s.getMem ADDR_DIG = ans.extractLsb' 0 64)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = ans.extractLsb' 64 64)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = ans.extractLsb' 128 64)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64) :
    ∃ st cyc t,
      st ≤ 5500 ∧ cyc ≤ 6000 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      DecodedInMem t (decodeHMsg ans) ∧
      RegsPreserved decodeHMsgClob s t ∧
      MemEqOutside [(0x1100, 0x1500), (sp.toNat - 64, sp.toNat)] s t := by
  -- `[0..30]`
  obtain ⟨s4, hrunA, hs4_pc, hs4_4, hs4_7, hs4_10, hs4_12, hs4_17, hs4_pos, hs4_uinit, hs4_edges, hs4_e11,
    hs4_ow, hregA, hmemA⟩ := decodeHMsg_phaseA hcodeD s hro hpc ans hm0 hm1 hm2
  have hro4 : RodataAt s4 := hro.of_memEqOutside hmemA (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs4_dig3 : s4.getMem (ADDR_DIG + 24#64) = ans.extractLsb' 192 64 := by
    rw [hmemA _ (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; decide)]; exact hm3
  -- `[31]`: round 0
  have hw2_lt : (ans.extractLsb' 128 64).toNat % BGS_M2 < 2 ^ 64 :=
    lt_trans (Nat.mod_lt _ bgs_m2_pos) (by decide)
  obtain ⟨stC0, s5, hstC0_le, hrunC0, hs5_pc, hs5_17, hC0_dig, hregC0, hmemC0⟩ :=
    dec_call hcodeU hcodeD 31 (by decide) 0x068000ef#32 (BitVec.ofNat 21 104) rfl rfl (by decide)
      s4 hro4 hs4_pc ⟨0, by decide⟩ ((ans.extractLsb' 128 64).toNat % BGS_M2) BGS_N0 hw2_lt (by decide) (by decide)
      (BitVec.ofNat 64 0x1200) (by decide) (by decide) hs4_7 (by rw [hs4_10]; try rfl) hs4_12 hs4_17
  have hC0 := memFrame1 (lo := 0x1200) (n := 4) (by decide) hmemC0
  have hro5 : RodataAt s5 := hro4.of_memEqOutside hmemC0 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs5_4 : s5.getReg .x4 = s.getReg .x1 := by rw [hregC0 .x4 (by decide), hs4_4]
  have hs5_12 : s5.getReg .x12 = BitVec.ofNat 64 0x1200 := by rw [hregC0 .x12 (by decide), hs4_12]
  -- `[32..33]`
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) decBlkR1 := by
    simpa [decBlkR1] using CodeAt.sub hcodeD 32 2 (by decide)
  have hstR1 := symRun_reloc decSymR1 decIndepR1 hsubR1 s5 hs5_pc (by simp [Result.obligs, decSymR1.res, Oblig.all])
  set s6 := decSymR1.res.st.toState s5 (decSymR1.res.pc.eval s5 + ((base + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hs6
  have hs6_pc : s6.pc = base + BitVec.ofNat 64 (4 * 34) := by
    simp only [hs6, SymState.toState_pc, decSymR1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregR1 : RegsPreserved [.x10, .x12] s5 s6 := SymState.regsPreserved (by decide) s5 _
  have hR1 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil decMemNilR1 s5 _
  have hs6_10 : s6.getReg .x10 = 1#64 := by
    rw [hs6, SymState.toState_getReg]; simp only [decSymR1.res, RegFile.get, E.eval]
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * 1) := by
    rw [hs6, SymState.toState_getReg]; simp only [decSymR1.res, RegFile.get, E.eval, BinOp.eval, hs5_12]
    all_goals decide
  have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 (glV ans 1) := by
    rw [hregR1 .x17 (by decide), hs5_17, glV_one]
  -- `[34..48]`: GL rounds 1..4, 6..10
  obtain ⟨stG, cycG, s7, hstG_le, hcycG_le, hrunG, hs7_pc, hs7_12, hs7_17, hG_dig, hregG, hmemG⟩ :=
    dec_gl_loop hcodeU hcodeD ans 10 1 (by decide) (by decide) (by decide) (by decide) s6
      (rodataAt_of_memEq hro5 hR1) hs6_pc
      (by rw [hR1, hC0 _ (by decide)]; exact hs4_dig3) hs6_10 hs6_12 hs6_17
  have hG : ∀ a : Word, (a.toNat < 0x1240 ∨ 0x14c0 ≤ a.toNat) → s7.getMem a = s6.getMem a := fun a ha =>
    hmemG a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega)
  have hro7 : RodataAt s7 := (rodataAt_of_memEq hro5 hR1).of_memEqOutside hmemG (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs7_4 : s7.getReg .x4 = s.getReg .x1 := by
    rw [hregG .x4 (by decide), hregR1 .x4 (by decide), hs5_4]
  -- `[49..51]`: round 5 setup
  have hsubR5 : CodeAt image (base + BitVec.ofNat 64 (4 * 49)) decBlkR5 := by
    simpa [decBlkR5] using CodeAt.sub hcodeD 49 3 (by decide)
  have hstR5 := symRun_reloc decSymR5 decIndepR5 hsubR5 s7 hs7_pc (by simp [Result.obligs, decSymR5.res, Oblig.all])
  set s8 := decSymR5.res.st.toState s7 (decSymR5.res.pc.eval s7 + ((base + BitVec.ofNat 64 (4 * 49)) - 0x1000#64)) with hs8
  have hs8_pc : s8.pc = base + BitVec.ofNat 64 (4 * 52) := by
    simp only [hs8, SymState.toState_pc, decSymR5.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregR5 : RegsPreserved [.x7, .x10, .x12] s7 s8 := SymState.regsPreserved (by decide) s7 _
  have hR5 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil decMemNilR5 s7 _
  have hs8_7 : s8.getReg .x7 = BitVec.ofNat 64 BGS_NG := by
    rw [hs8, SymState.toState_getReg]; simp only [decSymR5.res, RegFile.get, E.eval]
  have hs8_10 : s8.getReg .x10 = BitVec.ofNat 64 (⟨2, by decide⟩ : Fin 4).val := by
    rw [hs8, SymState.toState_getReg]; simp only [decSymR5.res, RegFile.get, E.eval]
  have hs8_12 : s8.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * 5) := by
    rw [hs8, SymState.toState_getReg]; simp only [decSymR5.res, RegFile.get, E.eval, BinOp.eval, hs7_12]
    all_goals decide
  have hs8_17 : s8.getReg .x17 = BitVec.ofNat 64 (glV ans 11) := by rw [hregR5 .x17 (by decide), hs7_17]
  have hro8 : RodataAt s8 := rodataAt_of_memEq hro7 hR5
  -- `[52]`: round 5 (`G` shape)
  obtain ⟨stC5, s9, hstC5_le, hrunC5, hs9_pc, hs9_17, hC5_dig, hregC5, hmemC5⟩ :=
    dec_call hcodeU hcodeD 52 (by decide) 0x014000ef#32 (BitVec.ofNat 21 20) rfl rfl (by decide)
      s8 hro8 hs8_pc ⟨2, by decide⟩ (glV ans 11) BGS_NG (glV_lt ans 11) (by decide) (by decide)
      (BitVec.ofNat 64 (0x1200 + 64 * 5)) (by decide) (by decide) hs8_7 hs8_10 hs8_12 hs8_17
  have hC5 := memFrame1 (lo := 0x1200 + 64 * 5) (n := 5) (by decide) hmemC5
  have hro9 : RodataAt s9 := hro8.of_memEqOutside hmemC5 (fun rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng; decide)
  have hs9_4 : s9.getReg .x4 = s.getReg .x1 := by
    rw [hregC5 .x4 (by decide), hregR5 .x4 (by decide), hs7_4]
  have hs9_12 : s9.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * 5) := by
    rw [hregC5 .x12 (by decide), hs8_12]
  -- `[53..56]`: round 11 setup, `ra = tp`
  have hsubR11 : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) decBlkR11 := by
    simpa [decBlkR11] using CodeAt.sub hcodeD 53 4 (by decide)
  have hstR11 := symRun_reloc decSymR11 decIndepR11 hsubR11 s9 hs9_pc
    (by simp [Result.obligs, decSymR11.res, Oblig.all])
  set s10 := decSymR11.res.st.toState s9 (decSymR11.res.pc.eval s9 + ((base + BitVec.ofNat 64 (4 * 53)) - 0x1000#64)) with hs10
  have hs10_pc : s10.pc = base + BitVec.ofNat 64 (4 * 57) := by
    simp only [hs10, SymState.toState_pc, decSymR11.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregR11 : RegsPreserved [.x1, .x7, .x10, .x12] s9 s10 := SymState.regsPreserved (by decide) s9 _
  have hR11 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil decMemNilR11 s9 _
  have hs10_1 : s10.getReg .x1 = s.getReg .x1 := by
    rw [hs10, SymState.toState_getReg]; simp only [decSymR11.res, RegFile.get, E.eval, hs9_4]
  have hs10_7 : s10.getReg .x7 = BitVec.ofNat 64 BGS_NL := by
    rw [hs10, SymState.toState_getReg]; simp only [decSymR11.res, RegFile.get, E.eval]
  have hs10_10 : s10.getReg .x10 = BitVec.ofNat 64 (⟨3, by decide⟩ : Fin 4).val := by
    rw [hs10, SymState.toState_getReg]; simp only [decSymR11.res, RegFile.get, E.eval]
  have hs10_12 : s10.getReg .x12 = BitVec.ofNat 64 (0x1200 + 64 * 11) := by
    rw [hs10, SymState.toState_getReg]; simp only [decSymR11.res, RegFile.get, E.eval, BinOp.eval, hs9_12]
    all_goals decide
  have hs10_17 : s10.getReg .x17 = BitVec.ofNat 64 (glV ans 11 / BGS_NG) := by
    rw [hregR11 .x17 (by decide), hs9_17]
  have hro10 : RodataAt s10 := rodataAt_of_memEq hro9 hR11
  -- `[57..59]` + `unrank_shape`: round 11 (`L` shape), returning to the caller
  obtain ⟨stD, t, hstD_le, hrunD, ht_pc, -, hD_dig, hregD, hmemD⟩ :=
    dec_dig hcodeU hcodeD s10 hro10 hs10_pc ⟨3, by decide⟩ (glV ans 11 / BGS_NG) BGS_NL
      (lt_of_le_of_lt (Nat.div_le_self _ _) (glV_lt ans 11)) (by decide) (by decide)
      (BitVec.ofNat 64 (0x1200 + 64 * 11)) (by decide) (by decide) hs10_7 hs10_10 hs10_12 hs10_17
  have hD := memFrame1 (lo := 0x1200 + 64 * 11) (n := 4) (by decide) hmemD
  -- memory bookkeeping
  have hT9 : ∀ a : Word, (a.toNat < 0x14c0 ∨ 0x14e0 ≤ a.toNat) → t.getMem a = s9.getMem a := fun a ha => by
    rw [hD a (by omega), hR11 a]
  have hT7 : ∀ a : Word, (a.toNat < 0x1340 ∨ 0x1368 ≤ a.toNat) → a.toNat < 0x14c0 →
      t.getMem a = s7.getMem a := fun a ha ha' => by
    rw [hT9 a (by omega), hC5 a (by omega), hR5 a]
  have hT5 : ∀ a : Word, a.toNat < 0x1240 → t.getMem a = s5.getMem a := fun a ha => by
    rw [hT7 a (by omega) (by omega), hG a (by omega), hR1 a]
  have hT4 : ∀ a : Word, a.toNat < 0x1200 → t.getMem a = s4.getMem a := fun a ha => by
    rw [hT5 a (by omega), hC0 a (by omega)]
  have hv5 : glV ans 11 % BGS_NG = (decodeHMsg ans).rkG5.val := by
    rw [glV_eleven, decodeHMsg_rkG5]
  have hvL : glV ans 11 / BGS_NG % BGS_NL = (decodeHMsg ans).rkL.val := by
    rw [glV_eleven, decodeHMsg_rkL, Nat.div_div_eq_div_mul]
  have hb0 : stC0 ≤ 377 := le_trans hstC0_le (by decide)
  have hb5 : stC5 ≤ 467 := le_trans hstC5_le (by decide)
  have hbD : stD ≤ 460 := le_trans hstD_le (by decide)
  have hrun := ((((((hrunA.trans hrunC0).trans hstR1).trans hrunG).trans hstR5).trans hrunC5).trans hstR11).trans hrunD
  refine ⟨_, _, t, ?_, ?_, hrun, ?_, ?_, ?_, ?_⟩
  · simp [decSymR1.res, decSymR5.res, decSymR11.res]; omega
  · simp [decSymR1.res, decSymR5.res, decSymR11.res]; omega
  · rw [ht_pc, hs10_1]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT4 _ (by decide)]; exact hs4_pos
    · rw [hT4 _ (by decide)]; exact hs4_uinit
    · intro r
      rw [hT4 _ (by have := r.isLt; simp [ADDR_EDGES, BitVec.toNat_add]; omega)]; exact hs4_edges r
    · rw [hT4 _ (by decide)]; exact hs4_e11
    · intro ri
      rw [hT4 _ (by have := ri.isLt; simp [ADDR_OWNERS, BitVec.toNat_add]; omega)]; exact hs4_ow ri
    · intro j
      have hj := j.isLt
      have h1 := hC0_dig j
      rw [shapeDigits_eq] at h1
      rw [show ADDR_DIGS = BitVec.ofNat 64 0x1200 from rfl,
        hT5 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact h1
    · intro ri h0 h5 h11 j
      have hri := ri.isLt; have hj := j.isLt
      rw [show ADDR_DIGS + BitVec.ofNat 64 (64 * ri.val + 8 * j.val) =
          BitVec.ofNat 64 (0x1200 + 64 * ri.val + 8 * j.val) from by
          rw [show ADDR_DIGS = BitVec.ofNat 64 0x1200 from rfl, bv_ofNat_add, Nat.add_assoc],
        hT7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
        hG_dig ri.val (by omega) (by omega) h5 j, decodeHMsg_rkGL_glV ans ri h0 h5 h11]
    · intro j
      have hj := j.isLt
      have h1 := hC5_dig j
      rw [hv5, shapeDigits_eq] at h1
      rw [show ADDR_DIGS + BitVec.ofNat 64 (64 * 5 + 8 * j.val) =
          BitVec.ofNat 64 (0x1200 + 64 * 5) + BitVec.ofNat 64 (8 * j.val) from by
          rw [show ADDR_DIGS = BitVec.ofNat 64 0x1200 from rfl, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc],
        hT9 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact h1
    · intro j
      have hj := j.isLt
      have h1 := hD_dig j
      rw [hvL, shapeDigits_eq] at h1
      rw [show ADDR_DIGS + BitVec.ofNat 64 (64 * 11 + 8 * j.val) =
          BitVec.ofNat 64 (0x1200 + 64 * 11) + BitVec.ofNat 64 (8 * j.val) from by
          rw [show ADDR_DIGS = BitVec.ofNat 64 0x1200 from rfl, bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]]
      exact h1
  · intro r hr
    by_cases hr1 : r = .x1
    · subst hr1; rw [hregD .x1 (by decide), hs10_1]
    · rw [hregD r (dec_notMem (by decide) hr hr1), hregR11 r (dec_notMem (by decide) hr hr1),
        hregC5 r (dec_notMem (by decide) hr hr1), hregR5 r (dec_notMem (by decide) hr hr1),
        hregG r (dec_notMem (by decide) hr hr1), hregR1 r (dec_notMem (by decide) hr hr1),
        hregC0 r (dec_notMem (by decide) hr hr1), hregA r hr]
  · intro a ha
    have h0 := ha (0x1100, 0x1500) (by simp)
    dsimp only at h0
    rw [hD a (by omega), hR11 a, hC5 a (by omega), hR5 a, hG a (by omega), hR1 a, hC0 a (by omega),
      hmemA a (fun rng hrng => by simp only [List.mem_singleton] at hrng; subst hrng; dsimp only; omega)]

end ShrincsGolfCandidate.F5_2871.Machine.CommonSub
