import ShrincsGolfCandidate.V3.CarryVerifyAuth

namespace ShrincsGolfCandidate.V3.VerifyHt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps R2aVerifyCommon VerifyClimb VerifyDigits R2aHtLayout
open ShrincsGolfCandidate.R2a.Requests ShrincsGolfCandidate.R2a.Digits ShrincsGolfCandidate.R2a.Spec

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

set_option maxHeartbeats 0 in
shrincs_block compress20 := pathRun {} image 0 660 0x1b80 (pin hashBases .x20 20)
set_option maxHeartbeats 0 in
shrincs_block compress22 := pathRun {} image 0 660 0x1b80 (pin hashBases .x20 22)
set_option maxHeartbeats 0 in
shrincs_block compress23 := pathRun {} image 0 660 0x1b80 (pin hashBases .x20 23)
shrincs_block beginXmss := pathRun {} image 0x1c10 18 0x1bf8 (pin SymState.init .x12 0x2200)
shrincs_block commitLayer := pathRun {} image 0x17d4 15 0x1cbc (pin SymState.init .x12 0x2200)

private def compressResult : Fin 4 → Result
  | ⟨0, _⟩ => compress20.res
  | ⟨1, _⟩ => compress22.res
  | ⟨2, _⟩ => compress20.res
  | ⟨3, _⟩ => compress23.res

/-- Bytes the layer compress hashes: 384, or 448 for the 23-chain layer 3. -/
def compressBytes (l : Fin 4) : Nat := if l.val = 3 then 448 else 384

def authBase (l : Fin 4) : Nat := 0x80 + htSigOffR2a l + 16 * htL l

private theorem wotsCompress_header (layer leaf : Nat) (hl : layer < 4) (hf : leaf < 1024) :
    (28 : Word) ||| (BitVec.ofNat 64 layer <<< 8) ||| (BitVec.ofNat 64 leaf <<< 12) =
      w0WotsCompress layer leaf := by
  change (BitVec.ofNat 64 28 ||| _) ||| _ = _
  rw [word_or_shift _ _ _ (by decide) (by omega), word_or_shift _ _ _ (by omega) (by omega)]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096)]
  congr 1
  simp only [Nat.mul_comm, Nat.reducePow]

private theorem hashInput_block7 (s : MachineState) (w0 w1 : Word) (l : Nat) (hl : l ≤ 23)
    (ends : Fin l → Node129)
    (source : s.getReg .x10 = 0x2000) (len : s.getReg .x11 = 448)
    (words : ∀ i : Fin 56, s.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if h0 : i.val = 0 then w0
      else if h1 : i.val = 1 then w1
      else if h : i.val < 2 + 2 * l then
        let c : Fin l := ⟨(i.val - 2) / 2, by omega⟩
        if (i.val - 2) % 2 = 0 then (ends c).1 else (ends c).2.1
      else if i.val = 48 then wotsTopMask ends
      else 0) :
    hashInput s = qBlock7 l hl w0 w1 ends := by
  rw [hashInput_words s 0x2000 6 source len (by decide) (by decide)]
  unfold qBlock7 packWords
  refine congrArg (fun sum => (⟨6, BitVec.ofNat 3584 sum⟩ : Query)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (fun w : Word => w.toNat * 2 ^ (64 * i.val)) (words i)

set_option maxHeartbeats 3000000 in
private theorem compressWords6 (s : MachineState) (l : Fin 4) (hl : l.val < 3) (i : Fin 48) :
    ((compressResult l).toState s).getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if i.val = 0 then (28 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x26 <<< 12)
      else if i.val = 1 then s.getReg .x9
      else if i.val < 2 + 2 * htL l then
        if (i.val - 2) % 2 = 0 then (nodeAt s (endAddr ((i.val - 2) / 2))).1
        else (nodeAt s (endAddr ((i.val - 2) / 2))).2
      else if i.val = 46 then s.getMem 0x24c8 else 0 := by
  fin_cases l
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · exact absurd hl (by decide)

set_option maxHeartbeats 3000000 in
private theorem compressWords7 (s : MachineState) (i : Fin 56) :
    (compress23.res.toState s).getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) =
      if i.val = 0 then (28 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x26 <<< 12)
      else if i.val = 1 then s.getReg .x9
      else if i.val < 2 + 2 * 23 then
        if (i.val - 2) % 2 = 0 then (nodeAt s (endAddr ((i.val - 2) / 2))).1
        else (nodeAt s (endAddr ((i.val - 2) / 2))).2
      else if i.val = 48 then s.getMem 0x24c8 else 0 := by
  fin_cases i <;> rfl

private theorem compress_packet {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (st : ChainRegs s l treeIdx) (ends : Fin (htL l) → Node129)
    (data : ∀ j, nodeAt s (endAddr j.val) = node129To128 (ends j))
    (mask : s.getMem 0x24c8 = wotsTopMask ends) :
    hashInput ((compressResult l).toState s) =
      reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends := by
  let t := (compressResult l).toState s
  have srcArg : t.getReg .x10 = 0x2000 := by fin_cases l <;> rfl
  have hdr : (28 : Word) ||| (s.getReg .x8 <<< 8) ||| (s.getReg .x26 <<< 12) =
      w0WotsCompress l.val (htLeafIdx treeIdx l) := by
    rw [st.layerReg, st.leafReg, wotsCompress_header _ _ l.isLt (leafIndex_lt _ _)]
  by_cases h3 : l.val = 3
  · have hl : l = 3 := Fin.ext h3
    subst hl
    have lenArg : t.getReg .x11 = 448 := rfl
    have eq : reqWotsCompress (htL 3) (htL_le_23 3) (3 : Fin 4).val (htLeafIdx treeIdx 3) (htTreeAddr treeIdx 3) ends =
        qBlock7 (htL 3) (htL_le_23 3) (w0WotsCompress (3 : Fin 4).val (htLeafIdx treeIdx 3)) (htTreeAddr treeIdx 3) ends := by
      unfold reqWotsCompress
      rw [dif_neg (by decide)]
    rw [eq]
    apply hashInput_block7 t _ _ (htL 3) (htL_le_23 3) ends srcArg lenArg
    intro i
    rw [show t.getMem (BitVec.ofNat 64 (0x2000 + 8 * i.val)) = _ from compressWords7 s i]
    split
    · exact hdr
    · split
      · exact st.treeReg
      · split
        · rename_i h₀ h₁ hc
          have hc' : i.val < 2 + 2 * htL 3 := hc
          rw [dif_pos hc']
          let c : Fin (htL 3) := ⟨(i.val - 2) / 2, by change _ < 23; omega⟩
          rw [show nodeAt s (endAddr ((i.val - 2) / 2)) = node129To128 (ends c) from data c]
          rfl
        · rename_i h₀ h₁ hc
          rw [dif_neg (show ¬ i.val < 2 + 2 * htL 3 from hc), mask]
  · have hl3 : l.val < 3 := by have := l.isLt; omega
    have hle : htL l ≤ 22 := by fin_cases l <;> simp_all <;> decide
    have lenArg : t.getReg .x11 = 384 := by fin_cases l <;> first | rfl | exact absurd rfl h3
    have eq : reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) ends =
        qBlock6 (htL l) hle (w0WotsCompress l.val (htLeafIdx treeIdx l)) (htTreeAddr treeIdx l) ends := by
      unfold reqWotsCompress
      rw [dif_pos hle]
    rw [eq]
    apply hashInput_block6 t _ _ (htL l) hle ends srcArg lenArg
    intro i
    rw [compressWords6 s l hl3 i]
    split
    · exact hdr
    · split
      · exact st.treeReg
      · split
        · rename_i h₀ h₁ hc
          let c : Fin (htL l) := ⟨(i.val - 2) / 2, by omega⟩
          rw [show nodeAt s (endAddr ((i.val - 2) / 2)) = node129To128 (ends c) from data c]
          rfl
        · rw [mask]; rfl

theorem compress_run (answer : Tape) (i : Nat) {s : MachineState} {l : Fin 4} {treeIdx : Nat}
    (st : ChainsHead s l treeIdx (htL l)) (ends : Fin (htL l) → Node129)
    (data : ∀ j, nodeAt s (endAddr j.val) = node129To128 (ends j))
    (mask : s.getMem 0x24c8 = wotsTopMask ends) :
    let q := reqWotsCompress (htL l) (htL_le_23 l) l.val (htLeafIdx treeIdx l) (htTreeAddr treeIdx l)
      ends
    ∃ k c t, k ≤ 700 ∧ c ≤ 1700 ∧ VTrace image answer i s k c (compressBytes l / 64) 1 t ∧
      XmssHead t l 1 (htLeafIdx treeIdx l) (authBase l) (htTreeAddr treeIdx l) (loNode (answer i q)) ∧
      ∀ a : Word, a.toNat < 0x2000 ∨ 0x2220 ≤ a.toNat → t.getMem a = s.getMem a := by
  intro q
  let b := chainBranch.res.toState s
  let call := (compressResult l).toState b
  let after := writeHash call (answer i q)
  let t := beginXmss.res.toState after
  have branch : Steps image s 1 1 b := block_steps chainBranch
    (codeAt_drop image 0x1a88 674 rfl (by decide)) trivial (init_entry s st.pc)
  have go : b.pc = 0x1b80 := (chains_branch_pc st (Nat.le_refl _)).trans (if_neg (Nat.lt_irrefl _))
  have entry := pin_entry (hashBases_entry b _ go st.regs.src st.regs.dst)
    (show b.getReg .x20 = _ from st.regs.chainCount)
  have write : Steps image b (compressResult l).steps (compressResult l).cycles call := by
    fin_cases l
    · exact path_steps compress20 trivial entry
    · exact path_steps compress22 trivial entry
    · exact path_steps compress20 trivial entry
    · exact path_steps compress23 trivial entry
  have ec : fetch image call = some (.base .ECALL) := by
    fin_cases l
    · exact path_ecall compress20 trivial rfl
    · exact path_ecall compress22 trivial rfl
    · exact path_ecall compress20 trivial rfl
    · exact path_ecall compress23 trivial rfl
  have service : call.getReg .x5 = 0 := by fin_cases l <;> rfl
  have srcArg : call.getReg .x10 = 0x2000 := by fin_cases l <;> rfl
  have lenArg : call.getReg .x11 = BitVec.ofNat 64 (compressBytes l) := by fin_cases l <;> rfl
  have dstArg : call.getReg .x12 = 0x2200 := by fin_cases l <;> rfl
  have bregs : ChainRegs b l treeIdx := ⟨st.regs.src, st.regs.dst, st.regs.layerReg, st.regs.treeReg,
    st.regs.heightReg, st.regs.radix, st.regs.chainCount, st.regs.leafReg, st.regs.countMem, st.regs.signature⟩
  have packet : hashInput call = q := compress_packet bregs ends data mask
  have blocks : q.1 + 1 = compressBytes l / 64 := by
    rw [← packet]
    unfold hashInput
    rw [lenArg]
    dsimp only
    fin_cases l <;> rfl
  have trace : VTrace image answer i call 1 (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks 1 after :=
    VTrace.oneHash ec service (hashArguments_literal call _ 0x2200 srcArg lenArg dstArg (by fin_cases l <;> decide))
      packet (by unfold compressBytes at blocks; split at blocks <;> omega)
  have tail : Steps image after 15 18 t := path_steps beginXmss trivial
    (pin_entry (init_entry after (by fin_cases l <;> rfl)) (by fin_cases l <;> rfl))
  have whole := VTrace.ordinary (branch.trans write) (trace.trans (.ofSteps tail))
  have words (a : Word) := writeHash_words call (answer i q) 0x2200 dstArg a
  have qb : q.blocks = compressBytes l / 64 := blocks
  refine ⟨_, _, t, ?_, ?_, whole.costs rfl rfl (by rw [qb]; rfl) rfl, ?_, ?_⟩
  · fin_cases l <;> decide
  · rw [qb]; fin_cases l <;> decide
  · refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases l <;> rfl
    · fin_cases l <;> rfl
    · fin_cases l <;> exact st.regs.layerReg
    · change after.getMem 0x24e0 = _
      rw [writeHash_frame_above call _ 0x24e0 0x2200 dstArg (by decide)]
      fin_cases l <;> exact st.regs.countMem
    · fin_cases l <;> exact st.regs.heightReg
    · fin_cases l <;> exact st.regs.leafReg
    · have eq : t.getReg .x21 = s.getReg .x27 + (BitVec.ofNat 64 (htL l) <<< 4) := by fin_cases l <;> rfl
      rw [eq, st.regs.signature, BitVec.add_comm, chainAddress _ _ _]
      rfl
    · fin_cases l <;> exact st.regs.treeReg
    · change after.getMem 0x2200 = _
      rw [words]
      rfl
    · have w1 : after.getMem 0x2208 = (answer i q).extractLsb' 64 64 := by rw [words]; rfl
      have w2 : after.getMem 0x2210 = (answer i q).extractLsb' 128 64 := by rw [words]; rfl
      change merkleHi (after.getMem 0x2208) (rv64_remu (after.getMem 0x2210) 5) = _
      rw [w1, w2, ← loNode_hi]
  · intro a ha
    change after.getMem a = s.getMem a
    rw [writeHash_frame_outside call _ a 0x2200 dstArg (by decide) (by
      change a.toNat < 0x2200 ∨ 0x2200 + 24 < a.toNat
      omega)]
    apply result_frame_outside_constants (compressResult l) b 0x2000 0x21c0 a (by omega)
    fin_cases l <;> decide


private theorem nat_xor_one (n : Nat) :
    n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor]
  by_cases hpar : n % 2 = 0
  · rw [if_pos hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1) / 2 = (2 * q) / 2 := by omega
      rw [hd]
  · rw [if_neg hpar]
    obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have h1 : Nat.testBit 1 (k + 1) = false := by simp [Nat.testBit_succ]
      rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
      have hd : (2 * q + 1 - 1) / 2 = (2 * q + 1) / 2 := by omega
      rw [hd]


private theorem xmssPair_iff (l : Fin 4) (leaf k : Nat) (hl : leaf < htN l) (hk : k < htH l) :
    (leaf / 2 ^ k ^^^ 1) < xmssLevelCount (htN l) k ↔ ¬ (l.val = 3 ∧ 384 ≤ leaf ∧ k = 6) := by
  have hkb := htH_small l
  have small : k < 10 := by omega
  rw [nat_xor_one]
  fin_cases l <;> interval_cases k <;>
    norm_num [htN, htH, xmssLevelCount] at * <;> split_ifs <;> omega

theorem xmssOn_counts (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word)
    (auth : Nat → Node) (root : Node) (n : Nat) (hn : n ≤ htH l) (hl : leaf < htN l) :
    let r := xmssOn answer i l leaf tree auth root n
    r.calls ≤ n ∧ (r.node.isSome = true →
      r.calls = n - if l.val = 3 ∧ 384 ≤ leaf ∧ 6 < n then 1 else 0) := by
  induction n with
  | zero => simp [xmssOn]
  | succ n ih =>
    let prev := xmssOn answer i l leaf tree auth root n
    obtain ⟨le, exactCount⟩ := ih (by omega)
    change prev.calls ≤ n at le
    change prev.node.isSome = true →
      prev.calls = n - if l.val = 3 ∧ 384 ≤ leaf ∧ 6 < n then 1 else 0 at exactCount
    change (xmssOn answer i l leaf tree auth root (n + 1)).calls ≤ n + 1 ∧ _
    rw [xmssOn, show xmssOn answer i l leaf tree auth root n = prev from rfl]
    cases h : prev.node with
    | none =>
      dsimp only
      refine ⟨by omega, ?_⟩
      intro hf
      rw [h] at hf
      contradiction
    | some nd =>
      dsimp only
      have cc := exactCount (by rw [h]; rfl)
      have pair := xmssPair_iff l leaf n hl (by omega)
      by_cases paired : (leaf / 2 ^ n ^^^ 1) < xmssLevelCount (htN l) n
      · simp only [if_pos paired]
        refine ⟨by omega, fun _ => ?_⟩
        have hit := pair.mp paired
        by_cases miss : l.val = 3 ∧ 384 ≤ leaf
        · have hs : n ≠ 6 := fun h => hit ⟨miss.1, miss.2, h⟩
          by_cases hlt : 6 < n
          · rw [cc, if_pos ⟨miss.1, miss.2, hlt⟩, if_pos ⟨miss.1, miss.2, by omega⟩]
            omega
          · rw [cc, if_neg (by omega : ¬ (l.val = 3 ∧ 384 ≤ leaf ∧ 6 < n)),
              if_neg (by omega : ¬ (l.val = 3 ∧ 384 ≤ leaf ∧ 6 < n + 1))]
            omega
        · rw [cc, if_neg (fun h => miss ⟨h.1, h.2.1⟩), if_neg (fun h => miss ⟨h.1, h.2.1⟩)]
          omega
      · rw [if_neg paired]
        by_cases zero : auth n = (0, 0)
        · rw [if_pos zero]
          refine ⟨by omega, fun _ => ?_⟩
          have hit : l.val = 3 ∧ 384 ≤ leaf ∧ n = 6 := by by_contra nh; exact paired (pair.mpr nh)
          rw [cc, if_neg (by omega : ¬ (l.val = 3 ∧ 384 ≤ leaf ∧ 6 < n)),
            if_pos ⟨hit.1, hit.2.1, by omega⟩]
          omega
        · rw [if_neg zero]
          refine ⟨by dsimp only; omega, ?_⟩
          intro hf; contradiction

theorem xmssOn_congr (answer : Tape) (i : Nat) (l : Fin 4) (leaf : Nat) (tree : Word)
    (a b : Nat → Node) (root : Node) (n : Nat) (eq : ∀ j < n, a j = b j) :
    xmssOn answer i l leaf tree a root n = xmssOn answer i l leaf tree b root n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [xmssOn, xmssOn, ih (fun j hj => eq j (by omega)), eq n (by omega)]


end ShrincsGolfCandidate.V3.VerifyHt
