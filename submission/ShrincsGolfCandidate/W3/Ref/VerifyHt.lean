import ShrincsGolfCandidate.W3.Ref.VerifyBase

/-!
# Wave 3 Verifier Stage 3 (`stageHt`, `idx 404..501`, `≤ 440,006` cycles)

Proves exact `OracleComp HashSpec` refinement and tight cycle ceiling for the 5-layer
hypertree `(9, 9, 9, 8, 8)` with aligned 16B nodes at `0x06E0`, 3B WOTS+C counters at
`0x0FD4`, and WOTS+C target sum `WOTS_TARGET_SUM = 670` (`590` chain steps per valid layer):
* `exec_wotsChains_loop` (`idx 448..471`, `20` chains via aligned `ld`/`sd` + `procChain`)
* `exec_htLayer` (`idx 410..501`, single layer `≤ 88,000` cycles, early reject on bad `digestC`)
* `exec_stageHt` (`idx 404..501`, all 5 layers `≤ 440,006` cycles)
-/

namespace ShrincsGolfCandidate.W3.Ref
open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W3.Asm ShrincsGolfCandidate.W3.Spec ShrincsGolfCandidate.W3.Prog
open RiscvZkvm.Rv64 MachineState OracleComp

/-! ### 1. Arithmetic, header-packing, and WOTS+C step-sum helpers -/

private theorem alignToDword_of_lt8_ht {k : Nat} (hk : k < 8) :
    alignToDword (BitVec.ofNat 64 k) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  unfold alignToDword
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have h : k &&& (0xFFFFFFFFFFFFFFF8#64 : Word).toNat = 0 := by
    interval_cases k <;> decide
  simpa using h

private theorem and_mask_pow2_eq_mod {n k : Nat} :
    (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (n % 2 ^ k) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  cases decide (i < k) <;> simp

private theorem ushiftRight_eq_div_pow2 {n k : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n >>> k) = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have hle : n / 2 ^ k ≤ n := Nat.div_le_self n (2 ^ k)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]

private def htHdrBase (l : Fin 5) (treeIdx : Nat) : Word :=
  (BitVec.ofNat 64 treeIdx <<< 16) ||| (BitVec.ofNat 64 l.val <<< 8)

private theorem htHdrBase_or_tag (tag : Byte) (l : Fin 5) {treeIdx : Nat} (ht : treeIdx < 2 ^ 48) :
    (htHdrBase l treeIdx ||| tag.zeroExtend 64) =
      addrHdrW0 tag (layerByte l) (addr48 treeIdx) := by
  have hl : l.val < 2 ^ 8 := Nat.lt_trans l.isLt (by decide)
  rw [addrHdrW0_eq_or]
  have hlayer : (layerByte l).zeroExtend 64 = BitVec.ofNat 64 l.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [layerByte, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : l.val < 2 ^ 64)]
  have htree : (addr48 treeIdx).zeroExtend 64 = BitVec.ofNat 64 treeIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr48, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : treeIdx < 2 ^ 64)]
  rw [hlayer, htree, htHdrBase]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or]; cases (BitVec.ofNat 64 treeIdx <<< 16).getLsbD i <;>
    cases (BitVec.ofNat 64 l.val <<< 8).getLsbD i <;> cases (tag.zeroExtend 64).getLsbD i <;> rfl

private theorem addrHdrW1_leafOnly {leafIdx : Nat} (hl : leafIdx < 2 ^ 16) :
    BitVec.ofNat 64 leafIdx = addrHdrW1 (addr16 leafIdx) 0#16 0#16 0#16 := by
  rw [addrHdrW1_eq_or]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  have h1 : ((0#64 : Word) <<< 16) = 0#64 := rfl
  have h2 : ((0#64 : Word) <<< 32) = 0#64 := rfl
  have h3 : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [hz, h1, h2, h3, BitVec.or_zero, BitVec.or_zero, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : leafIdx < 2 ^ 64)]

private theorem addrHdrW1_wotsChain {leafIdx cIdx d : Nat}
    (hl : leafIdx < 2 ^ 16) (hc : cIdx < 2 ^ 16) (hd : d < 2 ^ 16) :
    ((BitVec.ofNat 64 leafIdx ||| (BitVec.ofNat 64 cIdx <<< 16)) ||| (BitVec.ofNat 64 d <<< 32)) =
      addrHdrW1 (addr16 leafIdx) (addr16 cIdx) (addr16 d) 0#16 := by
  rw [addrHdrW1_eq_or]
  have hz : (0#16 : BitVec 16).zeroExtend 64 = 0#64 := rfl
  have h3 : ((0#64 : Word) <<< 48) = 0#64 := rfl
  rw [hz, h3, BitVec.or_zero]
  have ha : (addr16 leafIdx).zeroExtend 64 = BitVec.ofNat 64 leafIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt (by omega : leafIdx < 2 ^ 64)]
  have hb : (addr16 cIdx).zeroExtend 64 = BitVec.ofNat 64 cIdx := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega : cIdx < 2 ^ 64)]
  have hc' : (addr16 d).zeroExtend 64 = BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr16, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  rw [ha, hb, hc']

private theorem wotsDigit_zext64 (d : BitVec 6) :
    (d.zeroExtend 8).zeroExtend 64 = BitVec.ofNat 64 d.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hd := d.isLt
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 8), Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64)]

private theorem wotsSteps_sub (d : BitVec 6) :
    63#64 - BitVec.ofNat 64 d.toNat = BitVec.ofNat 64 (WOTS_MAX_STEP - d.toNat) := by
  have hd := d.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, show (63#64 : Word).toNat = 63 by decide,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : d.toNat < 2 ^ 64),
    show WOTS_MAX_STEP = 63 from rfl]
  rw [show 2 ^ 64 - d.toNat + 63 = 2 ^ 64 + (63 - d.toNat) by omega, Nat.add_mod_left]

private def wotsRemSteps (dig : BitVec 256) : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, idx =>
      (if h : idx < 20 then WOTS_MAX_STEP - (wotsDigit dig ⟨idx, h⟩).toNat else 0) +
      wotsRemSteps dig rem (idx + 1)

private theorem foldl_add_init {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f a), ih (f a)]; omega

private theorem wotsRemSteps_eq_foldl (dig : BitVec 256) :
    ∀ (rem idx : Nat), idx + rem = 20 →
      wotsRemSteps dig rem idx =
        ((List.finRange 20).drop idx).foldl (fun acc i => acc + (WOTS_MAX_STEP - (wotsDigit dig i).toNat)) 0
  | 0, idx, h => by
      have : idx = 20 := by omega
      subst this; rw [List.drop_eq_nil_of_le (by simp)]; rfl
  | rem + 1, idx, h => by
      have hlt : idx < 20 := by omega
      have hdrop : (List.finRange 20).drop idx = ⟨idx, hlt⟩ :: (List.finRange 20).drop (idx + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp
      rw [hdrop, List.foldl_cons, Nat.zero_add, foldl_add_init, wotsRemSteps, dif_pos hlt,
        wotsRemSteps_eq_foldl dig rem (idx + 1) (by omega)]

private theorem wotsRemSteps_20 (dig : BitVec 256) (hgood : wotsDigestGood dig = true) :
    wotsRemSteps dig 20 0 = WOTS_VERIFY_CHAIN_STEPS := by
  rw [wotsRemSteps_eq_foldl dig 20 0 (by omega), List.drop_zero]
  exact wotsVerify_sum_steps dig hgood

private theorem add_320_shl4_eq_layerNodeBytes (sigBase : Word) (hp : Nat) (hhp : hp ≤ 9) :
    (sigBase + 320#64) + (BitVec.ofNat 64 hp <<< (4#64 : Word).toNat) =
      sigBase + BitVec.ofNat 64 (layerNodeBytes hp) := by
  have hsh : (BitVec.ofNat 64 hp <<< (4#64 : Word).toNat) = BitVec.ofNat 64 (16 * hp) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (4#64 : Word).toNat = 4 by decide,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : hp < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : hp * 2 ^ 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * hp < 2 ^ 64)]; omega
  rw [hsh, add_word_const]
  exact congrArg (sigBase + ·) (congrArg (BitVec.ofNat 64)
    (by unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega))

private theorem layerPos_lt (pos : BitVec 43) (l : Fin 5) : layerPos pos l < 2 ^ 43 := by
  unfold layerPos
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) pos.isLt

private theorem layerHeight_lt3 {l : Fin 5} (hl : l.val < 3) : layerHeight l = 9 := by
  fin_cases l <;> simp_all [layerHeight]

private theorem layerHeight_ge3 {l : Fin 5} (hl : ¬ l.val < 3) : layerHeight l = 8 := by
  fin_cases l <;> simp_all [layerHeight]

private theorem layerPos_zero (pos : BitVec 43) :
    pos.zeroExtend 64 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5)) := by
  apply BitVec.eq_of_toNat_eq
  have hlt := pos.isLt
  have h0 : layerPos pos (0 : Fin 5) = pos.toNat := by
    change pos.toNat / 2 ^ 0 = pos.toNat; simp
  rw [h0, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pos.toNat < 2 ^ 64)]

private theorem layerTreeIdx_0 (pos : BitVec 43) : layerTreeIdx pos (0 : Fin 5) = layerPos pos (1 : Fin 5) := by
  unfold layerTreeIdx layerPos layerPosShift layerHeight; simp
private theorem layerTreeIdx_1 (pos : BitVec 43) : layerTreeIdx pos (1 : Fin 5) = layerPos pos (2 : Fin 5) := by
  unfold layerTreeIdx layerPos layerPosShift layerHeight; simp [Nat.div_div_eq_div_mul]
private theorem layerTreeIdx_2 (pos : BitVec 43) : layerTreeIdx pos (2 : Fin 5) = layerPos pos (3 : Fin 5) := by
  unfold layerTreeIdx layerPos layerPosShift layerHeight; simp [Nat.div_div_eq_div_mul]
private theorem layerTreeIdx_3 (pos : BitVec 43) : layerTreeIdx pos (3 : Fin 5) = layerPos pos (4 : Fin 5) := by
  unfold layerTreeIdx layerPos layerPosShift layerHeight; simp [Nat.div_div_eq_div_mul]

private theorem sub_step {a b c d e : Nat} (h1 : a - b ≤ c) (h2 : c - d ≤ e) : a - (b + d) ≤ e := by
  rw [← Nat.sub_sub]; exact Nat.le_trans (Nat.sub_le_sub_right h1 d) h2

private theorem fuel_tail_from_sub {fuel fuelX : Nat}
    (hfuel : 10000 ≤ fuel) (h2 : fuel - (9300 + 695) ≤ fuelX) :
    5 ≤ fuelX ∧ fuel - 10000 ≤ fuelX - 5 := by omega

private theorem ht_fuel_5 {fuel f1 f2 f3 f4 f5 : Nat}
    (hf1 : fuel - 6 - 10000 ≤ f1) (hf2 : f1 - 10000 ≤ f2)
    (hf3 : f2 - 10000 ≤ f3) (hf4 : f3 - 10000 ≤ f4) (hf5 : f4 - 10000 ≤ f5) :
    fuel - 50010 ≤ f5 := by
  rw [Nat.sub_sub] at hf1
  have h2 := sub_step hf1 hf2
  have h3 := sub_step h2 hf3
  have h4 := sub_step h3 hf4
  have h5 := sub_step h4 hf5
  exact Nat.le_trans (Nat.sub_le_sub_left (by decide : 6 + 10000 + 10000 + 10000 + 10000 + 10000 ≤ 50010) fuel) h5

/-! ### 2. Inner 20-chain WOTS+C verification loop (`idx 448..471`) -/

private theorem exec_wotsChains_loop {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (l : Fin 5) (hp : Nat) (treeIdx leafIdx : Nat) (dig : BitVec 256)
    (lsig : LayerSig hp) (sigBase ctrNext : Word)
    (htree : treeIdx < 2 ^ 48) (hleaf : leafIdx < 2 ^ 16)
    (hsig_al : sigBase.toNat % 8 = 0)
    (hsig_rng : sigBase.toNat + layerNodeBytes hp ≤ ADDR_HASH_IN)
    (cont : (Fin 20 → Bytes 16) → OracleComp HashSpec (Exit × Nat)) (maxRestCyc : Nat) :
    ∀ (rem cIdx : Nat) (acc : Fin 20 → Bytes 16) (fuel : Nat) (s : MachineState),
      1 ≤ rem → cIdx + rem = 20 →
      42 * rem + 13 * wotsRemSteps dig rem cIdx ≤ fuel →
      s.pc = pcOf 448 →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 treeIdx →
      s.getReg s1 = BitVec.ofNat 64 l.val →
      s.getReg s2 = sigBase + BitVec.ofNat 64 (16 * cIdx) →
      s.getReg s3 = BitVec.ofNat 64 hp →
      s.getReg s4 = BitVec.ofNat 64 leafIdx →
      s.getReg s5 = ((1#64 : Word) <<< 32) →
      s.getReg s6 = BitVec.ofNat 64 cIdx →
      s.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) →
      s.getReg s8 = htHdrBase l treeIdx →
      s.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx) →
      s.getReg s10 = ctrNext →
      (∀ i : Fin 20, s.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)) = (wotsDigit dig i).zeroExtend 8) →
      (∀ k : Fin 20, k.val < cIdx → Words16At s (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)) (acc k)) →
      BytesAt s sigBase (encodeLayerNodes lsig) →
      InputMem s msg pk (encodeSig p) →
      (∀ (pks : Fin 20 → Bytes 16) (s' : MachineState) (fuel' : Nat),
        fuel - (42 * rem + 13 * wotsRemSteps dig rem cIdx) ≤ fuel' →
        s'.pc = pcOf 472 →
        s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
        s'.getReg s0 = BitVec.ofNat 64 treeIdx →
        s'.getReg s1 = BitVec.ofNat 64 l.val →
        s'.getReg s2 = sigBase + 320#64 →
        s'.getReg s3 = BitVec.ofNat 64 hp →
        s'.getReg s4 = BitVec.ofNat 64 leafIdx →
        s'.getReg s5 = ((1#64 : Word) <<< 32) →
        s'.getReg s8 = htHdrBase l treeIdx →
        s'.getReg s10 = ctrNext →
        (∀ k : Fin 20, Words16At s' (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)) (pks k)) →
        BytesAt s' sigBase (encodeLayerNodes lsig) →
        InputMem s' msg pk (encodeSig p) →
        ExecMatches verifyImage fuel' s' (cont pks) maxRestCyc) →
      ExecMatches verifyImage fuel s
        (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig rem cIdx acc >>= fun pks =>
          (fun r => (r.1, wotsRemSteps dig rem cIdx + r.2)) <$> cont pks)
        (42 * rem + 142 * wotsRemSteps dig rem cIdx + maxRestCyc) := by
  have hst := codeAt_verify_stageHt
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
  have hWP : ADDR_WOTS_PK = 0x2280 := rfl
  have hWD : ADDR_WOTS_DIGITS = 0x2400 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsig_len : layerNodeBytes hp = 320 + 16 * hp := by
    unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
  have hA0 : (0x2000#64 : Word) + 0x1A0#64 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
  have hA8 : (0x2000#64 : Word) + 0x1A8#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
  have hC0_to : (BitVec.ofNat 64 ADDR_CUR_NODE).toNat = 0x21A0 := by decide
  have hC8_to : (BitVec.ofNat 64 ADDR_CUR_NODE + 8#64).toNat = 0x21A8 := by decide
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem ih =>
      intro cIdx acc fuel s _ hsum hfuel hpc hgp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hs10
        hdigs hacc hlay hin hcont
      have hc20 : cIdx < 20 := by omega
      let cF : Fin 20 := ⟨cIdx, hc20⟩
      let dV : Nat := (wotsDigit dig cF).toNat
      have hd_lt : dV < 64 := (wotsDigit dig cF).isLt
      let stV : Nat := WOTS_MAX_STEP - dV
      have hws : Words16At s (sigBase + BitVec.ofNat 64 (16 * cIdx)) (lsig.wotsSig cF) :=
        words16At_layerNodes_wotsSig hsig_al (by omega) hlay cF
      have hs2_0_to : (sigBase + BitVec.ofNat 64 (16 * cIdx)).toNat = sigBase.toNat + 16 * cIdx := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * cIdx < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      have hs2_8_to : (sigBase + BitVec.ofNat 64 (16 * cIdx) + 8#64).toNat = sigBase.toNat + 16 * cIdx + 8 := by
        rw [BitVec.toNat_add, hs2_0_to, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
      -- 1. blk_W1 (448..452, 5 steps): copy wotsSig[cIdx] -> CUR_NODE, s2 += 16
      have hW1 : Steps verifyImage s 5 5 (blk_W1.res.toState s) := by
        refine symRun_sound blk_W1 (codeAt_of_stage hst (off := 44) (len := 5) (by decide)) s hpc ?_
        simp only [blk_W1.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hgp, hs2, SCRATCH_BASE, BitVec.add_zero, hA0, hA8, accessValid, rangeValid]
        repeat' (apply And.intro)
        all_goals first
          | exact True.intro
          | (rw [hs2_0_to]; simp; omega)
          | (rw [hs2_8_to]; simp; omega)
          | (rw [hC0_to]; simp; omega)
          | (rw [hC8_to]; simp; omega)
          | (intro h; have := congrArg BitVec.toNat h
             simp only [hs2_8_to, hC0_to] at this; omega)
      set b1 := blk_W1.res.toState s
      have hb1_pc : b1.pc = pcOf 453 := by simp [b1, blk_W1.res, E.eval, pcOf]
      have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_W1.res, RegFile.get, E.eval, hgp]
      have hb1_s0 : b1.getReg s0 = BitVec.ofNat 64 treeIdx := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs0]
      have hb1_s1 : b1.getReg s1 = BitVec.ofNat 64 l.val := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs1]
      have hb1_s2 : b1.getReg s2 = sigBase + BitVec.ofNat 64 (16 * (cIdx + 1)) := by
        simp only [b1, blk_W1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs2]
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, add_word_const]
        exact congrArg (sigBase + ·) (congrArg (BitVec.ofNat 64) (by omega))
      have hb1_s3 : b1.getReg s3 = BitVec.ofNat 64 hp := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs3]
      have hb1_s4 : b1.getReg s4 = BitVec.ofNat 64 leafIdx := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs4]
      have hb1_s5 : b1.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs5]
      have hb1_s6 : b1.getReg s6 = BitVec.ofNat 64 cIdx := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs6]
      have hb1_s7 : b1.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs7]
      have hb1_s8 : b1.getReg s8 = htHdrBase l treeIdx := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs8]
      have hb1_s9 : b1.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx) := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs9]
      have hb1_s10 : b1.getReg s10 = ctrNext := by simp [b1, blk_W1.res, RegFile.get, E.eval, hs10]
      have hb1_cur : Words16At b1 (BitVec.ofNat 64 ADDR_CUR_NODE) (lsig.wotsSig cF) := by
        constructor
        · simp only [b1, blk_W1.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hgp, hs2, SCRATCH_BASE, hA0, hA8,
            if_neg (by decide : BitVec.ofNat 64 ADDR_CUR_NODE ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64), ite_true]
          exact hws.1
        · simp only [b1, blk_W1.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hgp, hs2, SCRATCH_BASE, hA8, ite_true]
          exact hws.2
      have hb1_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE →
          wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 → b1.getMem wa = s.getMem wa := by
        intro wa h0 h8
        exact Result.toState_getMem_frame blk_W1.res s wa (by
          simp only [blk_W1.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl) <;> simp only [Addr.eval, E.eval, hgp, SCRATCH_BASE, hA0, hA8]
          · exact h8
          · exact h0)
      -- 2. insn 453 (lbu t0 s9 0, 1 step)
      have hb1_dig : b1.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx)) = (wotsDigit dig cF).zeroExtend 8 := by
        have hto : (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx)).toNat = ADDR_WOTS_DIGITS + cIdx := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hal_to : (alignToDword (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx))).toNat =
            (ADDR_WOTS_DIGITS + cIdx) - (ADDR_WOTS_DIGITS + cIdx) % 8 := by
          have := alignToDword_toNat (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + cIdx))
          rw [hto] at this; omega
        unfold MachineState.getByte
        rw [hb1_fr _
          (by intro h; have := congrArg BitVec.toNat h; rw [hal_to, hC0_to] at this; omega)
          (by intro h; have := congrArg BitVec.toNat h; rw [hal_to, hC8_to] at this; omega)]
        exact hdigs cF
      let s454 := (b1.setReg t0 (BitVec.ofNat 64 dV)).setPC (pcOf 454)
      have st453 : Steps verifyImage b1 1 1 s454 :=
        (Asm.step_lbu (fetch_stage_at hst (off := 49) (by rfl) (decode_lbu ..) hb1_pc)
          (by rw [hb1_s9, signExtend12_zero, BitVec.add_zero,
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).of_state_eq
          (by simp only [s454, hb1_s9, signExtend12_zero, BitVec.add_zero, hb1_dig, wotsDigit_zext64, hb1_pc]
              rw [show pcOf 453 + 4#64 = pcOf 454 by decide])
      -- 3. blk_W2 (454..463, 10 steps) -> call procChain
      have hW2 : Steps verifyImage s454 10 10 (blk_W2.res.toState s454) :=
        symRun_sound blk_W2 (codeAt_of_stage hst (off := 50) (len := 10) (by decide)) s454 (pc_setPC' _ _)
          (by simp [blk_W2.res, Result.obligs, Oblig.all])
      set b2 := blk_W2.res.toState s454
      have hs454_reg : ∀ r : Reg, r ≠ t0 → s454.getReg r = b1.getReg r := fun r hr => by
        simp only [s454, getReg_setPC, getReg_setReg_ne _ _ _ _ hr.symm]
      have hb2_pc : b2.pc = pcOf OFF_CHAIN := by simp [b2, blk_W2.res, E.eval, pcOf, OFF_CHAIN]
      have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg gp (by decide), hb1_gp]
      have hb2_s0 : b2.getReg s0 = BitVec.ofNat 64 treeIdx := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s0 (by decide), hb1_s0]
      have hb2_s1 : b2.getReg s1 = BitVec.ofNat 64 l.val := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s1 (by decide), hb1_s1]
      have hb2_s2 : b2.getReg s2 = sigBase + BitVec.ofNat 64 (16 * (cIdx + 1)) := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s2 (by decide), hb1_s2]
      have hb2_s3 : b2.getReg s3 = BitVec.ofNat 64 hp := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s3 (by decide), hb1_s3]
      have hb2_s4 : b2.getReg s4 = BitVec.ofNat 64 leafIdx := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s4 (by decide), hb1_s4]
      have hb2_s5 : b2.getReg s5 = ((1#64 : Word) <<< 32) := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s5 (by decide), hb1_s5]
      have hb2_s6 : b2.getReg s6 = BitVec.ofNat 64 cIdx := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s6 (by decide), hb1_s6]
      have hb2_s7 : b2.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s7 (by decide), hb1_s7]
      have hb2_s8 : b2.getReg s8 = htHdrBase l treeIdx := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s8 (by decide), hb1_s8]
      have hb2_s9 : b2.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + (cIdx + 1)) := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hs454_reg s9 (by decide), hb1_s9]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hb2_s10 : b2.getReg s10 = ctrNext := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s10 (by decide), hb1_s10]
      have hb2_ra : b2.getReg ra = pcOf 464 := by simp [b2, blk_W2.res, RegFile.get, E.eval, pcOf]
      have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 stV := by
        have ht0_454 : s454.getReg t0 = BitVec.ofNat 64 dV := by
          dsimp only [s454]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, ht0_454]
        exact wotsSteps_sub (wotsDigit dig cF)
      have hb2_a1 : b2.getReg a1 = addrHdrW0 TAG_CHAIN (layerByte l) (addr48 treeIdx) := by
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hs454_reg s8 (by decide), hb1_s8]
        exact htHdrBase_or_tag TAG_CHAIN l htree
      have hb2_a2 : b2.getReg a2 = addrHdrW1 (addr16 leafIdx) (addr16 cIdx) (addr16 dV) 0#16 := by
        have ht0_454 : s454.getReg t0 = BitVec.ofNat 64 dV := by
          dsimp only [s454]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
        simp only [b2, blk_W2.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hs454_reg s4 (by decide), hs454_reg s6 (by decide), hb1_s4, hb1_s6, ht0_454]
        simpa [BitVec.toNat_ofNat] using addrHdrW1_wotsChain hleaf (by omega) (by omega)
      have hb2_a3 : b2.getReg a3 = ((1#64 : Word) <<< 32) := by
        simp [b2, blk_W2.res, RegFile.get, E.eval, hs454_reg s5 (by decide), hb1_s5]
      have hb2_mem : ∀ wa, b2.getMem wa = b1.getMem wa := fun _ => by
        simp only [b2, blk_W2.res, Result.toState_getMem, memEval, s454, getMem_setPC, getMem_setReg]
      have hpre16 : Steps verifyImage s 16 16 b2 :=
        Steps.of_eq (Steps.trans hW1 (Steps.trans st453 hW2)) (by omega) (by omega)
      -- 4. Call exec_procChain_wots (`18 + 13 * stV` fuel, `18 + 142 * stV` cycles)
      have hrem_eq : wotsRemSteps dig (rem + 1) cIdx = stV + wotsRemSteps dig rem (cIdx + 1) := by
        simp [wotsRemSteps, hc20, stV, dV, cF]
      have hspec_w :
          (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig (rem + 1) cIdx acc >>= fun pks =>
            (fun r => (r.1, wotsRemSteps dig (rem + 1) cIdx + r.2)) <$> cont pks) =
          (wotsChain l treeIdx leafIdx cIdx dV stV (lsig.wotsSig cF) >>= fun ep =>
            (fun r => (r.1, stV + r.2)) <$>
              (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig rem (cIdx + 1)
                (fun j => if j.val == cIdx then ep else acc j) >>= fun pks =>
                  (fun r => (r.1, wotsRemSteps dig rem (cIdx + 1) + r.2)) <$> cont pks)) := by
        conv_lhs => rw [wotsVerifyChains, wotsVerifyOneChain, dif_pos hc20]
        rw [hrem_eq]
        simp only [bind_assoc, map_bind, Functor.map_map]
        refine bind_congr fun ep => bind_congr fun pks => ?_
        exact congrArg (· <$> cont pks) (funext fun r => Prod.ext rfl (by omega))
      rw [hrem_eq] at hfuel
      refine ((ExecMatches.of_steps (by omega : 16 ≤ fuel) hpre16
        (maxCyc := 18 + 142 * stV + (8 + (42 * rem + 142 * wotsRemSteps dig rem (cIdx + 1) + maxRestCyc)))
        ?_).of_spec_eq hspec_w.symm).mono_cycles (by rw [hrem_eq]; omega)
      refine exec_procChain_wots codeAt_verify_chain l treeIdx leafIdx cIdx dV stV (lsig.wotsSig cF)
        (by dsimp only [stV, WOTS_MAX_STEP]; omega) (fuel - 16)
        (8 + (42 * rem + 142 * wotsRemSteps dig rem (cIdx + 1) + maxRestCyc)) b2
        (by omega) hb2_pc hb2_gp hb2_a0 hb2_a1 hb2_a2 hb2_a3
        ⟨by rw [hb2_mem]; exact hb1_cur.1, by rw [hb2_mem]; exact hb1_cur.2⟩
        (by rw [hb2_ra]; decide) _ ?_
      intro sC ep fuelC hfuelC ⟨hsC_pc, hsC_reg, hsC_cur, hsC_mem⟩
      rw [hb2_ra] at hsC_pc
      have hsC_gp : sC.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hsC_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_gp]
      have hsC_s0 : sC.getReg s0 = BitVec.ofNat 64 treeIdx := by
        rw [hsC_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s0]
      have hsC_s1 : sC.getReg s1 = BitVec.ofNat 64 l.val := by
        rw [hsC_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s1]
      have hsC_s2 : sC.getReg s2 = sigBase + BitVec.ofNat 64 (16 * (cIdx + 1)) := by
        rw [hsC_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s2]
      have hsC_s3 : sC.getReg s3 = BitVec.ofNat 64 hp := by
        rw [hsC_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s3]
      have hsC_s4 : sC.getReg s4 = BitVec.ofNat 64 leafIdx := by
        rw [hsC_reg s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s4]
      have hsC_s5 : sC.getReg s5 = ((1#64 : Word) <<< 32) := by
        rw [hsC_reg s5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s5]
      have hsC_s6 : sC.getReg s6 = BitVec.ofNat 64 cIdx := by
        rw [hsC_reg s6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s6]
      have hsC_s7 : sC.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) := by
        rw [hsC_reg s7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s7]
      have hsC_s8 : sC.getReg s8 = htHdrBase l treeIdx := by
        rw [hsC_reg s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s8]
      have hsC_s9 : sC.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + (cIdx + 1)) := by
        rw [hsC_reg s9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s9]
      have hsC_s10 : sC.getReg s10 = ctrNext := by
        rw [hsC_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb2_s10]
      -- 5. blk_W3 (464..470, 7 steps): store CUR_NODE -> WOTS_PK[cIdx], s7 += 16, s6 += 1, t0 := 20
      have hs7_0_to : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx)).toNat = ADDR_WOTS_PK + 16 * cIdx := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hs7_8_to : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) + 8#64).toNat = ADDR_WOTS_PK + 16 * cIdx + 8 := by
        rw [BitVec.toNat_add, hs7_0_to, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
      have hW3 : Steps verifyImage sC 7 7 (blk_W3.res.toState sC) := by
        refine symRun_sound blk_W3 (codeAt_of_stage hst (off := 60) (len := 7) (by decide)) sC hsC_pc ?_
        simp only [blk_W3.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hsC_gp, hsC_s7, SCRATCH_BASE, BitVec.add_zero, hA0, hA8, accessValid, rangeValid]
        repeat' (apply And.intro)
        all_goals first
          | exact True.intro
          | (rw [hs7_0_to]; simp; omega)
          | (rw [hs7_8_to]; simp; omega)
          | (rw [hC0_to]; simp; omega)
          | (rw [hC8_to]; simp; omega)
          | (intro h; have := congrArg BitVec.toNat h
             simp only [hs7_0_to, hC8_to] at this; omega)
      set b3 := blk_W3.res.toState sC
      have hb3_pc : b3.pc = pcOf 471 := by simp [b3, blk_W3.res, E.eval, pcOf]
      have hb3_gp : b3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_gp]
      have hb3_s0 : b3.getReg s0 = BitVec.ofNat 64 treeIdx := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s0]
      have hb3_s1 : b3.getReg s1 = BitVec.ofNat 64 l.val := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s1]
      have hb3_s2 : b3.getReg s2 = sigBase + BitVec.ofNat 64 (16 * (cIdx + 1)) := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s2]
      have hb3_s3 : b3.getReg s3 = BitVec.ofNat 64 hp := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s3]
      have hb3_s4 : b3.getReg s4 = BitVec.ofNat 64 leafIdx := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s4]
      have hb3_s5 : b3.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s5]
      have hb3_s6 : b3.getReg s6 = BitVec.ofNat 64 (cIdx + 1) := by
        simp only [b3, blk_W3.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsC_s6]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
      have hb3_s7 : b3.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * (cIdx + 1)) := by
        simp only [b3, blk_W3.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsC_s7]
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hb3_s8 : b3.getReg s8 = htHdrBase l treeIdx := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s8]
      have hb3_s9 : b3.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + (cIdx + 1)) := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s9]
      have hb3_s10 : b3.getReg s10 = ctrNext := by simp [b3, blk_W3.res, RegFile.get, E.eval, hsC_s10]
      have hb3_t0 : b3.getReg t0 = 20#64 := by simp [b3, blk_W3.res, RegFile.get, E.eval]
      have hb3_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) →
          wa ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) + 8#64 → b3.getMem wa = sC.getMem wa := by
        intro wa h0 h8
        exact Result.toState_getMem_frame blk_W3.res sC wa (by
          simp only [blk_W3.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl) <;> simp only [Addr.eval, E.eval, hsC_s7, BitVec.add_zero]
          · exact h8
          · exact h0)
      have hb3_mem_pres : ∀ wa : Word,
          (wa.toNat < ADDR_HASH_IN ∨
            (ADDR_CUR_NODE + 16 ≤ wa.toNat ∧
             wa ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) ∧
             wa ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) + 8#64)) →
          b3.getMem wa = s.getMem wa := by
        intro wa h
        have hneC0 : wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE := by
          intro heq; subst heq; rw [hC0_to] at h; omega
        have hneC8 : wa ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by
          intro heq; subst heq; rw [hC8_to] at h; omega
        rcases h with hlt | ⟨hge, h0, h8⟩
        · have hne0 : wa ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) := by
            intro heq; subst heq; rw [hs7_0_to] at hlt; omega
          have hne8 : wa ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) + 8#64 := by
            intro heq; subst heq; rw [hs7_8_to] at hlt; omega
          rw [hb3_fr wa hne0 hne8, hsC_mem wa (Or.inl hlt), hb2_mem, hb1_fr wa hneC0 hneC8]
        · rw [hb3_fr wa h0 h8, hsC_mem wa (Or.inr hge), hb2_mem, hb1_fr wa hneC0 hneC8]
      have hb3_ep : Words16At b3 (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx)) ep := by
        have hne8 : BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) ≠
            BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * cIdx) + 8#64 := by
          intro h; have := congrArg BitVec.toNat h; rw [hs7_0_to, hs7_8_to] at this; omega
        constructor
        · simp only [b3, blk_W3.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hsC_gp, hsC_s7, SCRATCH_BASE, BitVec.add_zero, hA0, if_neg hne8, ite_true]
          exact hsC_cur.1
        · simp only [b3, blk_W3.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
            hsC_gp, hsC_s7, SCRATCH_BASE, BitVec.add_zero, hA8, ite_true]
          exact hsC_cur.2
      have hb3_pks : ∀ k : Fin 20, k.val < cIdx + 1 →
          Words16At b3 (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)) (if k.val == cIdx then ep else acc k) := by
        intro k hk
        by_cases hkc : k.val = cIdx
        · simp only [hkc, beq_self_eq_true, ite_true]; exact hb3_ep
        · have hklt : k.val < cIdx := by omega
          simp only [beq_false_of_ne hkc, Bool.false_eq_true, ite_false]
          have ht0 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val)).toNat = ADDR_WOTS_PK + 16 * k.val := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have ht8 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * k.val) + 8#64).toNat = ADDR_WOTS_PK + 16 * k.val + 8 := by
            rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
          constructor
          · rw [hb3_mem_pres _ (Or.inr ⟨by rw [ht0]; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [ht0, hs7_0_to] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [ht0, hs7_8_to] at this; omega⟩)]
            exact (hacc k hklt).1
          · rw [hb3_mem_pres _ (Or.inr ⟨by rw [ht8]; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [ht8, hs7_0_to] at this; omega,
                by intro h; have := congrArg BitVec.toNat h; rw [ht8, hs7_8_to] at this; omega⟩)]
            exact (hacc k hklt).2
      have hb3_digs : ∀ i : Fin 20, b3.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)) = (wotsDigit dig i).zeroExtend 8 := by
        intro i; have hi20 : i.val < 20 := i.isLt
        have hto : (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val)).toNat = ADDR_WOTS_DIGITS + i.val := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hal_to : (alignToDword (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val))).toNat =
            (ADDR_WOTS_DIGITS + i.val) - (ADDR_WOTS_DIGITS + i.val) % 8 := by
          have := alignToDword_toNat (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + i.val))
          rw [hto] at this; omega
        unfold MachineState.getByte
        rw [hb3_mem_pres _ (Or.inr ⟨by rw [hal_to]; omega,
          by intro h; have := congrArg BitVec.toNat h; rw [hal_to, hs7_0_to] at this; omega,
          by intro h; have := congrArg BitVec.toNat h; rw [hal_to, hs7_8_to] at this; omega⟩)]
        exact hdigs i
      have hb3_lay : BytesAt b3 sigBase (encodeLayerNodes lsig) := by
        intro i hi
        have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt hlt (fun wa _ hltw => hb3_mem_pres wa (Or.inl hltw))]
        exact hlay i hi
      have hb3_in : InputMem b3 msg pk (encodeSig p) :=
        inputMem_of_mem_lt hin (fun wa _ hlt => hb3_mem_pres wa (Or.inl hlt))
      -- 6. insn 471: bltu s6 t0 (back13 471 448)
      have hf_bltu : fetch verifyImage b3 = some (.base (.BLTU s6 t0 (back13 471 448))) :=
        fetch_stage_at hst (off := 67) (by rfl) (decode_bltu s6 t0 (back13 471 448) (by decide)) hb3_pc
      cases rem with
      | zero =>
          have hc19 : cIdx = 19 := by omega
          have hge : BitVec.ult (b3.getReg s6) (b3.getReg t0) = false := by
            rw [hb3_s6, hb3_t0, hc19]; decide
          have st471 : Steps verifyImage b3 1 1 (b3.setPC (pcOf 472)) :=
            (step_bltu_not_taken hf_bltu hge).of_state_eq
              (by rw [hb3_pc, show pcOf 471 + 4#64 = pcOf 472 by decide])
          have h8 : Steps verifyImage sC 8 8 (b3.setPC (pcOf 472)) :=
            Steps.of_eq (Steps.trans hW3 st471) (by omega) (by omega)
          have hsp : (wotsVerifyChains l treeIdx leafIdx dig lsig.wotsSig 0 (cIdx + 1)
              (fun j => if j.val == cIdx then ep else acc j) >>= fun pks =>
                (fun r => (r.1, wotsRemSteps dig 0 (cIdx + 1) + r.2)) <$> cont pks) =
              cont (fun j => if j.val == cIdx then ep else acc j) := by
            simp [wotsVerifyChains, wotsRemSteps]
          refine ((ExecMatches.of_steps (maxCyc := maxRestCyc) (by omega : 8 ≤ fuelC) h8 ?_).of_spec_eq hsp.symm).mono_cycles
            (by simp [wotsRemSteps])
          exact hcont (fun j => if j.val == cIdx then ep else acc j) (b3.setPC (pcOf 472)) (fuelC - 8)
            (by rw [hrem_eq]; simp only [wotsRemSteps] at hfuelC ⊢; omega) rfl
            (by rw [getReg_setPC, hb3_gp]) (by rw [getReg_setPC, hb3_s0]) (by rw [getReg_setPC, hb3_s1])
            (by rw [getReg_setPC, hb3_s2, hc19]) (by rw [getReg_setPC, hb3_s3])
            (by rw [getReg_setPC, hb3_s4]) (by rw [getReg_setPC, hb3_s5])
            (by rw [getReg_setPC, hb3_s8]) (by rw [getReg_setPC, hb3_s10])
            (fun k => by simpa [Words16At] using hb3_pks k (by have := k.isLt; omega))
            (fun i hi => by rw [getByte_setPC]; exact hb3_lay i hi)
            (inputMem_of_mem_lt hb3_in (fun _ _ _ => rfl))
      | succ rem' =>
          have hlt20 : BitVec.ult (b3.getReg s6) (b3.getReg t0) = true := by
            rw [hb3_s6, hb3_t0, BitVec.ult, BitVec.toNat_ofNat, show (20#64 : Word).toNat = 20 by decide,
              Nat.mod_eq_of_lt (by omega)]; simp; omega
          have st471 : Steps verifyImage b3 1 1 (b3.setPC (pcOf 448)) :=
            (step_bltu_taken hf_bltu hlt20).of_state_eq
              (by rw [hb3_pc, show pcOf 471 + signExtend13 (back13 471 448) = pcOf 448 by decide])
          have h8 : Steps verifyImage sC 8 8 (b3.setPC (pcOf 448)) :=
            Steps.of_eq (Steps.trans hW3 st471) (by omega) (by omega)
          refine ExecMatches.of_steps (by omega : 8 ≤ fuelC) h8 ?_
          refine ih (cIdx + 1) (fun j => if j.val == cIdx then ep else acc j) (fuelC - 8) (b3.setPC (pcOf 448))
            (by omega) (by omega) (by omega) rfl
            (by rw [getReg_setPC, hb3_gp]) (by rw [getReg_setPC, hb3_s0])
            (by rw [getReg_setPC, hb3_s1]) (by rw [getReg_setPC, hb3_s2])
            (by rw [getReg_setPC, hb3_s3]) (by rw [getReg_setPC, hb3_s4])
            (by rw [getReg_setPC, hb3_s5]) (by rw [getReg_setPC, hb3_s6])
            (by rw [getReg_setPC, hb3_s7]) (by rw [getReg_setPC, hb3_s8])
            (by rw [getReg_setPC, hb3_s9]) (by rw [getReg_setPC, hb3_s10])
            (fun i => by rw [getByte_setPC]; exact hb3_digs i)
            (fun k hk => by simpa [Words16At] using hb3_pks k hk)
            (fun i hi => by rw [getByte_setPC]; exact hb3_lay i hi)
            (inputMem_of_mem_lt hb3_in (fun _ _ _ => rfl)) ?_
          intro pks sFin fuelFin hfFin hpcF hgpF hs0F hs1F hs2F hs3F hs4F hs5F hs8F hs10F hpksF hlayF hinF
          exact hcont pks sFin fuelFin (by rw [hrem_eq]; omega)
            hpcF hgpF hs0F hs1F hs2F hs3F hs4F hs5F hs8F hs10F hpksF hlayF hinF

/-! ### 3. Single hypertree layer (`exec_htLayer`, `idx 410..501`, `≤ 88,000` cycles) -/

private theorem exec_htLayer {msg : Message} {pk : PublicKey} {p : ParsedSig}
    (pos : BitVec 43) (l : Fin 5) (hp : Nat) (hhp : hp = layerHeight l)
    (msgRoot : Bytes 16) (lsig : LayerSig hp) (sigBase ctrBase : Word)
    (hsig_al : sigBase.toNat % 8 = 0)
    (hsig_rng : sigBase.toNat + layerNodeBytes hp ≤ ADDR_HASH_IN)
    (hctr_rng : ctrBase.toNat + 3 ≤ ADDR_HASH_IN)
    (fuel maxRestCyc : Nat) (s : MachineState)
    (hfuel : 10000 ≤ fuel)
    (hpc : s.pc = pcOf 410)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = BitVec.ofNat 64 (layerPos pos l))
    (hs1 : s.getReg s1 = BitVec.ofNat 64 l.val)
    (hs2 : s.getReg s2 = sigBase)
    (hs5 : s.getReg s5 = ((1#64 : Word) <<< 32))
    (hs10 : s.getReg s10 = ctrBase)
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) msgRoot)
    (hlay : BytesAt s sigBase (encodeLayerNodes lsig))
    (hctr : BytesAt s ctrBase lsig.wotsCtr)
    (hin : InputMem s msg pk (encodeSig p))
    (cont : Bytes 16 → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (nextRoot : Bytes 16) (s' : MachineState) (fuel' : Nat),
      fuel - 10000 ≤ fuel' →
      s'.pc = (if l.val < 4 then pcOf 410 else pcOf IDX_PK) →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s'.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) →
      s'.getReg s1 = BitVec.ofNat 64 (l.val + 1) →
      s'.getReg s2 = sigBase + BitVec.ofNat 64 (layerNodeBytes hp) →
      s'.getReg s5 = ((1#64 : Word) <<< 32) →
      s'.getReg s10 = ctrBase + 3#64 →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) nextRoot →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont nextRoot) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (htLayerVerify l hp (layerTreeIdx pos l) (layerLeafIdx pos l) msgRoot lsig >>= fun (r, c) =>
        match r with
        | none => pure (.failure, c)
        | some nextRoot => (fun x => (x.1, c + x.2)) <$> cont nextRoot)
      (88000 + maxRestCyc) := by
  have hst := codeAt_verify_stageHt
  have hHI : ADDR_HASH_IN = 0x2000 := rfl
  have hHO : ADDR_HASH_OUT = 0x2180 := rfl
  have hCN : ADDR_CUR_NODE = 0x21A0 := rfl
  have hWP : ADDR_WOTS_PK = 0x2280 := rfl
  have hWD : ADDR_WOTS_DIGITS = 0x2400 := rfl
  have hMEM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hOQ : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  have hlp_lt : layerPos pos l < 2 ^ 43 := layerPos_lt pos l
  have htree_lt : layerTreeIdx pos l < 2 ^ 48 := by
    have ht := layerTreeIdx_lt pos l
    have htb : layerTreeBits l ≤ 34 := by fin_cases l <;> decide
    exact Nat.lt_of_lt_of_le ht (Nat.pow_le_pow_right (by omega) (by omega))
  have hleaf_lt : layerLeafIdx pos l < 2 ^ 16 := by
    have hl := layerLeafIdx_lt pos l
    have hhl : layerHeight l ≤ 9 := by fin_cases l <;> decide
    exact Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega))
  have hhp_le9 : hp ≤ 9 := by rw [hhp]; fin_cases l <;> decide
  have hsig_len : layerNodeBytes hp = 320 + 16 * hp := by
    unfold layerNodeBytes WOTS_SIG_BYTES WOTS_ELL; omega
  have hA0 : (0x2000#64 : Word) + 0x1A0#64 = BitVec.ofNat 64 ADDR_CUR_NODE := by decide
  have hA8 : (0x2000#64 : Word) + 0x1A8#64 = BitVec.ofNat 64 ADDR_CUR_NODE + 8#64 := by decide
  -- 1. idx 410..418: dispatch hp = 9 vs 8, split leafIdx & treeIdx -> pcOf 419
  have hstepHp : ∃ (cHp : Nat) (s419 : MachineState), cHp ≤ 6 ∧ Steps verifyImage s cHp cHp s419 ∧
      s419.pc = pcOf 419 ∧
      s419.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      s419.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) ∧
      s419.getReg s1 = BitVec.ofNat 64 l.val ∧
      s419.getReg s2 = sigBase ∧
      s419.getReg s3 = BitVec.ofNat 64 hp ∧
      s419.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) ∧
      s419.getReg s5 = ((1#64 : Word) <<< 32) ∧
      s419.getReg s10 = ctrBase ∧
      (∀ wa, s419.getMem wa = s.getMem wa) := by
    let s411 := (s.setReg t0 3#64).setPC (pcOf 411)
    have hs411_pc : s411.pc = pcOf (IDX_HT + 7) := by dsimp only [s411]; rw [pc_setPC']; decide
    have st410 : Steps verifyImage s 1 1 s411 :=
      (step_addi (fetch_stage_at hst (off := 6) (by rfl) (decode_addi ..) hpc)).of_state_eq
        (by rw [getReg_zero, signExtend12_val (by omega), BitVec.zero_add, hpc]; rfl)
    by_cases hl3 : l.val < 3
    · have hhp9 : hp = 9 := by rw [hhp, layerHeight_lt3 hl3]
      let s412 := s411.setPC (pcOf 412)
      have st411 : Steps verifyImage s411 1 1 s412 :=
        (step_bgeu_not_taken (fetch_stage_at hst (off := 7) (by rfl) (decode_bgeu _ _ _ (by decide)) hs411_pc)
          (by dsimp only [s411]
              rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_eq (by decide),
                hs1, BitVec.ult, BitVec.toNat_ofNat, show (3#64 : Word).toNat = 3 by decide,
                Nat.mod_eq_of_lt (by omega)]; simp [hl3])).of_state_eq
          (by dsimp only [s412]; rw [hs411_pc, show pcOf (IDX_HT + 7) + 4#64 = pcOf 412 by decide])
      have hHp9 : Steps verifyImage s412 4 4 (blk_T_hp9.res.toState s412) :=
        symRun_sound blk_T_hp9 (codeAt_of_stage hst (off := 8) (len := 4) (by decide)) s412 (pc_setPC' _ _)
          (by simp [blk_T_hp9.res, Result.obligs, Oblig.all])
      set b := blk_T_hp9.res.toState s412
      have hs412_r : ∀ r : Reg, r ≠ t0 → s412.getReg r = s.getReg r := fun r hr => by
        simp only [s412, s411, getReg_setPC, getReg_setReg_ne _ _ _ _ hr.symm]
      refine ⟨6, b, by omega, Steps.of_eq (Steps.trans st410 (Steps.trans st411 hHp9)) (by omega) (by omega),
        by simp [b, blk_T_hp9.res, E.eval, pcOf],
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs412_r gp (by decide), hgp],
        ?_,
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs412_r s1 (by decide), hs1],
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs412_r s2 (by decide), hs2],
        by rw [hhp9]; simp [b, blk_T_hp9.res, RegFile.get, E.eval],
        ?_,
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs412_r s5 (by decide), hs5],
        by simp [b, blk_T_hp9.res, RegFile.get, E.eval, hs412_r s10 (by decide), hs10],
        fun _ => by simp only [b, blk_T_hp9.res, Result.toState_getMem, memEval, s412, s411, getMem_setPC, getMem_setReg]⟩
      · simp only [b, blk_T_hp9.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs412_r s0 (by decide), hs0]
        unfold layerTreeIdx; rw [layerHeight_lt3 hl3]
        simpa [BitVec.toNat_ofNat] using ushiftRight_eq_div_pow2 (n := layerPos pos l) (k := 9) (by omega)
      · simp only [b, blk_T_hp9.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs412_r s0 (by decide), hs0]
        unfold layerLeafIdx; rw [layerHeight_lt3 hl3]
        exact and_mask_pow2_eq_mod (n := layerPos pos l) (k := 9)
    · have hhp8 : hp = 8 := by rw [hhp, layerHeight_ge3 hl3]
      let s416 := s411.setPC (pcOf 416)
      have st411 : Steps verifyImage s411 1 1 s416 :=
        (step_bgeu_taken (fetch_stage_at hst (off := 7) (by rfl) (decode_bgeu _ _ _ (by decide)) hs411_pc)
          (by dsimp only [s411]
              rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setPC, getReg_setReg_eq (by decide),
                hs1, BitVec.ult, BitVec.toNat_ofNat, show (3#64 : Word).toNat = 3 by decide,
                Nat.mod_eq_of_lt (by omega)]; simp [hl3])).of_state_eq
          (by dsimp only [s416]; rw [hs411_pc, show pcOf (IDX_HT + 7) + signExtend13 (fwd13 411 416) = pcOf 416 by decide])
      have hHp8 : Steps verifyImage s416 3 3 (blk_T_hp8.res.toState s416) :=
        symRun_sound blk_T_hp8 (codeAt_of_stage hst (off := 12) (len := 3) (by decide)) s416 (pc_setPC' _ _)
          (by simp [blk_T_hp8.res, Result.obligs, Oblig.all])
      set b := blk_T_hp8.res.toState s416
      have hs416_r : ∀ r : Reg, r ≠ t0 → s416.getReg r = s.getReg r := fun r hr => by
        simp only [s416, s411, getReg_setPC, getReg_setReg_ne _ _ _ _ hr.symm]
      refine ⟨5, b, by omega, Steps.of_eq (Steps.trans st410 (Steps.trans st411 hHp8)) (by omega) (by omega),
        by simp [b, blk_T_hp8.res, E.eval, pcOf],
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs416_r gp (by decide), hgp],
        ?_,
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs416_r s1 (by decide), hs1],
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs416_r s2 (by decide), hs2],
        by rw [hhp8]; simp [b, blk_T_hp8.res, RegFile.get, E.eval],
        ?_,
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs416_r s5 (by decide), hs5],
        by simp [b, blk_T_hp8.res, RegFile.get, E.eval, hs416_r s10 (by decide), hs10],
        fun _ => by simp only [b, blk_T_hp8.res, Result.toState_getMem, memEval, s416, s411, getMem_setPC, getMem_setReg]⟩
      · simp only [b, blk_T_hp8.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs416_r s0 (by decide), hs0]
        unfold layerTreeIdx; rw [layerHeight_ge3 hl3]
        simpa [BitVec.toNat_ofNat] using ushiftRight_eq_div_pow2 (n := layerPos pos l) (k := 8) (by omega)
      · simp only [b, blk_T_hp8.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs416_r s0 (by decide), hs0]
        unfold layerLeafIdx; rw [layerHeight_ge3 hl3]
        exact and_mask_pow2_eq_mod (n := layerPos pos l) (k := 8)
  obtain ⟨cHp, s419, hcHp, hHp, hs419_pc, hs419_gp, hs419_s0, hs419_s1, hs419_s2, hs419_s3,
    hs419_s4, hs419_s5, hs419_s10, hs419_mem⟩ := hstepHp
  -- 2. blk_T1 (419..424, 6 steps) + procZeroWords(8) (42 steps)
  have hT1 : Steps verifyImage s419 6 6 (blk_T1.res.toState s419) :=
    symRun_sound blk_T1 (codeAt_of_stage hst (off := 15) (len := 6) (by decide)) s419 hs419_pc
      (by simp [blk_T1.res, Result.obligs, Oblig.all])
  set b1 := blk_T1.res.toState s419
  have hb1_pc : b1.pc = pcOf OFF_ZERO_WORDS := by simp [b1, blk_T1.res, E.eval, pcOf, OFF_ZERO_WORDS]
  have hb1_gp : b1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_gp]
  have hb1_s0 : b1.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s0]
  have hb1_s1 : b1.getReg s1 = BitVec.ofNat 64 l.val := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s1]
  have hb1_s2 : b1.getReg s2 = sigBase := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s2]
  have hb1_s3 : b1.getReg s3 = BitVec.ofNat 64 hp := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s3]
  have hb1_s4 : b1.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s4]
  have hb1_s5 : b1.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s5]
  have hb1_s8 : b1.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by
    simp only [b1, blk_T1.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hs419_s0, hs419_s1, htHdrBase]
    rfl
  have hb1_s10 : b1.getReg s10 = ctrBase := by simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_s10]
  have hb1_a0 : b1.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN := by
    simp [b1, blk_T1.res, RegFile.get, E.eval, hs419_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb1_a1 : b1.getReg a1 = 8#64 := by simp [b1, blk_T1.res, RegFile.get, E.eval]
  have hb1_ra : b1.getReg ra = pcOf 425 := by simp [b1, blk_T1.res, RegFile.get, E.eval, pcOf]
  have hb1_mem : ∀ wa, b1.getMem wa = s.getMem wa := fun wa => by
    simp only [b1, blk_T1.res, Result.toState_getMem, memEval, hs419_mem]
  obtain ⟨z1, hz1, hz1_pc, hz1_reg, hz1_zero, hz1_fr⟩ :=
    procZeroWords_spec codeAt_verify_zeroWords 8 b1 hb1_pc hb1_a1
      (by rw [hb1_a0]; decide) (by rw [hb1_a0]; decide) (by rw [hb1_ra]; decide)
  have hz1_pc' : z1.pc = pcOf 425 := by rw [hz1_pc, hb1_ra]
  have hz1_gp : z1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hz1_reg gp (by decide) (by decide), hb1_gp]
  have hz1_s0 : z1.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hz1_reg s0 (by decide) (by decide), hb1_s0]
  have hz1_s1 : z1.getReg s1 = BitVec.ofNat 64 l.val := by rw [hz1_reg s1 (by decide) (by decide), hb1_s1]
  have hz1_s2 : z1.getReg s2 = sigBase := by rw [hz1_reg s2 (by decide) (by decide), hb1_s2]
  have hz1_s3 : z1.getReg s3 = BitVec.ofNat 64 hp := by rw [hz1_reg s3 (by decide) (by decide), hb1_s3]
  have hz1_s4 : z1.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by rw [hz1_reg s4 (by decide) (by decide), hb1_s4]
  have hz1_s5 : z1.getReg s5 = ((1#64 : Word) <<< 32) := by rw [hz1_reg s5 (by decide) (by decide), hb1_s5]
  have hz1_s8 : z1.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by rw [hz1_reg s8 (by decide) (by decide), hb1_s8]
  have hz1_s10 : z1.getReg s10 = ctrBase := by rw [hz1_reg s10 (by decide) (by decide), hb1_s10]
  have hz1_mem_out : ∀ wa : Word, (wa.toNat < ADDR_HASH_IN ∨ ADDR_HASH_IN + 64 ≤ wa.toNat) → z1.getMem wa = s.getMem wa := by
    intro wa hout; rw [hz1_fr wa (by rw [hb1_a0]; simpa [ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN] using hout), hb1_mem]
  -- 3. blk_T2 (425..435, 11 steps) + procMemcpyBytes(3) (23 steps) + insn 436 (1 step)
  have hT2 : Steps verifyImage z1 11 11 (blk_T2.res.toState z1) := by
    refine symRun_sound blk_T2 (codeAt_of_stage hst (off := 21) (len := 11) (by decide)) z1 hz1_pc' ?_
    simp only [blk_T2.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hz1_gp, SCRATCH_BASE]
    repeat' (apply And.intro)
    all_goals first | exact True.intro | decide
  set b2 := blk_T2.res.toState z1
  have hb2_pc : b2.pc = pcOf OFF_MEMCPY_BYTES := by simp [b2, blk_T2.res, E.eval, pcOf, OFF_MEMCPY_BYTES]
  have hb2_gp : b2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_gp]
  have hb2_s0 : b2.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s0]
  have hb2_s1 : b2.getReg s1 = BitVec.ofNat 64 l.val := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s1]
  have hb2_s2 : b2.getReg s2 = sigBase := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s2]
  have hb2_s3 : b2.getReg s3 = BitVec.ofNat 64 hp := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s3]
  have hb2_s4 : b2.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s4]
  have hb2_s5 : b2.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s5]
  have hb2_s8 : b2.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s8]
  have hb2_s10 : b2.getReg s10 = ctrBase := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s10]
  have hb2_a0 : b2.getReg a0 = BitVec.ofNat 64 ADDR_HASH_IN + 32#64 := by
    simp [b2, blk_T2.res, RegFile.get, E.eval, BinOp.eval, hz1_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
  have hb2_a1 : b2.getReg a1 = ctrBase := by simp [b2, blk_T2.res, RegFile.get, E.eval, hz1_s10]
  have hb2_a2 : b2.getReg a2 = 3#64 := by simp [b2, blk_T2.res, RegFile.get, E.eval]
  have hb2_ra : b2.getReg ra = pcOf 436 := by simp [b2, blk_T2.res, RegFile.get, E.eval, pcOf]
  have hb2_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 ADDR_HASH_IN →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 16) →
      wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 24) → b2.getMem wa = z1.getMem wa := by
    intro wa h0 h8 h16 h24
    exact Result.toState_getMem_frame blk_T2.res z1 wa (by
      simp only [blk_T2.res, List.mem_cons, List.not_mem_nil, or_false]
      rintro q (rfl | rfl | rfl | rfl) <;> simp only [Addr.eval, E.eval, hz1_gp, SCRATCH_BASE]
      · exact h24
      · exact h16
      · exact h8
      · exact h0)
  have hb2_w0 : b2.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_DIGESTC (layerByte l) (addr48 (layerTreeIdx pos l)) := by
    simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      hz1_gp, hz1_s8, SCRATCH_BASE, ADDR_HASH_IN, OFF_HASH_IN]
    simpa [TAG_DIGESTC] using htHdrBase_or_tag TAG_DIGESTC l htree_lt
  have hb2_w1 : b2.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 (layerLeafIdx pos l)) 0#16 0#16 0#16 := by
    simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
      hz1_gp, hz1_s4, SCRATCH_BASE, ADDR_HASH_IN, OFF_HASH_IN]
    exact addrHdrW1_leafOnly hleaf_lt
  have hb2_msg : Words16At b2 (BitVec.ofNat 64 (ADDR_HASH_IN + 16)) msgRoot := by
    have hz_c0 : z1.getMem (BitVec.ofNat 64 ADDR_CUR_NODE) = msgRoot.extractLsb' 0 64 := by
      rw [hz1_mem_out _ (Or.inr (by decide))]; exact hcur.1
    have hz_c8 : z1.getMem (BitVec.ofNat 64 ADDR_CUR_NODE + 8#64) = msgRoot.extractLsb' 64 64 := by
      rw [hz1_mem_out _ (Or.inr (by decide))]; exact hcur.2
    constructor
    · simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        hz1_gp, SCRATCH_BASE, ADDR_HASH_IN, OFF_HASH_IN]
      simpa [ADDR_CUR_NODE, SCRATCH_BASE, OFF_CUR_NODE] using hz_c0
    · simp only [b2, blk_T2.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
        hz1_gp, SCRATCH_BASE, ADDR_HASH_IN, OFF_HASH_IN]
      simpa [ADDR_CUR_NODE, SCRATCH_BASE, OFF_CUR_NODE] using hz_c8
  obtain ⟨m1, hm1, hm1_pc, hm1_reg, hm1_cp, hm1_fr⟩ :=
    procMemcpyBytes_spec codeAt_verify_memcpyBytes 3 b2 hb2_pc hb2_a2
      (by rw [hb2_a0]; decide) (by rw [hb2_a1]; omega)
      (Or.inr (by rw [hb2_a0, hb2_a1, show (BitVec.ofNat 64 ADDR_HASH_IN + 32#64).toNat = ADDR_HASH_IN + 32 by decide]; omega))
      (by rw [hb2_ra]; decide)
  have hm1_pc' : m1.pc = pcOf 436 := by rw [hm1_pc, hb2_ra]
  have hm1_gp : m1.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hm1_reg gp (by decide) (by decide) (by decide) (by decide), hb2_gp]
  have hm1_s0 : m1.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by rw [hm1_reg s0 (by decide) (by decide) (by decide) (by decide), hb2_s0]
  have hm1_s1 : m1.getReg s1 = BitVec.ofNat 64 l.val := by rw [hm1_reg s1 (by decide) (by decide) (by decide) (by decide), hb2_s1]
  have hm1_s2 : m1.getReg s2 = sigBase := by rw [hm1_reg s2 (by decide) (by decide) (by decide) (by decide), hb2_s2]
  have hm1_s3 : m1.getReg s3 = BitVec.ofNat 64 hp := by rw [hm1_reg s3 (by decide) (by decide) (by decide) (by decide), hb2_s3]
  have hm1_s4 : m1.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by rw [hm1_reg s4 (by decide) (by decide) (by decide) (by decide), hb2_s4]
  have hm1_s5 : m1.getReg s5 = ((1#64 : Word) <<< 32) := by rw [hm1_reg s5 (by decide) (by decide) (by decide) (by decide), hb2_s5]
  have hm1_s8 : m1.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by rw [hm1_reg s8 (by decide) (by decide) (by decide) (by decide), hb2_s8]
  have hm1_s10 : m1.getReg s10 = ctrBase := by rw [hm1_reg s10 (by decide) (by decide) (by decide) (by decide), hb2_s10]
  -- insn 436: addi s10 s10 3
  let s437 := (m1.setReg s10 (ctrBase + 3#64)).setPC (pcOf 437)
  have st436 : Steps verifyImage m1 1 1 s437 :=
    (step_addi (fetch_stage_at hst (off := 32) (by rfl) (decode_addi ..) hm1_pc')).of_state_eq
      (by simp only [s437, hm1_s10, show signExtend12 3#12 = 3#64 by decide, hm1_pc']; rw [show pcOf 436 + 4#64 = pcOf 437 by decide])
  have hpre_dc : Steps verifyImage s (cHp + 6 + 42 + 11 + 23 + 1) (cHp + 6 + 42 + 11 + 23 + 1) s437 :=
    Steps.of_eq (Steps.trans hHp (Steps.trans hT1 (Steps.trans hz1 (Steps.trans hT2 (Steps.trans hm1 st436))))) (by omega) (by omega)
  have hm1_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → m1.getMem wa = s.getMem wa := by
    intro wa hwa hlt
    have hlt_b : ∀ k < 8, m1.getByte (wa + BitVec.ofNat 64 k) = b2.getByte (wa + BitVec.ofNat 64 k) := by
      intro k hk
      have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact hm1_fr _ (Or.inl (by rw [hb2_a0, hto, show (BitVec.ofNat 64 ADDR_HASH_IN + 32#64).toNat = ADDR_HASH_IN + 32 by decide]; omega))
    have hne : ∀ c : Nat, ADDR_HASH_IN ≤ c → c < 2 ^ 64 → wa ≠ BitVec.ofNat 64 c := by
      intro c hc1 hc2 heq; subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2] at hlt; omega
    rw [getMem_eq_of_getByte_eq hwa (by omega) hlt_b,
        hb2_fr wa (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)),
        hz1_mem_out wa (Or.inl hlt)]
  have hm1_mem_hi : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN + 32 → m1.getMem wa = b2.getMem wa := by
    intro wa hwa hlt
    apply getMem_eq_of_getByte_eq hwa (by omega)
    intro k hk
    have hto : (wa + BitVec.ofNat 64 k).toNat = wa.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact hm1_fr _ (Or.inl (by rw [hb2_a0, hto, show (BitVec.ofNat 64 ADDR_HASH_IN + 32#64).toNat = ADDR_HASH_IN + 32 by decide]; omega))
  -- 4. hashScratch (437..441, qDigestC, 1 block)
  have hs437_gp : s437.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
    dsimp only [s437]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hm1_gp]
  have hcodeDC : CodeAt verifyImage (pcOf 437) (hashScratch 0#12 64#12 0x180#12) := by
    have h := codeAt_of_stage hst (off := 33) (len := 5) (by decide)
    simpa [IDX_HT, stageHt, hashScratch] using h
  have hqDC : hashInput (((((s437.setReg a0 (s437.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
      (s437.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 437 + 16#64)) =
      qDigestC (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) msgRoot lsig.wotsCtr := by
    have hm_eq : ∀ wa, (((((s437.setReg a0 (s437.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
        (s437.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 437 + 16#64)).getMem wa = m1.getMem wa := fun _ => by
      simp only [s437, getMem_setPC, getMem_setReg]
    have hb_eq : ∀ a, (((((s437.setReg a0 (s437.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
        (s437.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 437 + 16#64)).getByte a = m1.getByte a := fun _ => by
      simp only [s437, getByte_setPC, getByte_setReg]
    refine hashInput_qDigestC
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs437_gp]; decide)
      (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
            getReg_setReg_eq (by decide)]; decide)
      (by rw [hm_eq, hm1_mem_hi _ (by decide) (by decide), hb2_w0])
      (by rw [hm_eq, hm1_mem_hi _ (by decide) (by decide), hb2_w1])
      ⟨by rw [hm_eq, hm1_mem_hi _ (by decide) (by decide), hb2_msg.1],
       by rw [hm_eq, hm1_mem_hi _ (by decide) (by decide), hb2_msg.2]⟩
      (fun i hi => by
        rw [hb_eq]
        have hcp := hm1_cp i hi; rw [hb2_a0, hb2_a1] at hcp; rw [hcp]
        have hlt : (ctrBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt (s1 := b2) (s2 := s) hlt (fun wa _ hltw => by
          have hne : ∀ c : Nat, ADDR_HASH_IN ≤ c → c < 2 ^ 64 → wa ≠ BitVec.ofNat 64 c := by
            intro c hc1 hc2 heq; subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2] at hltw; omega
          rw [hb2_fr wa (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)) (hne _ (by omega) (by omega)),
              hz1_mem_out wa (Or.inl hltw)])]
        exact hctr i hi)
      (fun i hi35 hi64 => by
        rw [hb_eq]
        have hto : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i).toNat = ADDR_HASH_IN + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hm1_fr _ (Or.inr (by rw [hb2_a0, hto, show (BitVec.ofNat 64 ADDR_HASH_IN + 32#64).toNat = ADDR_HASH_IN + 32 by decide]; omega))]
        have hj : i / 8 < 8 := by omega
        have hw := hz1_zero (i / 8) hj; rw [hb1_a0] at hw
        have hal : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))).toNat % 8 = 0 := by
          rw [BitVec.toNat_add, show (BitVec.ofNat 64 ADDR_HASH_IN).toNat = 0x2000 by decide,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (i / 8) < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 0x2000 + 8 * (i / 8) < 2 ^ 64)]; omega
        have hsplit : BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 i =
            (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))) + BitVec.ofNat 64 (i % 8) := by
          rw [add_word_const]; exact congrArg (BitVec.ofNat 64 ADDR_HASH_IN + ·) (congrArg (BitVec.ofNat 64) (by omega))
        rw [hsplit]; unfold MachineState.getByte
        obtain ⟨ha1, ha2⟩ := aligned_add _ (BitVec.ofNat 64 (i % 8)) hal
        rw [ha1, ha2, byteOffset_eq, alignToDword_of_lt8_ht (Nat.mod_lt i (by omega)), BitVec.add_zero]
        have hto_w : (BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8))).toNat = ADDR_HASH_IN + 8 * (i / 8) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hne_w : ∀ c : Nat, c < ADDR_HASH_IN + 32 → BitVec.ofNat 64 ADDR_HASH_IN + BitVec.ofNat 64 (8 * (i / 8)) ≠ BitVec.ofNat 64 c := by
          intro c hc heq; have := congrArg BitVec.toNat heq; rw [hto_w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [hb2_fr _ (hne_w _ (by omega)) (hne_w _ (by omega)) (hne_w _ (by omega)) (hne_w _ (by omega)), hw]
        simp [extractByte])
  have hspec_ht :
      (htLayerVerify l hp (layerTreeIdx pos l) (layerLeafIdx pos l) msgRoot lsig >>= fun (r, c) =>
        match r with
        | none => pure (.failure, c)
        | some nextRoot => (fun x => (x.1, c + x.2)) <$> cont nextRoot) =
      ((HashSpec.query (qDigestC (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) msgRoot lsig.wotsCtr) :
          OracleComp HashSpec (BitVec 256)) >>= fun dig =>
        (fun x => (x.1, (qDigestC (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) msgRoot lsig.wotsCtr).blocks + x.2)) <$>
          (if !wotsDigestGood dig then pure (.failure, 0)
           else do
             let pks ← wotsVerifyChains l (layerTreeIdx pos l) (layerLeafIdx pos l) dig lsig.wotsSig 20 0 (fun _ => 0#128)
             (fun x => (x.1, wotsRemSteps dig 20 0 + x.2)) <$>
               ((HashSpec.query (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks) :
                   OracleComp HashSpec (BitVec 256)) >>= fun pkHash =>
                 (fun x => (x.1, (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks).blocks + x.2)) <$>
                   (xmssClimb l (layerTreeIdx pos l) hp (layerLeafIdx pos l) (trunc128 pkHash) lsig.xmssAuth >>= fun nextRoot =>
                     (fun x => (x.1, hp + x.2)) <$> cont nextRoot)))) := by
    unfold htLayerVerify wotsVerify hashDigestC hashWotsPk
    simp only [bind_assoc]
    refine bind_congr fun dig => ?_
    cases hgood : wotsDigestGood dig with
    | false => simp [blocks_qDigestC]
    | true =>
        have hw20 := wotsRemSteps_20 dig hgood
        have hwvc : WOTS_VERIFY_COMPRESSIONS = 1 + WOTS_VERIFY_CHAIN_STEPS + 6 := rfl
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, WOTS_ELL, bind_assoc, pure_bind,
          map_bind, Functor.map_map, blocks_qDigestC, blocks_qWotsPk, hw20, hwvc]
        refine bind_congr fun pks => bind_congr fun pkHash => bind_congr fun nextRoot => ?_
        exact congrArg (· <$> cont nextRoot) (funext fun x => Prod.ext rfl (by omega))
  refine (ExecMatches.of_steps (by omega : cHp + 6 + 42 + 11 + 23 + 1 ≤ fuel) hpre_dc
    (maxCyc := 87911 + maxRestCyc) ?_).mono_cycles (by omega)
  refine ((ExecMatches.of_hashScratch (maxCyc := 87777 + maxRestCyc) (by omega)
    hcodeDC (pc_setPC' _ _) (by rw [hs437_gp]; decide) (by decide)
    (by rw [hs437_gp]; decide) (by rw [hs437_gp]; decide) (by rw [hs437_gp]; decide) hqDC ?_).of_spec_eq
    hspec_ht.symm).mono_cycles (by rw [blocks_qDigestC, hOQ]; omega)
  intro dig
  set sPreDC := ((((s437.setReg a0 (s437.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 64#12)).setReg a2
    (s437.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 437 + 16#64)
  set sDC := writeHash sPreDC dig
  have hsDC_pc : sDC.pc = pcOf 442 := by simp [sDC, sPreDC, pc_writeHash, pcOf]
  have hsDC_a2 : sPreDC.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
    simp only [sPreDC, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hs437_gp]; decide
  have hsDC_reg : ∀ r : Reg, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ s10 → sDC.getReg r = m1.getReg r := by
    intro r ha0 ha1 ha2 ht0 hs10'
    simp only [sDC, sPreDC, getReg_writeHash, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ ht0.symm, getReg_setReg_ne _ _ _ _ ha2.symm,
      getReg_setReg_ne _ _ _ _ ha1.symm, getReg_setReg_ne _ _ _ _ ha0.symm]
    simp only [s437, getReg_setPC, getReg_setReg_ne _ _ _ _ hs10'.symm]
  have hsDC_s10 : sDC.getReg s10 = ctrBase + 3#64 := by
    simp only [sDC, sPreDC, getReg_writeHash, getReg_setPC]
    rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
      getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide)]
    dsimp only [s437]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  have hsDC_dig : Words32At sDC (BitVec.ofNat 64 ADDR_HASH_OUT) dig := by
    have hw := words32At_of_writeHash sPreDC dig (by rw [hsDC_a2]; decide)
    rw [hsDC_a2] at hw; exact hw
  have hsDC_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → sDC.getMem wa = s.getMem wa := by
    intro wa hwa hlt
    rw [show sDC.getMem wa = sPreDC.getMem wa from getMem_writeHash_hashOut_frame hsDC_a2 (Or.inl (by omega))]
    simp only [sPreDC, s437, getMem_setPC, getMem_setReg]
    exact hm1_mem_lt wa hwa hlt
  -- 5. insn 442: callBack 442 OFF_DIGEST_UNPACK + procWotsDigestUnpack 670
  let sCall := (sDC.setReg ra (pcOf 443)).setPC (pcOf OFF_DIGEST_UNPACK)
  have st442 : Steps verifyImage sDC 1 1 sCall :=
    (step_jal (fetch_stage_at hst (off := 38) (by rfl) (decode_jal _ _ (by decide)) hsDC_pc)).of_state_eq
      (by simp only [sCall, hsDC_pc, show pcOf 442 + 4#64 = pcOf 443 by decide,
            show pcOf 442 + signExtend21 (back21 442 OFF_DIGEST_UNPACK) = pcOf OFF_DIGEST_UNPACK by decide])
  obtain ⟨kU, sU, hkU, hsU, hsU_pc, hsU_a0, hsU_reg, hsU_digs, hsU_mem⟩ :=
    procWotsDigestUnpack_spec codeAt_verify_digestUnpack sCall dig (pc_setPC' _ _)
      (by dsimp only [sCall]
          rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide),
            hsDC_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hm1_gp])
      ⟨by simp only [sCall, getMem_setPC, getMem_setReg]; exact hsDC_dig.1,
       by simp only [sCall, getMem_setPC, getMem_setReg]; exact hsDC_dig.2.1,
       by simp only [sCall, getMem_setPC, getMem_setReg]; exact hsDC_dig.2.2.1,
       by simp only [sCall, getMem_setPC, getMem_setReg]; exact hsDC_dig.2.2.2⟩
      (by have hpc443 : (pcOf 443).toNat % 2 = 0 := by decide
          dsimp only [sCall]; rw [getReg_setPC, getReg_setReg_eq (by decide)]; exact hpc443)
  have hsU_pc' : sU.pc = pcOf 443 := by rw [hsU_pc]; dsimp only [sCall]; rw [getReg_setPC, getReg_setReg_eq (by decide)]
  have hf_bneU : fetch verifyImage sU = some (.base (.BNE a0 zero 8#13)) :=
    fetch_stage_at hst (off := 39) (by rfl) (decode_bne a0 zero 8#13 (by decide)) hsU_pc'
  cases hgood : wotsDigestGood dig with
  | false =>
      simp only [Bool.not_false, ite_true]
      have ha0_0 : sU.getReg a0 = sU.getReg zero := by rw [hsU_a0, hgood, getReg_zero]; rfl
      have st443 : Steps verifyImage sU 1 1 (sU.setPC (pcOf 444)) :=
        (step_bne_not_taken hf_bneU ha0_0).of_state_eq (by rw [hsU_pc', show pcOf 443 + 4#64 = pcOf 444 by decide])
      have st444 : Steps verifyImage (sU.setPC (pcOf 444)) 1 1 (sU.setPC (pcOf OFF_HALT_FAIL)) :=
        (step_jal (fetch_stage_at hst (off := 40) (by rfl) (decode_jal _ _ (by decide)) (pc_setPC' _ _))).of_state_eq
          (by rw [setReg_zero, pc_setPC', setPC_setPC,
                show pcOf (IDX_HT + 40) + signExtend21 (back21 444 OFF_HALT_FAIL) = pcOf OFF_HALT_FAIL by decide])
      have hfail : Steps verifyImage sDC (1 + kU + 2) (1 + kU + 2) (sU.setPC (pcOf OFF_HALT_FAIL)) :=
        Steps.of_eq (Steps.trans st442 (Steps.trans hsU (Steps.trans st443 st444))) (by omega) (by omega)
      exact (ExecMatches.of_steps (by omega) hfail
        (ExecMatches.of_haltFail (by omega) codeAt_verify_haltFail rfl)).mono_cycles (by omega)
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have ha0_1 : sU.getReg a0 ≠ sU.getReg zero := by rw [hsU_a0, hgood, getReg_zero]; decide
      have st443 : Steps verifyImage sU 1 1 (sU.setPC (pcOf 445)) :=
        (step_bne_taken hf_bneU ha0_1).of_state_eq (by rw [hsU_pc', show pcOf 443 + signExtend13 8#13 = pcOf 445 by decide])
      set s445 := sU.setPC (pcOf 445)
      -- 6. blk_T3 (445..447, 3 steps) + exec_wotsChains_loop (20 chains)
      have hT3 : Steps verifyImage s445 3 3 (blk_T3.res.toState s445) :=
        symRun_sound blk_T3 (codeAt_of_stage hst (off := 41) (len := 3) (by decide)) s445 (pc_setPC' _ _)
          (by simp [blk_T3.res, Result.obligs, Oblig.all])
      set b3 := blk_T3.res.toState s445
      have hsU_keep : ∀ r : Reg, r ≠ a0 → r ≠ t0 → r ≠ t1 → r ≠ t2 → r ≠ t3 → r ≠ t4 → r ≠ t5 →
          r ≠ a1 → r ≠ a2 → r ≠ ra → r ≠ s10 → sU.getReg r = m1.getReg r := by
        intro r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
        rw [hsU_reg r h1 h2 h3 h4 h5 h6 h7]
        simp only [sCall, getReg_setPC, getReg_setReg_ne _ _ _ _ h10.symm]
        exact hsDC_reg r h1 h8 h9 h2 h11
      have hb3_pc : b3.pc = pcOf 448 := by simp [b3, blk_T3.res, E.eval, pcOf]
      have hb3_gp : b3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_gp]
      have hb3_s0 : b3.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s0]
      have hb3_s1 : b3.getReg s1 = BitVec.ofNat 64 l.val := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s1]
      have hb3_s2 : b3.getReg s2 = sigBase + BitVec.ofNat 64 (16 * 0) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s2]
      have hb3_s3 : b3.getReg s3 = BitVec.ofNat 64 hp := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s3]
      have hb3_s4 : b3.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s4]
      have hb3_s5 : b3.getReg s5 = ((1#64 : Word) <<< 32) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s5]
      have hb3_s6 : b3.getReg s6 = 0#64 := by simp [b3, blk_T3.res, RegFile.get, E.eval]
      have hb3_s7 : b3.getReg s7 = BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * 0) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, BinOp.eval, s445,
          hsU_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hm1_gp, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]
      have hb3_s8 : b3.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445,
          hsU_keep s8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hm1_s8]
      have hb3_s9 : b3.getReg s9 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + 0) := by
        simp [b3, blk_T3.res, RegFile.get, E.eval, BinOp.eval, s445,
          hsU_keep gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hm1_gp, ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS]
      have hb3_s10 : b3.getReg s10 = ctrBase + 3#64 := by
        have hsU_s10 : sU.getReg s10 = ctrBase + 3#64 := by
          rw [hsU_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
          dsimp only [sCall]; rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), hsDC_s10]
        simp [b3, blk_T3.res, RegFile.get, E.eval, s445, hsU_s10]
      have hb3_mem : ∀ wa, b3.getMem wa = sU.getMem wa := fun _ => by
        simp only [b3, blk_T3.res, Result.toState_getMem, memEval, s445, getMem_setPC]
      have hb3_mem_lt : ∀ wa : Word, wa.toNat % 8 = 0 → wa.toNat < ADDR_HASH_IN → b3.getMem wa = s.getMem wa := by
        intro wa hwa hlt
        rw [hb3_mem, hsU_mem wa hwa (Or.inl (by omega))]
        simp only [sCall, getMem_setPC, getMem_setReg]
        exact hsDC_mem_lt wa hwa hlt
      have hb3_lay : BytesAt b3 sigBase (encodeLayerNodes lsig) := by
        intro i hi
        have hlt : (sigBase + BitVec.ofNat 64 i).toNat < ADDR_HASH_IN := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [getByte_eq_of_getMem_lt hlt hb3_mem_lt]; exact hlay i hi
      have hb3_in : InputMem b3 msg pk (encodeSig p) := inputMem_of_mem_lt hin hb3_mem_lt
      have hstepU : Steps verifyImage sDC (1 + kU + 1 + 3) (1 + kU + 1 + 3) b3 :=
        Steps.of_eq (Steps.trans st442 (Steps.trans hsU (Steps.trans st443 hT3))) (by omega) (by omega)
      have hrem20 : wotsRemSteps dig 20 0 = WOTS_VERIFY_CHAIN_STEPS := wotsRemSteps_20 dig hgood
      have hWVC : WOTS_VERIFY_CHAIN_STEPS = 590 := rfl
      refine (ExecMatches.of_steps (by omega : 1 + kU + 1 + 3 ≤ fuel - (cHp + 6 + 42 + 11 + 23 + 1) - 5) hstepU
        (maxCyc := 42 * 20 + 142 * wotsRemSteps dig 20 0 + (2600 + maxRestCyc)) ?_).mono_cycles
        (by rw [hrem20, hWVC]; omega)
      refine exec_wotsChains_loop l hp (layerTreeIdx pos l) (layerLeafIdx pos l) dig lsig sigBase (ctrBase + 3#64)
        htree_lt hleaf_lt hsig_al hsig_rng _ (2600 + maxRestCyc) 20 0 (fun _ => 0#128) _ b3
        (by omega) (by omega) (by rw [hrem20, hWVC]; omega)
        hb3_pc hb3_gp hb3_s0 hb3_s1 hb3_s2 hb3_s3 hb3_s4 hb3_s5 hb3_s6 hb3_s7 hb3_s8 hb3_s9 hb3_s10
        (fun i => by unfold MachineState.getByte; rw [hb3_mem]; exact hsU_digs hgood i)
        (fun k hk => by omega) hb3_lay hb3_in ?_
      intro pks sW fuelW hfuelW hsW_pc hsW_gp hsW_s0 hsW_s1 hsW_s2 hsW_s3 hsW_s4 hsW_s5 hsW_s8 hsW_s10
        hsW_pks hsW_lay hsW_in
      -- 7. blk_T4 (472..478, 7 steps) + procMemcpyWords(40) (282) + blk_T5 (479..481, 3) + procZeroWords(6) (32)
      have hT4 : Steps verifyImage sW 7 7 (blk_T4.res.toState sW) := by
        refine symRun_sound blk_T4 (codeAt_of_stage hst (off := 68) (len := 7) (by decide)) sW hsW_pc ?_
        simp only [blk_T4.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsW_gp, SCRATCH_BASE]
        repeat' (apply And.intro)
        all_goals first | exact True.intro | decide
      set b4 := blk_T4.res.toState sW
      have hb4_pc : b4.pc = pcOf OFF_MEMCPY_WORDS := by simp [b4, blk_T4.res, E.eval, pcOf, OFF_MEMCPY_WORDS]
      have hb4_gp : b4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_gp]
      have hb4_s0 : b4.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s0]
      have hb4_s1 : b4.getReg s1 = BitVec.ofNat 64 l.val := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s1]
      have hb4_s2 : b4.getReg s2 = sigBase + 320#64 := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s2]
      have hb4_s3 : b4.getReg s3 = BitVec.ofNat 64 hp := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s3]
      have hb4_s4 : b4.getReg s4 = BitVec.ofNat 64 (layerLeafIdx pos l) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s4]
      have hb4_s5 : b4.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s5]
      have hb4_s8 : b4.getReg s8 = htHdrBase l (layerTreeIdx pos l) := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s8]
      have hb4_s10 : b4.getReg s10 = ctrBase + 3#64 := by simp [b4, blk_T4.res, RegFile.get, E.eval, hsW_s10]
      have hb4_a0 : b4.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 16) := by
        simp [b4, blk_T4.res, RegFile.get, E.eval, BinOp.eval, hsW_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
      have hb4_a1 : b4.getReg a1 = BitVec.ofNat 64 ADDR_WOTS_PK := by
        simp [b4, blk_T4.res, RegFile.get, E.eval, BinOp.eval, hsW_gp, ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]
      have hb4_a2 : b4.getReg a2 = 40#64 := by simp [b4, blk_T4.res, RegFile.get, E.eval]
      have hb4_ra : b4.getReg ra = pcOf 479 := by simp [b4, blk_T4.res, RegFile.get, E.eval, pcOf]
      have hb4_fr : ∀ wa : Word, wa ≠ BitVec.ofNat 64 ADDR_HASH_IN →
          wa ≠ BitVec.ofNat 64 (ADDR_HASH_IN + 8) → b4.getMem wa = sW.getMem wa := by
        intro wa h0 h8
        exact Result.toState_getMem_frame blk_T4.res sW wa (by
          simp only [blk_T4.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl) <;> simp only [Addr.eval, E.eval, hsW_gp, SCRATCH_BASE]
          · exact h8
          · exact h0)
      have hb4_w0 : b4.getMem (BitVec.ofNat 64 ADDR_HASH_IN) = addrHdrW0 TAG_WOTSPK (layerByte l) (addr48 (layerTreeIdx pos l)) := by
        simp only [b4, blk_T4.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hsW_gp, hsW_s8, SCRATCH_BASE, ADDR_HASH_IN, OFF_HASH_IN]
        simpa [TAG_WOTSPK] using htHdrBase_or_tag TAG_WOTSPK l htree_lt
      have hb4_w1 : b4.getMem (BitVec.ofNat 64 (ADDR_HASH_IN + 8)) = addrHdrW1 (addr16 (layerLeafIdx pos l)) 0#16 0#16 0#16 := by
        simp only [b4, blk_T4.res, Result.toState_getMem, memEval, Addr.eval, E.eval, BinOp.eval,
          hsW_gp, hsW_s4, SCRATCH_BASE, ADDR_HASH_IN, OFF_HASH_IN]
        exact addrHdrW1_leafOnly hleaf_lt
      obtain ⟨m2, hm2, hm2_pc, hm2_reg, hm2_cp, hm2_fr⟩ :=
        procMemcpyWords_spec codeAt_verify_memcpyWords 40 b4 hb4_pc hb4_a2
          (by rw [hb4_a0]; decide) (by rw [hb4_a1]; decide)
          (by rw [hb4_a0]; decide) (by rw [hb4_a1]; decide)
          (Or.inl (by rw [hb4_a0, hb4_a1]; decide)) (by rw [hb4_ra]; decide)
      have hm2_pc' : m2.pc = pcOf 479 := by rw [hm2_pc, hb4_ra]
      have hm2_gp : m2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hm2_reg gp (by decide) (by decide) (by decide) (by decide), hb4_gp]
      have hT5 : Steps verifyImage m2 3 3 (blk_T5.res.toState m2) :=
        symRun_sound blk_T5 (codeAt_of_stage hst (off := 75) (len := 3) (by decide)) m2 hm2_pc'
          (by simp [blk_T5.res, Result.obligs, Oblig.all])
      set b5 := blk_T5.res.toState m2
      have hb5_pc : b5.pc = pcOf OFF_ZERO_WORDS := by simp [b5, blk_T5.res, E.eval, pcOf, OFF_ZERO_WORDS]
      have hb5_gp : b5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b5, blk_T5.res, RegFile.get, E.eval, hm2_gp]
      have hb5_a0 : b5.getReg a0 = BitVec.ofNat 64 (ADDR_HASH_IN + 336) := by
        simp [b5, blk_T5.res, RegFile.get, E.eval, BinOp.eval, hm2_gp, ADDR_HASH_IN, SCRATCH_BASE, OFF_HASH_IN]
      have hb5_a1 : b5.getReg a1 = 6#64 := by simp [b5, blk_T5.res, RegFile.get, E.eval]
      have hb5_ra : b5.getReg ra = pcOf 482 := by simp [b5, blk_T5.res, RegFile.get, E.eval, pcOf]
      have hb5_mem : ∀ wa, b5.getMem wa = m2.getMem wa := fun _ => rfl
      obtain ⟨z2, hz2, hz2_pc, hz2_reg, hz2_zero, hz2_fr⟩ :=
        procZeroWords_spec codeAt_verify_zeroWords 6 b5 hb5_pc hb5_a1
          (by rw [hb5_a0]; decide) (by rw [hb5_a0]; decide) (by rw [hb5_ra]; decide)
      have hz2_pc' : z2.pc = pcOf 482 := by rw [hz2_pc, hb5_ra]
      have hz2_gp : z2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by rw [hz2_reg gp (by decide) (by decide), hb5_gp]
      have hz2_keep : ∀ r : Reg, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ ra → z2.getReg r = b4.getReg r := by
        intro r h1 h2 h3 h4 h5
        rw [hz2_reg r h1 h2]
        have : b5.getReg r = m2.getReg r := by
          cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h5 | rfl
        rw [this, hm2_reg r h1 h2 h3 h4]
      have hz2_mem_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → z2.getMem wa = sW.getMem wa := by
        intro wa hlt
        have ha5 : (BitVec.ofNat 64 (ADDR_HASH_IN + 336)).toNat = ADDR_HASH_IN + 336 := by decide
        have ha4 : (BitVec.ofNat 64 (ADDR_HASH_IN + 16)).toNat = ADDR_HASH_IN + 16 := by decide
        have h0 : (BitVec.ofNat 64 ADDR_HASH_IN).toNat = ADDR_HASH_IN := by decide
        have h8 : (BitVec.ofNat 64 (ADDR_HASH_IN + 8)).toNat = ADDR_HASH_IN + 8 := by decide
        rw [hz2_fr wa (Or.inl (by rw [hb5_a0, ha5]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))),
            hb5_mem, hm2_fr wa (Or.inl (by rw [hb4_a0, ha4]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))),
            hb4_fr wa (by intro h; subst h; rw [h0] at hlt; exact Nat.lt_irrefl _ hlt)
                      (by intro h; subst h; rw [h8] at hlt; exact Nat.not_lt_of_ge (Nat.le_add_right _ _) hlt)]
      have hpre_pk : Steps verifyImage sW (7 + 282 + 3 + 32) (7 + 282 + 3 + 32) z2 :=
        Steps.of_eq (Steps.trans hT4 (Steps.trans hm2 (Steps.trans hT5 hz2))) (by omega) (by omega)
      -- 8. hashScratch (482..486, qWotsPk, 6 blocks = 784 cycles)
      have hcodePK : CodeAt verifyImage (pcOf 482) (hashScratch 0#12 384#12 0x180#12) := by
        have h := codeAt_of_stage hst (off := 78) (len := 5) (by decide)
        simpa [IDX_HT, stageHt, hashScratch] using h
      have hqPK : hashInput (((((z2.setReg a0 (z2.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 384#12)).setReg a2
          (z2.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 482 + 16#64)) =
          qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks := by
        have hm_eq : ∀ wa, (((((z2.setReg a0 (z2.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 384#12)).setReg a2
            (z2.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 482 + 16#64)).getMem wa = z2.getMem wa := fun _ => by
          simp only [getMem_setPC, getMem_setReg]
        refine hashInput_qWotsPk
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hz2_gp]; decide)
          (by rw [getReg_setPC, getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_ne _ _ _ _ (by decide),
                getReg_setReg_eq (by decide)]; decide)
          (by rw [hm_eq, hz2_fr _ (Or.inl (by rw [hb5_a0]; decide)), hb5_mem,
                hm2_fr _ (Or.inl (by rw [hb4_a0]; decide)), hb4_w0])
          (by rw [hm_eq, hz2_fr _ (Or.inl (by rw [hb5_a0]; decide)), hb5_mem,
                hm2_fr _ (Or.inl (by rw [hb4_a0]; decide)), hb4_w1])
          (fun c => by
            have hc20 : c.val < 20 := c.isLt
            have ht0 : (BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val)).toNat = ADDR_HASH_IN + 16 + 16 * c.val := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have ht8 : (BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) + 8#64).toNat = ADDR_HASH_IN + 16 + 16 * c.val + 8 := by
              rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
            constructor
            · rw [hm_eq, hz2_fr _ (Or.inl (by rw [hb5_a0, ht0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb5_mem]
              have hcp := hm2_cp (2 * c.val) (by omega); rw [hb4_a0, hb4_a1] at hcp
              have haL : BitVec.ofNat 64 (ADDR_HASH_IN + 16) + BitVec.ofNat 64 (8 * (2 * c.val)) =
                  BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) := by
                rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
              have haR : BitVec.ofNat 64 ADDR_WOTS_PK + BitVec.ofNat 64 (8 * (2 * c.val)) =
                  BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * c.val) := by
                rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
              rw [haL, haR] at hcp; rw [hcp]
              rw [hb4_fr _ (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)
                (by intro h; have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega)]
              exact (hsW_pks c).1
            · rw [hm_eq, hz2_fr _ (Or.inl (by rw [hb5_a0, ht8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)), hb5_mem]
              have hcp := hm2_cp (2 * c.val + 1) (by omega); rw [hb4_a0, hb4_a1] at hcp
              have haL : BitVec.ofNat 64 (ADDR_HASH_IN + 16) + BitVec.ofNat 64 (8 * (2 * c.val + 1)) =
                  BitVec.ofNat 64 (ADDR_HASH_IN + 16 + 16 * c.val) + 8#64 := by
                rw [← BitVec.ofNat_add, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
                exact congrArg (BitVec.ofNat 64) (by omega)
              have haR : BitVec.ofNat 64 ADDR_WOTS_PK + BitVec.ofNat 64 (8 * (2 * c.val + 1)) =
                  BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * c.val) + 8#64 := by
                rw [← BitVec.ofNat_add, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, ← BitVec.ofNat_add]
                exact congrArg (BitVec.ofNat 64) (by omega)
              rw [haL, haR] at hcp; rw [hcp]
              have htW8 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * c.val) + 8#64).toNat = ADDR_WOTS_PK + 16 * c.val + 8 := by
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (8#64 : Word).toNat = 8 by decide,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              rw [hb4_fr _ (by intro h; have := congrArg BitVec.toNat h; rw [htW8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega)
                (by intro h; have := congrArg BitVec.toNat h; rw [htW8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega)]
              exact (hsW_pks c).2)
          (fun k hk => by
            rw [hm_eq]; have hz := hz2_zero k hk; rw [hb5_a0] at hz
            have ha : BitVec.ofNat 64 (ADDR_HASH_IN + 336) + BitVec.ofNat 64 (8 * k) =
                BitVec.ofNat 64 (ADDR_HASH_IN + 336 + 8 * k) := by
              rw [← BitVec.ofNat_add]
            rw [← ha]; exact hz)
      refine (ExecMatches.of_steps (by rw [hrem20, hWVC] at hfuelW; omega : 7 + 282 + 3 + 32 ≤ fuelW) hpre_pk
        (maxCyc := 4 + ORACLE_QUERY_RISCV_CYCLES * (qWotsPk (layerByte l) (addr48 (layerTreeIdx pos l)) (addr16 (layerLeafIdx pos l)) pks).blocks +
          (10 + (9 + 157 * hp + (5 + maxRestCyc)))) ?_).mono_cycles (by rw [blocks_qWotsPk, hOQ]; omega)
      refine ExecMatches.of_hashScratch (by rw [hrem20, hWVC] at hfuelW; omega)
        hcodePK hz2_pc' (by rw [hz2_gp]; decide) (by decide)
        (by rw [hz2_gp]; decide) (by rw [hz2_gp]; decide) (by rw [hz2_gp]; decide) hqPK ?_
      intro pkHash
      set sPrePK := ((((z2.setReg a0 (z2.getReg gp + signExtend12 0#12)).setReg a1 (signExtend12 384#12)).setReg a2
        (z2.getReg gp + signExtend12 0x180#12)).setReg t0 0#64).setPC (pcOf 482 + 16#64)
      set sPK := writeHash sPrePK pkHash
      have hsPK_pc : sPK.pc = pcOf 487 := by simp [sPK, sPrePK, pc_writeHash, pcOf]
      have hsPK_a2 : sPrePK.getReg a2 = BitVec.ofNat 64 ADDR_HASH_OUT := by
        simp only [sPrePK, getReg_setPC]; rw [getReg_setReg_ne _ _ _ _ (by decide), getReg_setReg_eq (by decide), hz2_gp]; decide
      have hsPK_reg : ∀ r : Reg, r ≠ a0 → r ≠ a1 → r ≠ a2 → r ≠ t0 → r ≠ ra → sPK.getReg r = b4.getReg r := by
        intro r h1 h2 h3 h4 h5
        simp only [sPK, sPrePK, getReg_writeHash, getReg_setPC]
        rw [getReg_setReg_ne _ _ _ _ h4.symm, getReg_setReg_ne _ _ _ _ h3.symm,
          getReg_setReg_ne _ _ _ _ h2.symm, getReg_setReg_ne _ _ _ _ h1.symm]
        exact hz2_keep r h1 h2 h3 h4 h5
      have hsPK_out : Words16At sPK (BitVec.ofNat 64 ADDR_HASH_OUT) (trunc128 pkHash) := by
        have h := words16At_of_writeHash sPrePK pkHash (by rw [hsPK_a2]; decide)
        rwa [hsPK_a2] at h
      have hsPK_mem_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → sPK.getMem wa = sW.getMem wa := by
        intro wa hlt
        rw [show sPK.getMem wa = sPrePK.getMem wa from getMem_writeHash_hashOut_frame hsPK_a2 (Or.inl (by omega))]
        simp only [sPrePK, getMem_setPC, getMem_setReg]; exact hz2_mem_lt wa hlt
      -- 9. blk_T6 (487..496, 10 steps) + exec_procMerkleClimb
      have hT6 : Steps verifyImage sPK 10 10 (blk_T6.res.toState sPK) := by
        refine symRun_sound blk_T6 (codeAt_of_stage hst (off := 83) (len := 10) (by decide)) sPK hsPK_pc ?_
        simp only [blk_T6.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hsPK_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hb4_gp, SCRATCH_BASE]
        repeat' (apply And.intro)
        all_goals first | exact True.intro | decide
      set b6 := blk_T6.res.toState sPK
      have hb6_pc : b6.pc = pcOf OFF_MERKLE_CLIMB := by simp [b6, blk_T6.res, E.eval, pcOf, OFF_MERKLE_CLIMB]
      have hb6_gp : b6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hb4_gp]
      have hb6_s0 : b6.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s0]
      have hb6_s1 : b6.getReg s1 = BitVec.ofNat 64 l.val := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s1]
      have hb6_s2 : b6.getReg s2 = sigBase + 320#64 := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s2]
      have hb6_s3 : b6.getReg s3 = BitVec.ofNat 64 hp := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s3]
      have hb6_s5 : b6.getReg s5 = ((1#64 : Word) <<< 32) := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s5 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s5]
      have hb6_s10 : b6.getReg s10 = ctrBase + 3#64 := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s10]
      have hb6_a0 : b6.getReg a0 = BitVec.ofNat 64 hp := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s3]
      have hb6_a1 : b6.getReg a1 = addrHdrW0 TAG_XMSS_NODE (layerByte l) (addr48 (layerTreeIdx pos l)) := by
        simp only [b6, blk_T6.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval,
          hsPK_reg s8 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s8]
        simpa [TAG_XMSS_NODE] using htHdrBase_or_tag TAG_XMSS_NODE l htree_lt
      have hb6_a2 : b6.getReg a2 = BitVec.ofNat 64 (layerLeafIdx pos l) := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s4 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s4]
      have hb6_a3 : b6.getReg a3 = sigBase + 320#64 := by
        simp [b6, blk_T6.res, RegFile.get, E.eval, hsPK_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide), hb4_s2]
      have hb6_a4 : b6.getReg a4 = 1#64 := by simp [b6, blk_T6.res, RegFile.get, E.eval]
      have hb6_ra : b6.getReg ra = pcOf 497 := by simp [b6, blk_T6.res, RegFile.get, E.eval, pcOf]
      have hb6_cur : Words16At b6 (BitVec.ofNat 64 ADDR_CUR_NODE) (trunc128 pkHash) := by
        constructor
        · simp only [b6, blk_T6.res, Result.toState_getMem, memEval, Addr.eval, E.eval,
            hsPK_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hb4_gp, SCRATCH_BASE,
            hA0, hA8, if_neg (by decide : BitVec.ofNat 64 ADDR_CUR_NODE ≠ BitVec.ofNat 64 ADDR_CUR_NODE + 8#64), ite_true]
          exact hsPK_out.1
        · simp only [b6, blk_T6.res, Result.toState_getMem, memEval, Addr.eval, E.eval,
            hsPK_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hb4_gp, SCRATCH_BASE,
            hA8, ite_true]
          exact hsPK_out.2
      have hb6_mem_lt : ∀ wa : Word, wa.toNat < ADDR_HASH_IN → b6.getMem wa = sW.getMem wa := by
        intro wa hlt
        rw [Result.toState_getMem_frame blk_T6.res sPK wa (by
          simp only [blk_T6.res, List.mem_cons, List.not_mem_nil, or_false]
          rintro q (rfl | rfl) <;>
            simp only [Addr.eval, E.eval, hsPK_reg gp (by decide) (by decide) (by decide) (by decide) (by decide), hb4_gp, SCRATCH_BASE] <;>
            (intro heq; subst heq; revert hlt; decide))]
        exact hsPK_mem_lt wa hlt
      have hs320_to : (sigBase + 320#64).toNat = sigBase.toNat + 320 := by
        rw [BitVec.toNat_add, show (320#64 : Word).toNat = 320 by decide, Nat.mod_eq_of_lt (by omega)]
      have hb6_auth : ∀ j : Fin hp, Words16At b6 ((sigBase + 320#64) + BitVec.ofNat 64 (16 * j.val)) (lsig.xmssAuth j) := by
        intro j
        have hA := words16At_layerNodes_xmssAuth hsig_al (by omega) hsW_lay j
        have hj : j.val < hp := j.isLt
        have ht0 : ((sigBase + 320#64) + BitVec.ofNat 64 (16 * j.val)).toNat = sigBase.toNat + 320 + 16 * j.val := by
          rw [BitVec.toNat_add, hs320_to, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
        have ht8 : ((sigBase + 320#64) + BitVec.ofNat 64 (16 * j.val) + 8#64).toNat = sigBase.toNat + 320 + 16 * j.val + 8 := by
          rw [BitVec.toNat_add, ht0, show (8#64 : Word).toNat = 8 by decide, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by rw [hb6_mem_lt _ (by rw [ht0]; omega)]; exact hA.1,
               by rw [hb6_mem_lt _ (by rw [ht8]; omega)]; exact hA.2⟩
      refine ExecMatches.of_steps (by rw [hrem20, hWVC] at hfuelW; omega : 10 ≤ fuelW - (7 + 282 + 3 + 32) - 5) hT6 ?_
      refine exec_procMerkleClimb codeAt_verify_merkleClimb l (layerTreeIdx pos l) hp (layerLeafIdx pos l)
        (trunc128 pkHash) lsig.xmssAuth (sigBase + 320#64) (by omega) hleaf_lt
        (by rw [hs320_to]; omega) (by rw [hs320_to]; omega) _ (5 + maxRestCyc) b6
        (by rw [hrem20, hWVC] at hfuelW; omega) hb6_pc hb6_gp hb6_a0 hb6_a1 hb6_a2 hb6_a3 hb6_a4
        hb6_cur hb6_auth (by rw [hb6_ra]; decide) _ ?_
      intro sX nextRoot fuelX hfuelX ⟨hsX_pc, hsX_reg, hsX_cur, hsX_mem⟩
      rw [hb6_ra] at hsX_pc
      have hsX_gp : sX.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [hsX_reg gp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_gp]
      have hsX_s0 : sX.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by
        rw [hsX_reg s0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s0]
      have hsX_s1 : sX.getReg s1 = BitVec.ofNat 64 l.val := by
        rw [hsX_reg s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s1]
      have hsX_s2 : sX.getReg s2 = sigBase + 320#64 := by
        rw [hsX_reg s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s2]
      have hsX_s3 : sX.getReg s3 = BitVec.ofNat 64 hp := by
        rw [hsX_reg s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s3]
      have hsX_s5 : sX.getReg s5 = ((1#64 : Word) <<< 32) := by
        rw [hsX_reg s5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s5]
      have hsX_s10 : sX.getReg s10 = ctrBase + 3#64 := by
        rw [hsX_reg s10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hb6_s10]
      -- 10. blk_T7 (497..500, 4 steps) + insn 501: bltu s1 t0 (back13 501 410)
      have hT7 : Steps verifyImage sX 4 4 (blk_T7.res.toState sX) :=
        symRun_sound blk_T7 (codeAt_of_stage hst (off := 93) (len := 4) (by decide)) sX hsX_pc
          (by simp [blk_T7.res, Result.obligs, Oblig.all])
      set b7 := blk_T7.res.toState sX
      have hb7_pc : b7.pc = pcOf 501 := by simp [b7, blk_T7.res, E.eval, pcOf]
      have hb7_gp : b7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b7, blk_T7.res, RegFile.get, E.eval, hsX_gp]
      have hb7_s0 : b7.getReg s0 = BitVec.ofNat 64 (layerTreeIdx pos l) := by simp [b7, blk_T7.res, RegFile.get, E.eval, hsX_s0]
      have hb7_s1 : b7.getReg s1 = BitVec.ofNat 64 (l.val + 1) := by
        simp only [b7, blk_T7.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsX_s1]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
      have hb7_s2 : b7.getReg s2 = sigBase + BitVec.ofNat 64 (layerNodeBytes hp) := by
        simp only [b7, blk_T7.res, Result.toState_getReg, RegFile.get, E.eval, BinOp.eval, hsX_s2, hsX_s3]
        exact add_320_shl4_eq_layerNodeBytes sigBase hp hhp_le9
      have hb7_s5 : b7.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b7, blk_T7.res, RegFile.get, E.eval, hsX_s5]
      have hb7_s10 : b7.getReg s10 = ctrBase + 3#64 := by simp [b7, blk_T7.res, RegFile.get, E.eval, hsX_s10]
      have hb7_t0 : b7.getReg t0 = 5#64 := by simp [b7, blk_T7.res, RegFile.get, E.eval]
      have hb7_mem : ∀ wa, b7.getMem wa = sX.getMem wa := fun _ => rfl
      have st501 : Steps verifyImage b7 1 1 (b7.setPC (if l.val < 4 then pcOf 410 else pcOf IDX_PK)) := by
        by_cases hl4 : l.val < 4
        · simp only [hl4, ite_true]
          exact (step_bltu_taken (fetch_stage_at hst (off := 97) (by rfl) (decode_bltu _ _ _ (by decide)) hb7_pc)
            (by rw [hb7_s1, hb7_t0, BitVec.ult, BitVec.toNat_ofNat, show (5#64 : Word).toNat = 5 by decide,
                  Nat.mod_eq_of_lt (by omega)]; simp; omega)).of_state_eq
            (by rw [hb7_pc, show pcOf 501 + signExtend13 (back13 501 410) = pcOf 410 by decide])
        · simp only [hl4, ite_false]
          have hl4' : l.val = 4 := by have := l.isLt; omega
          exact (step_bltu_not_taken (fetch_stage_at hst (off := 97) (by rfl) (decode_bltu _ _ _ (by decide)) hb7_pc)
            (by rw [hb7_s1, hb7_t0, hl4']; decide)).of_state_eq
            (by rw [hb7_pc, show pcOf 501 + 4#64 = pcOf IDX_PK by decide])
      have htail5 : Steps verifyImage sX 5 5 (b7.setPC (if l.val < 4 then pcOf 410 else pcOf IDX_PK)) :=
        Steps.of_eq (Steps.trans hT7 st501) (by omega) (by omega)
      have hfuelX_tail : 5 ≤ fuelX ∧ fuel - 10000 ≤ fuelX - 5 := by
        rw [hrem20, hWVC] at hfuelW
        simp only [Nat.sub_sub] at hfuelW hfuelX
        have hb1 : cHp + 6 + 42 + 11 + 23 + 1 + 5 + (1 + kU + 1 + 3) + (42 * 20 + 13 * 590) ≤ 9300 := by
          clear hfuelW hfuelX; omega
        have h1 : fuel - 9300 ≤ fuelW := Nat.le_trans (Nat.sub_le_sub_left hb1 fuel) hfuelW
        have hb2 : 7 + 282 + 3 + 32 + 5 + 10 + (9 + 28 * hp) ≤ 695 := by
          clear hfuelW hfuelX h1; omega
        have h3 : fuelW - 695 ≤ fuelX := Nat.le_trans (Nat.sub_le_sub_left hb2 fuelW) hfuelX
        exact fuel_tail_from_sub hfuel (sub_step h1 h3)
      refine ExecMatches.of_steps hfuelX_tail.1 htail5
        (hcont nextRoot _ (fuelX - 5) hfuelX_tail.2 rfl
          (by rw [getReg_setPC, hb7_gp]) (by rw [getReg_setPC, hb7_s0])
          (by rw [getReg_setPC, hb7_s1]) (by rw [getReg_setPC, hb7_s2])
          (by rw [getReg_setPC, hb7_s5]) (by rw [getReg_setPC, hb7_s10])
          ⟨by rw [getMem_setPC, hb7_mem]; exact hsX_cur.1,
           by rw [getMem_setPC, hb7_mem]; exact hsX_cur.2⟩
          (inputMem_of_mem_lt hsW_in (fun wa _ hlt => by
            rw [getMem_setPC, hb7_mem, hsX_mem wa (Or.inl hlt), hb6_mem_lt wa hlt])))

/-! ### 4. Full 5-layer Stage 3 (`exec_stageHt`, `idx 404..501`, `≤ 440,006` cycles) -/

theorem exec_stageHt {fuel maxRestCyc : Nat} {s : MachineState}
    {msg : Message} {pk : PublicKey} {p : ParsedSig} {pos : BitVec 43} {cpRoot : Bytes 16}
    (hfuel : 50010 ≤ fuel)
    (hpc : s.pc = pcOf IDX_HT)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs0 : s.getReg s0 = pos.zeroExtend 64)
    (hcur : Words16At s (BitVec.ofNat 64 ADDR_CUR_NODE) cpRoot)
    (hin : InputMem s msg pk (encodeSig p))
    (cont : PublicKey → OracleComp HashSpec (Exit × Nat))
    (hcont : ∀ (candPk : PublicKey) (s' : MachineState) (fuel' : Nat),
      fuel - 50010 ≤ fuel' →
      s'.pc = pcOf IDX_PK →
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      Words16At s' (BitVec.ofNat 64 ADDR_CUR_NODE) candPk →
      InputMem s' msg pk (encodeSig p) →
      ExecMatches verifyImage fuel' s' (cont candPk) maxRestCyc) :
    ExecMatches verifyImage fuel s
      (htVerify pos cpRoot p.ht >>= fun (r, c) =>
        match r with
        | none => pure (.failure, c)
        | some candPk => (fun x => (x.1, c + x.2)) <$> cont candPk)
      (440006 + maxRestCyc) := by
  have hst := codeAt_verify_stageHt
  have hT0 : Steps verifyImage s 6 6 (blk_T0.res.toState s) :=
    symRun_sound blk_T0 (codeAt_of_stage hst (off := 0) (len := 6) (by decide)) s hpc
      (by simp [blk_T0.res, Result.obligs, Oblig.all])
  set b0 := blk_T0.res.toState s
  have hb0_pc : b0.pc = pcOf 410 := by simp [b0, blk_T0.res, E.eval, pcOf]
  have hb0_gp : b0.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by simp [b0, blk_T0.res, RegFile.get, E.eval, hgp]
  have hb0_s0 : b0.getReg s0 = BitVec.ofNat 64 (layerPos pos (0 : Fin 5)) := by
    simp only [b0, blk_T0.res, Result.toState_getReg, RegFile.get, E.eval, hs0]; exact layerPos_zero pos
  have hb0_s1 : b0.getReg s1 = 0#64 := by simp [b0, blk_T0.res, RegFile.get, E.eval]
  have hb0_s2 : b0.getReg s2 = BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0) := by
    simp [b0, blk_T0.res, RegFile.get, E.eval, ADDR_SIGNATURE, OFF_HT_L0]
  have hb0_s5 : b0.getReg s5 = ((1#64 : Word) <<< 32) := by simp [b0, blk_T0.res, RegFile.get, E.eval]
  have hb0_s10 : b0.getReg s10 = BitVec.ofNat 64 0x0FD4 := by simp [b0, blk_T0.res, RegFile.get, E.eval]
  have hb0_mem : ∀ wa, b0.getMem wa = s.getMem wa := fun _ => rfl
  have hb0_in : InputMem b0 msg pk (encodeSig p) := inputMem_of_mem_lt hin (fun _ _ _ => rfl)
  have hht_eq :
      (htVerify pos cpRoot p.ht >>= fun (r, c) =>
        match r with
        | none => pure (.failure, c)
        | some candPk => (fun x => (x.1, c + x.2)) <$> cont candPk) =
      (htLayerVerify 0 9 (layerTreeIdx pos 0) (layerLeafIdx pos 0) cpRoot p.ht.l0 >>= fun (r0, c0) =>
        match r0 with
        | none => pure (.failure, c0)
        | some root0 => (fun x => (x.1, c0 + x.2)) <$>
          (htLayerVerify 1 9 (layerTreeIdx pos 1) (layerLeafIdx pos 1) root0 p.ht.l1 >>= fun (r1, c1) =>
            match r1 with
            | none => pure (.failure, c1)
            | some root1 => (fun x => (x.1, c1 + x.2)) <$>
              (htLayerVerify 2 9 (layerTreeIdx pos 2) (layerLeafIdx pos 2) root1 p.ht.l2 >>= fun (r2, c2) =>
                match r2 with
                | none => pure (.failure, c2)
                | some root2 => (fun x => (x.1, c2 + x.2)) <$>
                  (htLayerVerify 3 8 (layerTreeIdx pos 3) (layerLeafIdx pos 3) root2 p.ht.l3 >>= fun (r3, c3) =>
                    match r3 with
                    | none => pure (.failure, c3)
                    | some root3 => (fun x => (x.1, c3 + x.2)) <$>
                      (htLayerVerify 4 8 (layerTreeIdx pos 4) (layerLeafIdx pos 4) root3 p.ht.l4 >>= fun (r4, c4) =>
                        match r4 with
                        | none => pure (.failure, c4)
                        | some candPk => (fun x => (x.1, c4 + x.2)) <$> cont candPk))))) := by
    unfold htVerify
    simp only [bind_assoc]
    refine bind_congr fun ⟨r0, c0⟩ => ?_
    cases r0 with
    | none => simp
    | some root0 =>
        simp only [bind_assoc, map_bind]
        refine bind_congr fun ⟨r1, c1⟩ => ?_
        cases r1 with
        | none => simp
        | some root1 =>
            simp only [bind_assoc, map_bind, Functor.map_map]
            refine bind_congr fun ⟨r2, c2⟩ => ?_
            cases r2 with
            | none => simp [Nat.add_assoc]
            | some root2 =>
                simp only [bind_assoc, map_bind, Functor.map_map]
                refine bind_congr fun ⟨r3, c3⟩ => ?_
                cases r3 with
                | none => simp [Nat.add_assoc]
                | some root3 =>
                    simp only [bind_assoc, map_bind, Functor.map_map]
                    refine bind_congr fun ⟨r4, c4⟩ => ?_
                    cases r4 with
                    | none => simp [Nat.add_assoc]
                    | some candPk =>
                        simp only [pure_bind, Functor.map_map]
                        exact congrArg (· <$> cont candPk) (funext fun x => Prod.ext rfl (by omega))
  refine ((ExecMatches.of_steps (by omega : 6 ≤ fuel) hT0
    (maxCyc := 88000 + (88000 + (88000 + (88000 + (88000 + maxRestCyc))))) ?_).of_spec_eq hht_eq.symm).mono_cycles (by omega)
  -- Layer 0 (hp = 9)
  refine exec_htLayer pos (0 : Fin 5) 9 rfl cpRoot p.ht.l0
    (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L0)) (BitVec.ofNat 64 0x0FD4)
    (by decide) (by decide) (by decide) (fuel - 6)
    (88000 + (88000 + (88000 + (88000 + maxRestCyc)))) b0 (by omega)
    hb0_pc hb0_gp hb0_s0 hb0_s1 hb0_s2 hb0_s5 hb0_s10
    ⟨by rw [hb0_mem]; exact hcur.1, by rw [hb0_mem]; exact hcur.2⟩
    (bytesAt_sig_htLayers hb0_in.2.2).1 (bytesAt_sig_htCtrs hb0_in.2.2).1 hb0_in _ ?_
  intro r0 s1 f1 hf1 hpc1 hgp1 hs0_1 hs1_1 hs2_1 hs5_1 hs10_1 hcur1 hin1
  -- Layer 1 (hp = 9)
  refine exec_htLayer pos (1 : Fin 5) 9 rfl r0 p.ht.l1
    (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L1)) (BitVec.ofNat 64 0x0FD7)
    (by decide) (by decide) (by decide) f1
    (88000 + (88000 + (88000 + maxRestCyc))) s1 (by omega)
    (by simpa using hpc1) hgp1 (by rw [hs0_1, layerTreeIdx_0]) hs1_1
    (by rw [hs2_1]; decide) hs5_1 (by rw [hs10_1]; decide) hcur1
    (bytesAt_sig_htLayers hin1.2.2).2.1 (bytesAt_sig_htCtrs hin1.2.2).2.1 hin1 _ ?_
  intro r1 s2 f2 hf2 hpc2 hgp2 hs0_2 hs1_2 hs2_2 hs5_2 hs10_2 hcur2 hin2
  -- Layer 2 (hp = 9)
  refine exec_htLayer pos (2 : Fin 5) 9 rfl r1 p.ht.l2
    (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L2)) (BitVec.ofNat 64 0x0FDA)
    (by decide) (by decide) (by decide) f2
    (88000 + (88000 + maxRestCyc)) s2 (by omega)
    (by simpa using hpc2) hgp2 (by rw [hs0_2, layerTreeIdx_1]) hs1_2
    (by rw [hs2_2]; decide) hs5_2 (by rw [hs10_2]; decide) hcur2
    (bytesAt_sig_htLayers hin2.2.2).2.2.1 (bytesAt_sig_htCtrs hin2.2.2).2.2.1 hin2 _ ?_
  intro r2 s3 f3 hf3 hpc3 hgp3 hs0_3 hs1_3 hs2_3 hs5_3 hs10_3 hcur3 hin3
  -- Layer 3 (hp = 8)
  refine exec_htLayer pos (3 : Fin 5) 8 rfl r2 p.ht.l3
    (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L3)) (BitVec.ofNat 64 0x0FDD)
    (by decide) (by decide) (by decide) f3
    (88000 + maxRestCyc) s3 (by omega)
    (by simpa using hpc3) hgp3 (by rw [hs0_3, layerTreeIdx_2]) hs1_3
    (by rw [hs2_3]; decide) hs5_3 (by rw [hs10_3]; decide) hcur3
    (bytesAt_sig_htLayers hin3.2.2).2.2.2.1 (bytesAt_sig_htCtrs hin3.2.2).2.2.2.1 hin3 _ ?_
  intro r3 s4 f4 hf4 hpc4 hgp4 hs0_4 hs1_4 hs2_4 hs5_4 hs10_4 hcur4 hin4
  -- Layer 4 (hp = 8)
  refine exec_htLayer pos (4 : Fin 5) 8 rfl r3 p.ht.l4
    (BitVec.ofNat 64 (ADDR_SIGNATURE + OFF_HT_L4)) (BitVec.ofNat 64 0x0FE0)
    (by decide) (by decide) (by decide) f4
    maxRestCyc s4 (by omega)
    (by simpa using hpc4) hgp4 (by rw [hs0_4, layerTreeIdx_3]) hs1_4
    (by rw [hs2_4]; decide) hs5_4 (by rw [hs10_4]; decide) hcur4
    (bytesAt_sig_htLayers hin4.2.2).2.2.2.2 (bytesAt_sig_htCtrs hin4.2.2).2.2.2.2 hin4 _ ?_
  intro candPk s5 f5 hf5 hpc5 hgp5 _ _ _ _ _ hcur5 hin5
  exact hcont candPk s5 f5 (ht_fuel_5 hf1 hf2 hf3 hf4 hf5) (by simpa using hpc5) hgp5 hcur5 hin5

end ShrincsGolfCandidate.W3.Ref
