import ShrincsGolfCandidate.Bgs4.Machine.WidthSignTrial
import ShrincsGolfCandidate.Bgs4.Machine.SignProof

/-! The upper-layer digest search charges flag serialization once, on the first
accepted word. Rejected retries execute only the decoder and width test. -/
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignWots
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem SignProof
open WidthRoute (SignFlags)
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
private theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → Word}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) : mkQuery b hb w₁ = mkQuery b hb w₂ := by
  unfold mkQuery packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem packHWotsBase_eq_or (layer leaf : Nat) (curRoot : Node)
    (hl : layer < 4) (hlf : leaf < 1024) :
    (((4#64 ||| (BitVec.ofNat 64 layer <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
      (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) = packHWotsBase layer leaf curRoot := by
  have hnc : nodeHiBit curRoot < 2 := by unfold nodeHiBit; split <;> decide
  have h1 : (4#64 : Word) ||| (BitVec.ofNat 64 layer <<< 8) = BitVec.ofNat 64 (4 + layer * 2 ^ 8) := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
    exact bv_or_shift_eq_add (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (4 + layer * 2 ^ 8) ||| (BitVec.ofNat 64 leaf <<< 12) =
      BitVec.ofNat 64 ((4 + layer * 2 ^ 8) + leaf * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3 : BitVec.ofNat 64 ((4 + layer * 2 ^ 8) + leaf * 2 ^ 12) |||
        (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48) =
      BitVec.ofNat 64 (((4 + layer * 2 ^ 8) + leaf * 2 ^ 12) + nodeHiBit curRoot * 2 ^ 48) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  rw [h1, h2, h3, packHWotsBase, TAG_H_WOTS]

private theorem pack_wireHWots_w0 (layer leaf ctr : Nat) (curRoot : Node)
    (hl : layer < 4) (hlf : leaf < 1024) (hctr : ctr < 2 ^ 24) :
    (packHWotsBase layer leaf curRoot ||| (BitVec.ofNat 64 ctr <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (layer % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096),
      Nat.mod_eq_of_lt hctr]
  unfold packHWotsBase
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  have hlo : TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by unfold TAG_H_WOTS; omega
  have hsplit : ∀ (m : Nat), m < 2 ^ 24 →
      (TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 + m * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48).testBit i =
        if i < 24 then (TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12).testBit i
        else if i < 48 then m.testBit (i - 24)
        else (nodeHiBit curRoot).testBit (i - 48) := by
    intro m hm
    have htb : ∀ {a b k j : Nat}, a < 2 ^ k →
        (a + b * 2 ^ k).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
      intro a b k j ha
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hjk : j < k
      · rw [if_pos hjk]
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hjk)]
        rw [show a + b * 2 ^ k = a + (b * 2 ^ (k - j)) * 2 ^ j by rw [hpow]; ring,
            Nat.add_mul_div_right _ _ (by positivity)]
        have h2 : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
          rw [← pow_succ', show k - j - 1 + 1 = k - j by omega]
        rw [h2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]; simp
      · rw [if_neg hjk]
        have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt ha, Nat.zero_add]
    have hsum48 : TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 + m * 2 ^ 24 < 2 ^ 48 := by omega
    rw [htb hsum48]
    by_cases h48 : i < 48
    · rw [if_pos h48, htb hlo]
      by_cases h24 : i < 24
      · simp [h24]
      · simp [h24, h48]
    · simp [h48, show ¬ (i < 24) by omega]
  have hL := hsplit 0 (by decide)
  have hR := hsplit ctr hctr
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_testBit] at hL
  rw [hL, hR]
  by_cases h24 : i < 24
  · simp [h24, show ¬ (24 ≤ i) by omega]
  · by_cases h48 : i < 48
    · simp [h24, h48, show 24 ≤ i by omega, show i - 24 < 64 by omega]
    · have h0 : ctr.testBit (i - 24) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hctr (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h24, h48, show 24 ≤ i by omega, show i - 24 < 64 by omega, h0]

private theorem searchLoop_succ {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (fuel ctr : Nat) :
    searchLoop inputs decode (fuel + 1) ctr =
      (do
        let ans ← hQuery (inputs ctr)
        match decode ans with
        | some v => pure (some (ctr, v))
        | none => searchLoop inputs decode fuel (ctr + 1)) := rfl

private theorem searchLoop_zero {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (ctr : Nat) :
    searchLoop inputs decode 0 ctr = pure none := rfl

private def sgBlkHWotsPre        : List (BitVec 32) := (signTopCode.drop 205).take 9
private theorem sgIndepHWotsPre        : allPcIndep sgBlkHWotsPre = true := rfl
private theorem sgPresHWotsPre        : regFilePreserved [.x5, .x6, .x10, .x11, .x12] sgSymHWotsPre.res.st.regs = true := rfl
private def sgBlkHWotsArg        : List (BitVec 32) := (signTopCode.drop 215).take 1
private theorem sgIndepHWotsArg        : allPcIndep sgBlkHWotsArg = true := rfl
private theorem sgPresHWotsArg        : regFilePreserved [.x10] sgSymHWotsArg.res.st.regs = true := rfl
private theorem sgMemNilHWotsArg        : sgSymHWotsArg.res.st.mem = [] := rfl
private def sgBlkHWotsChk        : List (BitVec 32) := (signTopCode.drop 217).take 1
private theorem sgIndepHWotsChk        : allPcIndep sgBlkHWotsChk = true := rfl
private theorem sgPresHWotsChk        : regFilePreserved [] sgSymHWotsChk.res.st.regs = true := rfl
private theorem sgMemNilHWotsChk        : sgSymHWotsChk.res.st.mem = [] := rfl
private def sgBlkHWotsNext       : List (BitVec 32) := (signTopCode.drop 218).take 2
private theorem sgIndepHWotsNext       : allPcIndep sgBlkHWotsNext = true := rfl
private theorem sgPresHWotsNext       : regFilePreserved [.x8] sgSymHWotsNext.res.st.regs = true := rfl
private theorem sgMemNilHWotsNext       : sgSymHWotsNext.res.st.mem = [] := rfl
private def sgBlkHWotsFail       : List (BitVec 32) := (signTopCode.drop 220).take 1
private theorem sgIndepHWotsFail       : allPcIndep sgBlkHWotsFail = true := rfl
private theorem sgPresHWotsFail       : regFilePreserved [] sgSymHWotsFail.res.st.regs = true := rfl
private theorem sgMemNilHWotsFail       : sgSymHWotsFail.res.st.mem = [] := rfl
def hwotsLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

def hwotsLoopMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1318),(0x20018,0x200d8)]


private theorem flags_high {fs : List Bool} {s t : MachineState} (bound : fs.length≤184)
    (eq : ∀ a : Word,0x20018≤a.toNat → t.getMem a=s.getMem a) (flags : SignFlags fs s) : SignFlags fs t := by
  intro j hj
  rw [MachineState.getByte,eq]
  · exact flags j hj
  · rw [alignToDword_toNat,WidthSignEmit.addr,BitVec.toNat_ofNat];omega
theorem run (fs : List Bool)
    (l tree leaf : Nat) (curRoot : Node)
    (hl : l < D_LAYERS) (hlf : leaf < 1024) (size : fs.length=htSigBase l) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = SG_PC_sign_hwots_loop →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = packHWotsBase l leaf curRoot →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) →
      HtParamsTableAt s →
      HbufHWotsTail tree curRoot s → SignFlags fs s →
      SimRun WidthImages.signImage s
        (searchLoop (fun c => wireHWots l tree leaf c curRoot) (WidthBook.decode l) fuel ctr)
        (560 * fuel + 1120)
        (fun t res cost =>
          cost.steps ≤ 560 * fuel + 1120 ∧
          cost.cycles ≤ 830 * fuel + 1140 ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrL, vHt) =>
              ctrL < htMaxCtr l ∧
              t.pc = SG_PC_sign_hwots_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              RegsPreserved hwotsLoopClob s t ∧
              MemEqOutside hwotsLoopMem s t ∧
              SignFlags (fs++WidthFlags.ht l vHt) t ∧
            (∀ ci < htL l, htVf vHt ci ≤ htW l - 1) ∧
              (∀ i : Fin 23, i.val < htL l →
                (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val)) := by
  have width : fs.length≤184 := by
    rw [size];exact (by decide : ∀ j : Fin D_LAYERS,htSigBase j.val≤184) ⟨l,hl⟩
  have hsubPre : CodeAt WidthImages.signImage SG_PC_sign_hwots_loop sgBlkHWotsPre := CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubArg : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 215)) sgBlkHWotsArg :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubChk : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 217)) sgBlkHWotsChk :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubNext : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 218)) sgBlkHWotsNext :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsubFail : CodeAt WidthImages.signImage (0x1000#64 + BitVec.ofNat 64 (4 * 220)) sgBlkHWotsFail :=
    CodeAt.of_take (by decide) (by decide) (by decide) (by decide)
  have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
  have hmax_le : htMaxCtr l ≤ 2 ^ 24 := by
    unfold htMaxCtr htCtrBits; split_ifs <;> decide
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx3 hx8 hx9 hx21 hht htail initialFlags
    have hctr_lt : ctr < htMaxCtr l := by omega
    have hctr_u24 : ctr < 2 ^ 24 := lt_of_lt_of_le hctr_lt hmax_le
    -- 1. sgBlkHWotsPre (9 steps)
    have hstPre : Steps WidthImages.signImage s 9 9 _ :=
      symRun_reloc sgSymHWotsPre sgIndepHWotsPre hsubPre s hpc trivial
    set s1 := sgSymHWotsPre.res.st.toState s
      (sgSymHWotsPre.res.pc.eval s + (SG_PC_sign_hwots_loop - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 214) := by
      simp only [s1, SymState.toState_pc, sgSymHWotsPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hwots_loop 0x24#64
    have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHWotsPre s _
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := fun a hne => by
      simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval,
        show (0x1000#64 : Word) = ADDR_HBUF from rfl, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch WidthImages.signImage s1 = some (.base .ECALL) := by
      exact (CodeAt.fetch_at (CodeAt.of_take (by decide) (by decide) (by decide) (by decide) : CodeAt WidthImages.signImage (0x1000#64+BitVec.ofNat 64 (4*214)) [0x73#32]) 0 _ rfl s1 (by simpa using hpc1)).trans rfl
    have hvalid : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s1 = wireHWots l tree leaf ctr curRoot := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
      unfold wireHWots
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx8, hx9, hsh24, ADDR_HBUF, BitVec.add_zero, Nat.mul_zero, ↓reduceIte]
        exact pack_wireHWots_w0 l leaf ctr curRoot hl hlf hctr_u24
      · rw [hmem1_ne _ (by decide)]; exact htail.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.2
    have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
    rw [searchLoop_succ]
    refine (SimRun.bind hPreHash
      (m₂ := 550 + 560 * fuel' + 1120)
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 550 + 560 * fuel' + 1120 ∧
        c.cycles ≤ 690 + 830 * fuel' + 1140 ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrL, vHt) =>
            ctrL < htMaxCtr l ∧
            t.pc = SG_PC_sign_hwots_ok ∧
            t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            RegsPreserved hwotsLoopClob s t ∧
            MemEqOutside hwotsLoopMem s t ∧
            SignFlags (fs++WidthFlags.ht l vHt) t ∧
            (∀ ci < htL l, htVf vHt ci ≤ htW l - 1) ∧
            (∀ i : Fin 23, i.val < htL l →
              (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val))
      (fun sH wAns c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
        subst hsH
        have hpcH : (writeHash s1 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 215) := by
          rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
        have hwOut := writeHash_getMem_words s1 wAns
        rw [hs1_x12] at hwOut
        -- 2. sgBlkHWotsArg (1 step): mv a0, gp
        have hstArg : Steps WidthImages.signImage (writeHash s1 wAns) 1 1 _ :=
          symRun_reloc sgSymHWotsArg sgIndepHWotsArg hsubArg (writeHash s1 wAns) hpcH trivial
        set s2a := sgSymHWotsArg.res.st.toState (writeHash s1 wAns)
          (sgSymHWotsArg.res.pc.eval (writeHash s1 wAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 215) - 0x1000#64))
        have hpc2a : s2a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 216) := by
          simp only [s2a, SymState.toState_pc, sgSymHWotsArg.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 215)) 4#64
        have hregs2a : RegsPreserved [.x10] (writeHash s1 wAns) s2a := SymState.regsPreserved sgPresHWotsArg _ _
        have hmem2a : ∀ a, s2a.getMem a = (writeHash s1 wAns).getMem a := SymState.memEq_of_nil sgMemNilHWotsArg _ _
        have hs2a_a0 : s2a.getReg .x10 = BitVec.ofNat 64 l := by
          simp only [s2a, SymState.toState_getReg, sgSymHWotsArg.res, RegFile.get, E.eval]
          rw [writeHash_getReg, hregs1 .x3 (by decide), hx3]
        let s2 := s2a
        have hs2_mem := hmem2a
        have htgp : s2.getReg .x3=BitVec.ofNat 64 l :=
          (hregs2a .x3 (by decide)).trans ((writeHash_getReg s1 wAns .x3).trans ((hregs1 .x3 (by decide)).trans hx3))
        have high_mem : ∀ a : Word,0x20018≤a.toNat → s2.getMem a=s.getMem a := by
          intro a ha
          rw [hs2_mem,writeHash_getMem_ne _ _ _ _ _ _ _,hmem1_ne]
          all_goals first | rfl | (try rw [hs1_x12]);rintro rfl;change 0x20018≤_ at ha;revert ha;decide
        have flags2 := flags_high width high_mem initialFlags
        have hht2 : HtParamsTableAt s2 := by
          have hkeep_ht : ∀ a : Word, 0x2c00 ≤ a.toNat → s2.getMem a = s.getMem a := fun a ha => by
            rw [hs2_mem a,
                writeHash_getMem_ne s1 wAns a
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha),
                hmem1_ne a (by intro h; rw [h] at ha; simp [ADDR_HBUF] at ha)]
          intro j hj
          have hbase_ge : ∀ off : Nat, off ≤ 72 →
              0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off).toNat := fun off hoff => by
            rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by omega)]; omega
          have horig := hht j hj
          have h0 : 0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j)).toNat := by
            simpa using hbase_ge 0 (by decide)
          exact ⟨(hkeep_ht _ h0).trans horig.1,
                 (hkeep_ht _ (hbase_ge 8 (by decide))).trans horig.2.1,
                 (hkeep_ht _ (hbase_ge 16 (by decide))).trans horig.2.2.1,
                 (hkeep_ht _ (hbase_ge 24 (by decide))).trans horig.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 32 (by decide))).trans horig.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 40 (by decide))).trans horig.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 48 (by decide))).trans horig.2.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 56 (by decide))).trans horig.2.2.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 64 (by decide))).trans horig.2.2.2.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 72 (by decide))).trans horig.2.2.2.2.2.2.2.2.2⟩
        obtain ⟨kDw,cDw,s3,hkDw,hcDw,hstDw,hpc3',hregs3,hmem3,hdec3⟩ :=
          WidthSignTrial.run fs ⟨l,hl⟩ wAns s2 hpc2a hs2a_a0 htgp hht2
            (by rw [hs2_mem,hwOut.1]) (by rw [hs2_mem,hwOut.2.1]) size flags2
        -- 4. sgBlkHWotsChk (1 step)
        have hstChk : Steps WidthImages.signImage s3 1 1 _ :=
          symRun_reloc sgSymHWotsChk sgIndepHWotsChk hsubChk s3 hpc3' trivial
        set s4 := sgSymHWotsChk.res.st.toState s3
          (sgSymHWotsChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 217) - 0x1000#64))
        have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHWotsChk s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHWotsChk s3 _
        have hregs_s_s4 : RegsPreserved hwotsLoopClob s s4 := by
          have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s2a :=
            (hregs1.trans (writeHash_regsPreserved [] s1 wAns) (fun _ h => h) (by simp)).trans
              hregs2a (fun _ h => h) (by decide)
          exact (r1.trans (c:=hwotsLoopClob) hregs3 (by decide) (by decide)).trans hregs4 (by simp) (by simp)
        have hmem_s_s4 : MemEqOutside hwotsLoopMem s s4 := by
          intro a ha
          have h0 := ha (0x1000, 0x1008) (by simp [hwotsLoopMem])
          have h1 := ha (0x1200, 0x1220) (by simp [hwotsLoopMem])
          have h2 := ha (0x1300, 0x1318) (by simp [hwotsLoopMem])
          have h3 := ha (0x20018,0x200d8) (by simp [hwotsLoopMem])
          rw [hmem4 a, hmem3 a (by intro rng hrng;simp only [WidthSignTrial.maskMem,CodebookHelpers.decodeWotsMem,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hrng;rcases hrng with rfl|rfl;exact h3;exact h2), hs2_mem a,
              writeHash_getMem_ne s1 wAns a
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
              hmem1_ne a (by intro h; rw [h] at h0; simp [ADDR_HBUF] at h0)]
        have hStepDwChk : Steps WidthImages.signImage (writeHash s1 wAns) (1 + kDw + 1) (1 + cDw + 1) s4 :=
          Steps.of_eq ((hstArg.trans hstDw).trans hstChk) (by omega) (by omega)
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
          rw [hregs3 .x8 (by decide)]
          rw [hregs2a .x8 (by decide), writeHash_getReg, hregs1 .x8 (by decide), hx8]
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregs4 .x8 (by simp), hs3_8]
        cases hdw : WidthBook.decode l wAns with
        | some vHt =>
          simp only [WidthRoute.FlagResult,hdw] at hdec3
          simp only [WidthSignTrial.stepBound,WidthSignTrial.cycleBound,hdw,Option.isSome_some,if_true] at hkDw hcDw
          rcases hdec3 with ⟨hs3_10, hdig3, fl3⟩
          have fl4 := flags_high (by
            rw [List.length_append,size,WidthFlags.ht_len]
            exact (by decide : ∀ j : Fin D_LAYERS,htSigBase j.val+(htL j.val+htHeight j.val)≤184) ⟨l,hl⟩) (s:=s3) (t:=s4) (fun a _ => hmem4 a) fl3
          have hpc4 : s4.pc = SG_PC_sign_hwots_ok := by
            simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hs3_10,
              show (1#64 != 0#64) = true by decide, ↓reduceIte]
            decide
          refine (SimRun.of_steps_val (some (ctr, vHt)) hStepDwChk).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by dsimp; omega, by dsimp; omega, hctr_lt, hpc4, hs4_8, hregs_s_s4, hmem_s_s4, fl4,
            fun ci hci => ?_, fun i hi => by
              have digit := hdig3 ⟨i.val,hi⟩
              have ev := congrArg BitVec.toNat digit
              have sm : (vHt i).val<256 := by have := (vHt i).isLt;omega
              simpa [MachineState.getByte,hmem4,WidthDigitScan.ptr,ADDR_DIGITS,wotsNat,i.isLt,Nat.mod_eq_of_lt sm] using ev⟩
          have hci23 : ci < 23 := lt_of_lt_of_le hci (by unfold D_LAYERS at hl; interval_cases l <;> decide)
          simp only [htVf, hci23, ↓reduceDIte]
          have old := Option.filter_eq_some_iff.mp (show (decodeWots l wAns).filter _=some vHt from hdw)
          have hd_lt := (decodeWots_valid old.1).1 ⟨ci, hci23⟩
          omega
        | none =>
          simp only [WidthRoute.FlagResult,hdw] at hdec3
          simp only [WidthSignTrial.stepBound,WidthSignTrial.cycleBound,hdw,Option.isSome_none,Bool.false_eq_true,if_false] at hkDw hcDw
          obtain ⟨hdec3,flag3⟩ := hdec3
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 218) := by
            simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hdec3,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 217)) 4#64
          -- 5. sgBlkHWotsNext (2 steps)
          have hstNext : Steps WidthImages.signImage s4 2 2 _ :=
            symRun_reloc sgSymHWotsNext sgIndepHWotsNext hsubNext s4 hpc4 trivial
          set s5 := sgSymHWotsNext.res.st.toState s4
            (sgSymHWotsNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 218) - 0x1000#64))
          have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHWotsNext s4 _
          have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilHWotsNext s4 _
          have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by
            rw [hregs_s_s4 .x21 (by decide), hx21]
          have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 (htMaxCtr l)) =
              decide (ctr + 1 < htMaxCtr l) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
            exact bv_ofNat_slt (by omega) (by omega)
          cases fuel' with
          | zero =>
            have hge : ¬ (ctr + 1 < htMaxCtr l) := by omega
            have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 220) := by
              simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_21, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 218)) 8#64
            have hstFailJ : Steps WidthImages.signImage s5 1 1 _ :=
              symRun_reloc sgSymHWotsFail sgIndepHWotsFail hsubFail s5 hpc5 trivial
            set s6 := sgSymHWotsFail.res.st.toState s5
              (sgSymHWotsFail.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 220) - 0x1000#64))
            have hpc6 : s6.pc = SG_PC_sign_fail := by
              simp only [s6, SymState.toState_pc, sgSymHWotsFail.res, E.eval]; decide
            have hStepFail : Steps WidthImages.signImage (writeHash s1 wAns) (1 + kDw + 1 + 2 + 1) (1 + cDw + 1 + 2 + 1) s6 :=
              Steps.of_eq ((hStepDwChk.trans hstNext).trans hstFailJ) (by omega) (by omega)
            rw [searchLoop_zero]
            refine (SimRun.of_steps_val none hStepFail).conseq (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨by dsimp; omega, by dsimp; omega, hpc6⟩
          | succ fuel'' =>
            have hlt : ctr + 1 < htMaxCtr l := by omega
            have hpc5 : s5.pc = SG_PC_sign_hwots_loop := by
              simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_21, hslt, hlt, decide_true, ↓reduceIte]
              decide
            have hregs_s_s5 : RegsPreserved hwotsLoopClob s s5 :=
              hregs_s_s4.trans hregs5 (fun _ h => h) (by decide)
            have hmem_s_s5 : MemEqOutside hwotsLoopMem s s5 :=
              hmem_s_s4.trans (fun a _ => hmem5 a)
            have hht5 : HtParamsTableAt s5 := by
              have hkeep_ht : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x20018 → s5.getMem a = s.getMem a := fun a ha hb =>
                hmem_s_s5 a (fun r' hr' => by
                  simp [hwotsLoopMem] at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> dsimp <;> omega)
              intro j hj
              have hbase_ge : ∀ off : Nat, off ≤ 72 →
                  let a := ADDR_HT_PARAMS + BitVec.ofNat 64 (128*j) + BitVec.ofNat 64 off
                  0x2c00≤a.toNat ∧ a.toNat<0x20018 := by
                intro off hoff
                dsimp
                simp only [show ADDR_HT_PARAMS.toNat=11264 by rfl,BitVec.toNat_ofNat]; change j<4 at hj
                omega
              have horig := hht j hj
              have h0 : 0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j)).toNat ∧ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j)).toNat<0x20018 := by
                simpa using hbase_ge 0 (by decide)
              exact ⟨(hkeep_ht _ h0.1 h0.2).trans horig.1,
                     (hkeep_ht _ (hbase_ge 8 (by decide)).1 (hbase_ge 8 (by decide)).2).trans horig.2.1,
                     (hkeep_ht _ (hbase_ge 16 (by decide)).1 (hbase_ge 16 (by decide)).2).trans horig.2.2.1,
                     (hkeep_ht _ (hbase_ge 24 (by decide)).1 (hbase_ge 24 (by decide)).2).trans horig.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 32 (by decide)).1 (hbase_ge 32 (by decide)).2).trans horig.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 40 (by decide)).1 (hbase_ge 40 (by decide)).2).trans horig.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 48 (by decide)).1 (hbase_ge 48 (by decide)).2).trans horig.2.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 56 (by decide)).1 (hbase_ge 56 (by decide)).2).trans horig.2.2.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 64 (by decide)).1 (hbase_ge 64 (by decide)).2).trans horig.2.2.2.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 72 (by decide)).1 (hbase_ge 72 (by decide)).2).trans horig.2.2.2.2.2.2.2.2.2⟩
            have hkeep_hbuf : ∀ off ∈ ([8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64] : List Word),
                s5.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
              apply hmem_s_s5
              intro rng hrng
              simp only [List.mem_cons, List.not_mem_nil, or_false, hwotsLoopMem] at hoff hrng
              rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (rcases hrng with rfl | rfl | rfl | rfl <;> simp [ADDR_HBUF])
            have htail5 : HbufHWotsTail tree curRoot s5 :=
              ⟨by rw [hkeep_hbuf 8#64 (by simp)]; exact htail.1,
               by rw [hkeep_hbuf 16#64 (by simp)]; exact htail.2.1,
               by rw [hkeep_hbuf 24#64 (by simp)]; exact htail.2.2.1,
               by rw [hkeep_hbuf 32#64 (by simp)]; exact htail.2.2.2.1,
               by rw [hkeep_hbuf 40#64 (by simp)]; exact htail.2.2.2.2.1,
               by rw [hkeep_hbuf 48#64 (by simp)]; exact htail.2.2.2.2.2.1,
               by rw [hkeep_hbuf 56#64 (by simp)]; exact htail.2.2.2.2.2.2⟩
            have hStepNext : Steps WidthImages.signImage (writeHash s1 wAns) (1 + kDw + 1 + 2) (1 + cDw + 1 + 2) s5 :=
              Steps.of_eq (hStepDwChk.trans hstNext) (by omega) (by omega)
            have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
              (by rw [hregs_s_s5 .x3 (by decide), hx3])
              (by simp only [s5, SymState.toState_getReg, sgSymHWotsNext.res, RegFile.get, E.eval, BinOp.eval,
                    hs4_8, bv_ofNat_add])
              (by rw [hregs_s_s5 .x9 (by decide), hx9])
              (by rw [hregs_s_s5 .x21 (by decide), hx21])
              hht5 htail5 (flags_high width (s:=s3) (t:=s5) (fun a _ => (hmem5 a).trans (hmem4 a)) flag3)
            refine (SimRun.steps_then hStepNext hrec).conseq (by omega) ?_
            rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
            refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
            cases res with
            | none => exact hmatch
            | some p =>
              rcases hmatch with ⟨hplt, hpc_t, ht8, hregs_t, hmem_t, hf_t, hlt_t, hdig_t⟩
              exact ⟨hplt, hpc_t, ht8,
                hregs_s_s5.trans hregs_t (fun _ h => h) (fun _ h => h),
                hmem_s_s5.trans hmem_t, hf_t, hlt_t, hdig_t⟩)).conseq (by omega) ?_
    rintro t res cost ⟨sH, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul] at *; omega


#print axioms run
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignWots
