import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTreeDefs

namespace ShrincsGolfCandidate.Bgs4.Machine.SignLeafPrf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem not_mem_of_sub {r : Reg} {small large : List Reg} (h : r ∉ large)
    (hsub : ∀ q ∈ small, q ∈ large) : r ∉ small :=
  fun hr => h (hsub r hr)

/-- The signer’s paired leaf PRF writes the hash request, returns the first seed
    in `a4/a5` and saves the second seed in `ADDR_ODD_SEED`. `t6` is the link. -/
abbrev PRF_PAIR : Word := AutoLayout.SG_PC_leaf_prf_pair

def prfPairCode : List (BitVec 32) := (signCode.drop 2018).take 33

set_option maxRecDepth 100000 in
theorem codeAt_prfPair : CodeAt signImage PRF_PAIR prfPairCode :=
  AutoLayout.codeAt_SG_leaf_prf_pair

private def prfPre : List (BitVec 32) := [
  0x00001337#32, 0x00100293#32, 0x00c49393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32,
  0x001c5393#32, 0x01c39393#32, 0x0072e2b3#32, 0x00533023#32, 0x01233423#32, 0x01003383#32,
  0x01803e03#32, 0x00733823#32, 0x01c33c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32,
  0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32, 0x20050613#32]

private def prfPost : List (BitVec 32) := [
  0x00063703#32, 0x00863783#32, 0x01063383#32, 0x01863e03#32, 0x00003337#32, 0xa0030313#32,
  0x00733023#32, 0x01c33423#32]

shrincs_block prfPreSym := symRun {} prfPre 0x1000#64 28
shrincs_block prfPostSym := symRun {} prfPost 0x1000#64 12
private theorem prfPreIndep : allPcIndep prfPre = true := rfl
private theorem prfPostIndep : allPcIndep prfPost = true := rfl
private theorem prfPrePres : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] prfPreSym.res.st.regs = true := by decide
private theorem prfPostPres : regFilePreserved [.x6, .x7, .x14, .x15, .x28] prfPostSym.res.st.regs = true := by decide

private theorem prfRet (s : MachineState) (hpc : s.pc = PRF_PAIR + BitVec.ofNat 64 (4 * 32)) :
    Steps signImage s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch signImage s = some (.base (.JALR .x0 .x31 0#12)) :=
    (CodeAt.fetch_at codeAt_prfPair 32 0x000f8067#32 rfl s hpc).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) = some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem leafPrf_spec (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = PRF_PAIR)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 33
      (fun t ans cost =>
        t.pc = s.getReg .x31 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨33, 162, 1, 1⟩) := by
  have hsubPre : CodeAt signImage PRF_PAIR prfPre :=
    CodeAt.sub codeAt_prfPair 0 23 (by decide)
  have hsubPost : CodeAt signImage (PRF_PAIR + BitVec.ofNat 64 (4 * 24)) prfPost :=
    CodeAt.sub codeAt_prfPair 24 8 (by decide)
  set s2 := prfPreSym.res.st.toState s (prfPreSym.res.pc.eval s + (PRF_PAIR - 0x1000#64))
  have hstPre : Steps signImage s 23 23 s2 :=
    Steps.of_eq (symRun_reloc prfPreSym prfPreIndep hsubPre s hpc
      (by simp [Result.obligs, prfPreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])) rfl rfl
  have hpc2 : s2.pc = PRF_PAIR + BitVec.ofNat 64 (4 * 23) := by
    simp only [s2, SymState.toState_pc, prfPreSym.res, E.eval]; exact bv_reloc_idx PRF_PAIR 0 23
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s s2 :=
    SymState.regsPreserved prfPrePres s _
  have hmemPre : MemEqOutside [(0x1000, 0x1040)] s s2 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [prfPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc := (CodeAt.fetch_at codeAt_prfPair 23 0x00000073#32 rfl s2 hpc2).trans rfl
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, prfPreSym.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, prfPreSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, prfPreSym.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, prfPreSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s2 = wirePrfHt layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1, hs6, hs8]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, bv_ofNat_shr (by omega), show 2 * pair / 2 ^ 1 = pair by omega]
      exact packHdr0_prfHt layer leaf pair hl hlf (by omega)
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2]
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hsk0]
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hsk1]
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, prfPreSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hPreHash := SimRun.steps_then hstPre
    (SimRun.of_hash hfEc hs2_5 hval hq)
  rw [← bind_pure (hQuery (wirePrfHt layer tree leaf pair skSeed))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 9)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
      c₂ = ⟨9, 9, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s2 ans).pc = PRF_PAIR + BitVec.ofNat 64 (4 * 24) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 23) + 4#64 = BitVec.ofNat 64 (4 * 24) by decide]
      have hpost12 : (writeHash s2 ans).getReg .x12 = ADDR_HOUT :=
        ((writeHash_regsPreserved [] s2 ans) .x12 (by simp)).trans hs2_12
      have hoblPost : prfPostSym.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, prfPostSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hpost12, ADDR_HOUT] <;> decide
      have hstPost := symRun_reloc prfPostSym prfPostIndep hsubPost (writeHash s2 ans) hpcH hoblPost
      set pcPost := prfPostSym.res.pc.eval (writeHash s2 ans) + (PRF_PAIR + BitVec.ofNat 64 (4 * 24) - 0x1000#64)
      set u := prfPostSym.res.st.toState (writeHash s2 ans) pcPost
      have hpcU : u.pc = PRF_PAIR + BitVec.ofNat 64 (4 * 32) := by
        simp only [u, pcPost, SymState.toState_pc, prfPostSym.res, E.eval]
        exact bv_reloc_idx PRF_PAIR 24 8
      have hstRet := prfRet u hpcU
      have hw := writeHash_getMem_words s2 ans
      rw [hs2_12] at hw
      refine (SimRun.of_steps_val ans (Steps.of_eq (hstPost.trans hstRet) rfl rfl :
        Steps signImage (writeHash s2 ans) 9 9 _)).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      have hregsPost : RegsPreserved [.x6, .x7, .x14, .x15, .x28] (writeHash s2 ans) (prfPostSym.res.st.toState (writeHash s2 ans) pcPost) :=
        SymState.regsPreserved prfPostPres (writeHash s2 ans) pcPost
      have hmemPost : MemEqOutside [(0x2a00, 0x2a10)] (writeHash s2 ans) (prfPostSym.res.st.toState (writeHash s2 ans) pcPost) := by
        apply SymState.memEqOutside (writeHash s2 ans) pcPost
        intro kv hkv a ha
        have h1 := ha (0x2a00, 0x2a10) (by simp)
        simp only [prfPostSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · change u.getReg .x31 &&& ~~~1#64 = _
        rw [hregsPost .x31 (by decide), (writeHash_regsPreserved [] s2 ans) .x31 (by decide), hregsPre .x31 (by decide)]
      · simp only [MachineState.getReg_setPC, u, SymState.toState_getReg, prfPostSym.res, RegFile.get, E.eval, BinOp.eval, hpost12, ADDR_HOUT, BitVec.add_zero]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_seedNode_lo]
      · simp only [MachineState.getReg_setPC, u, SymState.toState_getReg, prfPostSym.res, RegFile.get, E.eval, BinOp.eval, hpost12, ADDR_HOUT, BitVec.add_zero]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.2.1, nodeLo1_seedNode_lo]
      · simp only [MachineState.getMem_setPC, u, SymState.toState_getMem, prfPostSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED, hpost12, ADDR_HOUT]
        have hne : (0x2a00#64 : Word) ≠ 0x2a08#64 := by decide
        simp only [hne, ↓reduceIte]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.2.2.1, nodeLo0_seedNode_hi]
      · simp only [MachineState.getMem_setPC, u, SymState.toState_getMem, prfPostSym.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED, hpost12, ADDR_HOUT,
          show (0x2a00#64 + 8#64 : Word) = 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.2.2.2, nodeLo1_seedNode_hi]
      · intro r hr
        rw [MachineState.getReg_setPC, hregsPost r (not_mem_of_sub hr (by decide)),
          (writeHash_regsPreserved [] s2 ans) r (by simp), hregsPre r (not_mem_of_sub hr (by decide))]
      · intro a ha
        have h1 : (prfPostSym.res.st.toState (writeHash s2 ans) pcPost).getMem a = (writeHash s2 ans).getMem a :=
          hmemPost a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x2a00, 0x2a10) (by simp))
        have h2 : (writeHash s2 ans).getMem a = s2.getMem a :=
          writeHash_memEqOutside (ranges := [(0x1200, 0x1220)]) s2 ans (fun k hk addr haddr => by
            have h0 := haddr (0x1200, 0x1220) (by simp)
            rw [hs2_12]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl <;> (intro heq; rw [heq] at h0; revert h0; decide)) a
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x1200, 0x1220) (by simp))
        have h3 : s2.getMem a = s.getMem a := hmemPre a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [hr]; exact ha (0x1000, 0x1040) (by simp))
        rw [MachineState.getMem_setPC, h1, h2, h3])).conseq (m₂ := 33) (by omega) ?_
  rintro t a c ⟨sHash, ans, c1, c2, ⟨c1', ⟨_, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpcT, h14, h15, hodd0, hodd1, hregs, hmem, rfl⟩, _, rfl⟩ _
  exact ⟨hpcT, h14, h15, hodd0, hodd1, hregs, hmem, by
    simp only [ExecCost.add, wirePrfHt, wirePrf, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]⟩

/-- Call the shared PRF and jump over the caller's odd-seed path. -/
theorem leafPrf_call_spec {code : List (BitVec 32)} {base target : Word} {i : Nat}
    {wCall wJump : BitVec 32} {offCall offJump : BitVec 21}
    (hcode : CodeAt signImage base code)
    (wc : code[i]? = some wCall) (wj : code[i + 1]? = some wJump)
    (dc : decodeInstruction wCall = some (.base (.JAL .x31 offCall)))
    (dj : decodeInstruction wJump = some (.base (.JAL .x0 offJump)))
    (hc : base + BitVec.ofNat 64 (4 * i) + signExtend21 offCall = PRF_PAIR)
    (hj : base + BitVec.ofNat 64 (4 * (i + 1)) + signExtend21 offJump = target)
    (hlink : base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)))
    (hal : (base + BitVec.ofNat 64 (4 * (i + 1))) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * (i + 1)))
    (skSeed : BitVec 128) (layer tree leaf pair : Nat) (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * i))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun signImage s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 35
      (fun t ans cost =>
        t.pc = target ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28, .x31] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨35, 164, 1, 1⟩) := by
  let link := base + BitVec.ofNat 64 (4 * (i + 1))
  set u := (s.setReg .x31 link).setPC PRF_PAIR
  have hf := (CodeAt.fetch_at hcode i wCall wc s hpc).trans dc
  have hs : ordinaryStep s (.base (.JAL .x31 offCall)) = some u := by
    change some ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 offCall)) = some u
    simp only [hpc, hlink, hc, u, link]
  have hcall : Steps signImage s 1 1 u := Steps.step hf hs (Steps.refl u)
  have hr : RegsPreserved [.x31] s u :=
    (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm : ∀ a, u.getMem a = s.getMem a := fun a => by
    simp only [u, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hprf := leafPrf_spec skSeed layer tree leaf pair hl hlf hp u rfl
    ((hr .x9 (by decide)).trans hs1) ((hr .x18 (by decide)).trans hs2)
    ((hr .x22 (by decide)).trans hs6) ((hr .x24 (by decide)).trans hs8)
    ((hm _).trans hsk0) ((hm _).trans hsk1)
  have hprf' := SimRun.steps_then hcall hprf
  refine (SimRun.then_steps (k := 1) (cyc := 1) (f := fun t => t.setPC target) hprf' ?_).conseq (by decide) ?_
  · rintro t ans c ⟨c', ⟨hpcT, _, _, _, _, _, _, _⟩, _, _⟩ _
    have ht : t.pc = link := by
      rw [hpcT, show u.getReg .x31 = link from rfl, hal]
    have hfj := (CodeAt.fetch_at hcode (i + 1) wJump wj t ht).trans dj
    have hst := Steps.of_j0 hfj
    rwa [ht, hj] at hst
  · rintro ver ans c ⟨t, c', ⟨c'', ⟨_, h14, h15, h0, h8, hregs, hmem, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · exact (MachineState.getReg_setPC ..).trans h14
    · exact (MachineState.getReg_setPC ..).trans h15
    · exact (MachineState.getMem_setPC ..).trans h0
    · exact (MachineState.getMem_setPC ..).trans h8
    · intro r hkeep
      rw [MachineState.getReg_setPC, hregs r (not_mem_of_sub hkeep (by decide)), hr r (not_mem_of_sub hkeep (by decide))]
    · exact fun a ha => (MachineState.getMem_setPC ..).trans ((hmem a ha).trans (hm a))

end ShrincsGolfCandidate.Bgs4.Machine.SignLeafPrf
