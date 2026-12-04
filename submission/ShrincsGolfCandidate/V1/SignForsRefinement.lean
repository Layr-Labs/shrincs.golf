import ShrincsGolfCandidate.V1.SignCommon

namespace ShrincsGolfCandidate.V1.SignForsRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon Requests

/-- State just before signing reads the first FORS leaf index. -/
def ForsEntry (s : MachineState) (tree : Word) : Prop :=
  s.pc = 0x10dc ∧
  s.getReg .x5 = 0 ∧ s.getReg .x8 = 0x2000 ∧ s.getReg .x9 = 0x2200 ∧
  s.getReg .x18 = tree ∧ s.getReg .x19 = 0 ∧ s.getReg .x20 = 0x90 ∧
  s.getReg .x21 = 0x2260 ∧ s.getReg .x25 = 0x20000

shrincs_block prfMsgSetup := pathRun {} Images.signImage 0 23 0x1000 SymState.init

theorem prfMsgSetup_steps {s : MachineState} (hpc : s.pc = 0x1000) :
    Steps Images.signImage s 22 22 (prfMsgSetup.res.toState s) :=
  blockSteps prfMsgSetup hpc trivial

theorem prfMsgSetup_regs (s : MachineState) :
    (prfMsgSetup.res.toState s).pc = 0x1058 ∧
    (prfMsgSetup.res.toState s).getReg .x5 = 0 ∧
    (prfMsgSetup.res.toState s).getReg .x8 = 0x2000 ∧
    (prfMsgSetup.res.toState s).getReg .x9 = 0x2200 ∧
    (prfMsgSetup.res.toState s).getReg .x10 = 0x2000 ∧
    (prfMsgSetup.res.toState s).getReg .x11 = 64 ∧
    (prfMsgSetup.res.toState s).getReg .x12 = 0x2200 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prfMsgSetup_words (s : MachineState) (i : Fin 8) :
    MemWord (prfMsgSetup.res.toState s) (0x2000 + 8 * i.val)
      (![2, 0, s.getMem 16, s.getMem 24, s.getMem 48, s.getMem 56,
        s.getMem 64, s.getMem 72] i) := by
  fin_cases i <;> rfl

shrincs_block hMsgSetup := pathRun {} Images.signImage 0x1090 14 0x105c hashBases
shrincs_block hMsgIter := pathRun {} Images.signImage 0 3 0x1090 hashBases
shrincs_block hMsgCheck := symRunAux {} (Images.signImage.code.drop 39) 0x109c 2 hashBases
shrincs_block hMsgNext := symRunAux {} (Images.signImage.code.drop 41) 0x10a4 2 hashBases
shrincs_block hmsgFail := pathRun {} Images.signImage 0 3 0x10ac SymState.init
shrincs_block hMsgSuccess := pathRun {} Images.signImage 0x10dc 10 0x10b8 hashBases

theorem hmsgFail_steps {s : MachineState} (hpc : s.pc = 0x10ac) :
    Steps Images.signImage s 2 2 (hmsgFail.res.toState s) :=
  blockSteps hmsgFail hpc trivial

theorem hmsgFail_exec {s : MachineState} (hpc : s.pc = 0x10ac) (fuel : Nat) :
    execute Images.signImage (fuel + 3) s =
      pure ⟨.failure, hmsgFail.res.toState s, 3, 0⟩ := by
  rw [show fuel + 3 = fuel + 1 + 2 by omega, (hmsgFail_steps hpc).execute]
  have hf := (pathRun_sound {} Images.signImage 0 s _ _ _ _ hmsgFail
    (by simp [hmsgFail.res])).2.2 rfl
  rw [execute_halt fuel hf (by rfl)]
  have h₁₀ : (hmsgFail.res.toState s).getReg .x10 = 1 := rfl
  simp [Execution.charge, -Result.toState_getReg, h₁₀]

theorem hMsgSetup_steps {s : MachineState} (hpc : s.pc = 0x105c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 13 13 (hMsgSetup.res.toState s) :=
  hashBasesSteps hMsgSetup hpc h₈ h₉ trivial

theorem hMsgIter_steps {s : MachineState} (hpc : s.pc = 0x1090)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 2 2 (hMsgIter.res.toState s) :=
  hashBasesSteps hMsgIter hpc h₈ h₉ trivial

theorem hMsgIter_words (s : MachineState) (i : Fin 8) :
    MemWord (hMsgIter.res.toState s) (0x2000 + 8 * i.val)
      (![s.getMem 0x2000, s.getMem 0x2008, s.getReg .x6 ^^^ s.getReg .x29, s.getMem 0x2018,
        s.getMem 0x2020, s.getMem 0x2028, s.getMem 0x2030, s.getMem 0x2038] i) := by
  fin_cases i <;> rfl

theorem hMsgCheck_steps {s : MachineState} (hpc : s.pc = 0x109c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 2 2 (hMsgCheck.res.toState s) := by
  have hcode : CodeAt Images.signImage 0x109c (Images.signImage.code.drop 39) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp⟩⟩
  have hs := (symRunAux_sound {} Images.signImage s _ _ _ _ _ hMsgCheck hcode
    ((Oblig.all_iff s _).mp (show hMsgCheck.res.obligs s from trivial))).1
  rwa [hashBases_toState s _ h₈ h₉, ← hpc, setPC_self] at hs

theorem hMsgNext_steps {s : MachineState} (hpc : s.pc = 0x10a4)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 2 2 (hMsgNext.res.toState s) := by
  have hcode : CodeAt Images.signImage 0x10a4 (Images.signImage.code.drop 41) :=
    ⟨by decide, by decide, by decide, by exact ⟨[], by simp⟩⟩
  have hs := (symRunAux_sound {} Images.signImage s _ _ _ _ _ hMsgNext hcode
    ((Oblig.all_iff s _).mp (show hMsgNext.res.obligs s from trivial))).1
  rwa [hashBases_toState s _ h₈ h₉, ← hpc, setPC_self] at hs

theorem hMsgSuccess_steps {s : MachineState} (hpc : s.pc = 0x10b8)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 9 9 (hMsgSuccess.res.toState s) :=
  hashBasesSteps hMsgSuccess hpc h₈ h₉ trivial

theorem hMsgSuccess_entry (s : MachineState) (h₅ : s.getReg .x5 = 0) :
    ForsEntry (hMsgSuccess.res.toState s) ((s.getMem 0x2220 <<< 24) >>> 24) :=
  ⟨rfl, h₅, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- One unconditional prefix of the FORS pair loop, through HASH argument setup.
shrincs_block forsPairRequest := pathRun {} Images.signImage 0 12 0x1108 hashBases

theorem forsPairRequest_steps {s : MachineState} (hpc : s.pc = 0x1108)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 11 11 (forsPairRequest.res.toState s) :=
  hashBasesSteps forsPairRequest hpc h₈ h₉ trivial

private def forsPairHeader (k p : Word) : Word :=
  257#64 ||| (k <<< 16) ||| (p <<< 24)

private theorem forsPairHeader_eq (k p : Word) (hk : k < 256#64) (hp : p < 32768#64) :
    forsPairHeader k p = w0PrfSecret 1 k.toNat p.toNat := by
  have hk' : k.toNat < 256 := hk
  have hp' : p.toNat < 32768 := hp
  have h₁ := headerField_toNat 257#64 k 16 (by decide) (by omega)
  have h₂ := headerField_toNat (257#64 ||| (k <<< 16)) p 24
    (by rw [h₁]; change 257 + k.toNat * 65536 < 16777216; omega) (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [forsPairHeader, h₂, h₁, w0PrfSecret, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt hk', BitVec.toNat_ofNat,
    Nat.reducePow, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
  omega


private theorem forsPairRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (forsPairRequest.res.toState s) (0x2000 + 8 * i.val)
      (![forsPairHeader (s.getReg .x19) (s.getReg .x23), s.getMem 0x2008,
        s.getReg .x26, s.getReg .x27, s.getMem 0x2020, s.getMem 0x2028,
        s.getMem 0x2030, s.getMem 0x2038] i) := by
  fin_cases i <;> rfl

theorem forsPairRequest_hash (h : Hash) (s : MachineState) (tree : Word) (seed : Node)
    (h₅ : s.getReg .x5 = 0)
    (hk : s.getReg .x19 < 256#64) (hp : s.getReg .x23 < 32768#64)
    (ht : s.getMem 0x2008 = tree) (hs₀ : s.getReg .x26 = seed.1) (hs₁ : s.getReg .x27 = seed.2)
    (hz₀ : s.getMem 0x2020 = 0) (hz₁ : s.getMem 0x2028 = 0)
    (hz₂ : s.getMem 0x2030 = 0) (hz₃ : s.getMem 0x2038 = 0) :
    let q := reqPrfSecret 1 (s.getReg .x19).toNat (s.getReg .x23).toNat tree seed
    Segment h (forsPairRequest.res.toState s) (writeHash (forsPairRequest.res.toState s) (h q))
      ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall forsPairRequest s trivial rfl) h₅
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh := forsPairRequest_words s i
    rw [forsPairHeader_eq _ _ hk hp, ht, hs₀, hs₁, hz₀, hz₁, hz₂, hz₃] at hh
    exact hh

theorem prfMsgSetup_hash (h : Hash) (s : MachineState) (sk : SecretKey) (msg : Message)
    (hs : MemNode s 16 (Spec.skPrf sk))
    (hm₀ : MemWord s 48 (msg.extractLsb' 0 64))
    (hm₁ : MemWord s 56 (msg.extractLsb' 64 64))
    (hm₂ : MemWord s 64 (msg.extractLsb' 128 64))
    (hm₃ : MemWord s 72 (msg.extractLsb' 192 64)) :
    Segment h (prfMsgSetup.res.toState s)
      (writeHash (prfMsgSetup.res.toState s) (h (reqPrfMsg (Spec.skPrf sk) msg)))
      ⟨1, 130, 1, 1⟩ := by
  obtain ⟨_, h₅, _, _, h₁₀, h₁₁, h₁₂⟩ := prfMsgSetup_regs s
  apply Segment.hash h (blocks_ecall prfMsgSetup s trivial rfl) h₅
  · exact hashArgumentsValid_one h₁₀ h₁₁ h₁₂ (by decide) (by decide)
  · apply hashInput_one h₁₀ h₁₁ (by decide) (by decide)
    intro i
    have hh := prfMsgSetup_words s i
    obtain ⟨hsk₀, hsk₁⟩ := hs
    change s.getMem 16 = _ at hsk₀
    change s.getMem 24 = _ at hsk₁
    change s.getMem 48 = _ at hm₀
    change s.getMem 56 = _ at hm₁
    change s.getMem 64 = _ at hm₂
    change s.getMem 72 = _ at hm₃
    rw [hsk₀, hsk₁, hm₀, hm₁, hm₂, hm₃] at hh
    exact hh

theorem hMsgIter_hash (h : Hash) (s : MachineState) (r0 : Node) (ctr : Nat) (msg : Message)
    (h₅ : s.getReg .x5 = 0)
    (h₁₀ : s.getReg .x10 = 0x2000) (h₁₁ : s.getReg .x11 = 64) (h₁₂ : s.getReg .x12 = 0x2220)
    (h₆ : s.getReg .x6 = r0.1) (h₂₉ : s.getReg .x29 = BitVec.ofNat 64 ctr)
    (hw₀ : MemWord s 0x2000 3) (hw₁ : MemWord s 0x2008 0) (hw₃ : MemWord s 0x2018 r0.2)
    (hm₀ : MemWord s 0x2020 (msg.extractLsb' 0 64))
    (hm₁ : MemWord s 0x2028 (msg.extractLsb' 64 64))
    (hm₂ : MemWord s 0x2030 (msg.extractLsb' 128 64))
    (hm₃ : MemWord s 0x2038 (msg.extractLsb' 192 64)) :
    Segment h (hMsgIter.res.toState s)
      (writeHash (hMsgIter.res.toState s) (h (reqHMsg (Spec.randStep r0 ctr) msg))) ⟨1, 130, 1, 1⟩ := by
  apply Segment.hash h (blocks_ecall hMsgIter s trivial rfl) h₅
  · exact hashArgumentsValid_one h₁₀ h₁₁ h₁₂ (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) h₁₀ h₁₁ (by decide) (by decide)
    intro i
    have hh := hMsgIter_words s i
    change s.getMem 0x2000 = _ at hw₀
    change s.getMem 0x2008 = _ at hw₁
    change s.getMem 0x2018 = _ at hw₃
    change s.getMem 0x2020 = _ at hm₀
    change s.getMem 0x2028 = _ at hm₁
    change s.getMem 0x2030 = _ at hm₂
    change s.getMem 0x2038 = _ at hm₃
    rw [hw₀, hw₁, h₆, h₂₉, hw₃, hm₀, hm₁, hm₂, hm₃] at hh
    exact hh

private theorem digest_tree_word (d : BitVec 256) :
    ((d.extractLsb' 0 64 <<< 24) >>> 24) = (Spec.parseDigest d).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ha : i + 24 < 64 ↔ i < 40 := by omega
  have hb : ¬ i + 24 < 24 := by omega
  simp only [Spec.parseDigest, BitVec.ofNat_toNat, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  simp [hi, ha, hb, Nat.add_comm]


/-- The state after the first message hash, before preparing the digest request. -/
def randomState (s : MachineState) (prf : BitVec 256) : MachineState :=
  writeHash (prfMsgSetup.res.toState s) prf

theorem randomState_memory (s : MachineState) (prf : BitVec 256) (addr : Word) :
    (randomState s prf).getMem addr =
      if addr = 0x2218 then prf.extractLsb' 192 64 else
      if addr = 0x2210 then prf.extractLsb' 128 64 else
      if addr = 0x2208 then prf.extractLsb' 64 64 else
      if addr = 0x2200 then prf.extractLsb' 0 64 else
        (prfMsgSetup.res.toState s).getMem addr := by
  have ha := prfMsgSetup_regs s
  rw [randomState, writeHash_getMem, ha.2.2.2.2.2.2]
  rfl

theorem randomState_prefix (h : Hash) (s : MachineState) (sk : SecretKey) (msg : Message)
    (hp : s.pc = 0x1000) (hprf : MemNode s 16 (Spec.skPrf sk))
    (hm₀ : MemWord s 48 (msg.extractLsb' 0 64))
    (hm₁ : MemWord s 56 (msg.extractLsb' 64 64))
    (hm₂ : MemWord s 64 (msg.extractLsb' 128 64))
    (hm₃ : MemWord s 72 (msg.extractLsb' 192 64)) :
    let prf := h (reqPrfMsg (Spec.skPrf sk) msg)
    let t := randomState s prf
    Segment h s t ⟨23, 152, 1, 1⟩ ∧
    MemNode t 0x2200 (loNode prf) ∧
    MemWord t 0x2020 (msg.extractLsb' 0 64) ∧ MemWord t 0x2028 (msg.extractLsb' 64 64) ∧
    MemWord t 0x2030 (msg.extractLsb' 128 64) ∧ MemWord t 0x2038 (msg.extractLsb' 192 64) := by
  dsimp only
  refine ⟨(Segment.ordinary h (prfMsgSetup_steps hp)).trans
    (prfMsgSetup_hash h s sk msg hprf hm₀ hm₁ hm₂ hm₃), ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold MemWord
    rw [randomState_memory]
    first | exact hm₀ | exact hm₁ | exact hm₂ | exact hm₃ | rfl

private theorem powField_lhu_eq (d : BitVec 256) :
    (LoadKind.fromWord .hu (d.extractLsb' 192 64) 0 == 0#64) = decide (Spec.powField d = 0#16) := by
  have h1 : LoadKind.fromWord .hu (d.extractLsb' 192 64) 0 = (Spec.powField d).zeroExtend 64 := by
    change (extractHalfword (d.extractLsb' 192 64) 0).zeroExtend 64 = _
    apply congrArg (fun v : BitVec 16 => v.zeroExtend 64)
    apply BitVec.eq_of_toNat_eq
    simp [extractHalfword, Spec.powField, BitVec.truncate, BitVec.extractLsb'_toNat,
      BitVec.toNat_setWidth, Nat.mod_mod_of_dvd]
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth]

/-- Loop invariant at the head of the `H_MSG` randomizer-grinding loop (`0x1090`). -/
private structure HMsgInv (r0 : Node) (seed : Node) (msg : Message) (ctr : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1090
  x5 : s.getReg .x5 = 0
  x6 : s.getReg .x6 = r0.1
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x10 : s.getReg .x10 = 0x2000
  x11 : s.getReg .x11 = 64
  x12 : s.getReg .x12 = 0x2220
  x29 : s.getReg .x29 = BitVec.ofNat 64 ctr
  x30 : s.getReg .x30 = BitVec.ofNat 64 Spec.HMSG_GRIND_MAX
  w0 : MemWord s 0x2000 3
  w1 : MemWord s 0x2008 0
  w3 : MemWord s 0x2018 r0.2
  m0 : MemWord s 0x2020 (msg.extractLsb' 0 64)
  m1 : MemWord s 0x2028 (msg.extractLsb' 64 64)
  m2 : MemWord s 0x2030 (msg.extractLsb' 128 64)
  m3 : MemWord s 0x2038 (msg.extractLsb' 192 64)
  rhi : MemWord s 136 r0.2
  seed : MemNode s 0 seed

private theorem hMsgGrindLoop (h : Hash) (r0 seed : Node) (msg : Message) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      ctr + fuel = Spec.HMSG_GRIND_MAX →
      HMsgInv r0 seed msg ctr s →
      match Spec.grindHMsgAux h r0 msg ctr fuel with
      | none =>
        ∃ t c, Segment h s t c ∧
          c.steps = 7 * fuel ∧ c.cycles = 136 * fuel ∧
          c.blocks = fuel ∧ c.calls = fuel ∧ t.pc = 0x10ac
      | some (winCtr, r, d) =>
        ∃ t c, Segment h s t c ∧
          c.steps = 7 * (winCtr - ctr) + 14 ∧
          c.cycles = 136 * (winCtr - ctr) + 143 ∧
          c.blocks = (winCtr - ctr) + 1 ∧ c.calls = (winCtr - ctr) + 1 ∧
          ForsEntry t (Spec.parseDigest d).1 ∧ MemNode t 128 r ∧
          MemNode t 0 seed ∧
          ∀ i : Fin 4, MemWord t (0x2220 + 8 * i.val) (d.extractLsb' (64 * i.val) 64) := by
  intro fuel
  induction fuel with
  | zero =>
    intro ctr s hsum inv
    exfalso
    -- fuel = 0 is never reached with HMsgInv at 0x1090; handled by the base case inside succ.
    -- Wait: handle fuel = 0 cleanly by letting the `bltu` check at fuel = 1 exit directly.
    omega
  | succ fuel ih =>
    intro ctr s hsum inv
    let r := Spec.randStep r0 ctr
    let d := h (reqHMsg r msg)
    let a := hMsgIter.res.toState s
    let b := writeHash a d
    let c1 := hMsgCheck.res.toState b
    have h₁ : Segment h s a ⟨2, 2, 0, 0⟩ :=
      Segment.ordinary h (hMsgIter_steps inv.pc inv.x8 inv.x9)
    have h₂ : Segment h a b ⟨1, 130, 1, 1⟩ :=
      hMsgIter_hash h s r0 ctr msg inv.x5 inv.x10 inv.x11 inv.x12 inv.x6 inv.x29
        inv.w0 inv.w1 inv.w3 inv.m0 inv.m1 inv.m2 inv.m3
    have hb_pc : b.pc = 0x109c := rfl
    have hb_x8 : b.getReg .x8 = 0x2000 := inv.x8
    have hb_x9 : b.getReg .x9 = 0x2200 := inv.x9
    have h₃ : Segment h b c1 ⟨2, 2, 0, 0⟩ :=
      Segment.ordinary h (hMsgCheck_steps hb_pc hb_x8 hb_x9)
    have ha12 : a.getReg .x12 = 0x2220 := inv.x12
    have hb_mem (addr : Word) : b.getMem addr =
        if addr = 0x2238 then d.extractLsb' 192 64 else
        if addr = 0x2230 then d.extractLsb' 128 64 else
        if addr = 0x2228 then d.extractLsb' 64 64 else
        if addr = 0x2220 then d.extractLsb' 0 64 else a.getMem addr := by
      unfold b; rw [writeHash_getMem, ha12]; rfl
    have hb_dig : b.getMem 0x2238 = d.extractLsb' 192 64 := by rw [hb_mem]; rfl
    have hc1_pc : c1.pc = if Spec.powField d = 0#16 then 0x10b8 else 0x10a4 := by
      change (if LoadKind.fromWord .hu (b.getMem 0x2238) 0 == 0#64 then (0x10b8 : Word) else 0x10a4) = _
      rw [hb_dig, powField_lhu_eq d]
      by_cases hp : Spec.powField d = 0#16 <;> simp [hp]
    unfold Spec.grindHMsgAux
    dsimp only
    change match (if Spec.powField d = 0#16 then some (ctr, r, d)
      else Spec.grindHMsgAux h r0 msg (ctr + 1) fuel) with | none => _ | some _ => _
    by_cases hp : Spec.powField d = 0#16
    · simp only [hp, if_true]
      have hc1_pc' : c1.pc = 0x10b8 := by rw [hc1_pc, if_pos hp]
      let t := hMsgSuccess.res.toState c1
      have h₄ : Segment h c1 t ⟨9, 9, 0, 0⟩ :=
        Segment.ordinary h (hMsgSuccess_steps hc1_pc' inv.x8 inv.x9)
      have hseg := ((h₁.trans h₂).trans h₃).trans h₄
      refine ⟨t, _, hseg, by simp [Cost.add], by simp [Cost.add], by simp [Cost.add], by simp [Cost.add], ?_, ?_, ?_, ?_⟩
      · have he := hMsgSuccess_entry c1 inv.x5
        have h2220 : c1.getMem 0x2220 = d.extractLsb' 0 64 := by
          change b.getMem 0x2220 = _; rw [hb_mem]; rfl
        rw [h2220, digest_tree_word] at he
        exact he
      · constructor
        · change c1.getReg .x31 = r.1
          change s.getReg .x6 ^^^ s.getReg .x29 = r0.1 ^^^ BitVec.ofNat 64 ctr
          rw [inv.x6, inv.x29]
        · change b.getMem 136 = r.2
          rw [hb_mem]
          exact inv.rhi
      · constructor
        · change b.getMem 0 = seed.1; rw [hb_mem]; exact inv.seed.1
        · change b.getMem 8 = seed.2; rw [hb_mem]; exact inv.seed.2
      · intro i
        fin_cases i <;> (unfold MemWord; change b.getMem _ = _; rw [hb_mem]; rfl)
    · simp only [hp, if_false]
      have hc1_pc' : c1.pc = 0x10a4 := by rw [hc1_pc, if_neg hp]
      let c2 := hMsgNext.res.toState c1
      have h₄ : Segment h c1 c2 ⟨2, 2, 0, 0⟩ :=
        Segment.ordinary h (hMsgNext_steps hc1_pc' inv.x8 inv.x9)
      have hseg1 := ((h₁.trans h₂).trans h₃).trans h₄
      have hc2_x29 : c2.getReg .x29 = BitVec.ofNat 64 (ctr + 1) := by
        change s.getReg .x29 + 1#64 = _
        rw [inv.x29, ← BitVec.ofNat_add]
      have hc2_pc : c2.pc = if ctr + 1 < Spec.HMSG_GRIND_MAX then 0x1090 else 0x10ac := by
        change (if BitVec.ult (s.getReg .x29 + 1#64) (s.getReg .x30) then (0x1090 : Word) else 0x10ac) = _
        rw [show s.getReg .x29 + 1#64 = BitVec.ofNat 64 (ctr + 1) from hc2_x29, inv.x30]
        have hlt1 : ctr + 1 < 2 ^ 64 := by unfold Spec.HMSG_GRIND_MAX at *; omega
        have hlt2 : Spec.HMSG_GRIND_MAX < 2 ^ 64 := by decide
        simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      cases fuel with
      | zero =>
        simp only [Spec.grindHMsgAux]
        have hpc_end : c2.pc = 0x10ac := by rw [hc2_pc, if_neg (by omega)]
        exact ⟨c2, _, hseg1, by simp [Cost.add], by simp [Cost.add], by simp [Cost.add], by simp [Cost.add], hpc_end⟩
      | succ fuel' =>
        have hpc_loop : c2.pc = 0x1090 := by rw [hc2_pc, if_pos (by omega)]
        have inv' : HMsgInv r0 seed msg (ctr + 1) c2 := {
          pc := hpc_loop
          x5 := inv.x5
          x6 := inv.x6
          x8 := inv.x8
          x9 := inv.x9
          x10 := inv.x10
          x11 := inv.x11
          x12 := inv.x12
          x29 := hc2_x29
          x30 := inv.x30
          w0 := by unfold MemWord; change b.getMem 0x2000 = 3; rw [hb_mem]; exact inv.w0
          w1 := by unfold MemWord; change b.getMem 0x2008 = 0; rw [hb_mem]; exact inv.w1
          w3 := by unfold MemWord; change b.getMem 0x2018 = r0.2; rw [hb_mem]; exact inv.w3
          m0 := by unfold MemWord; change b.getMem 0x2020 = _; rw [hb_mem]; exact inv.m0
          m1 := by unfold MemWord; change b.getMem 0x2028 = _; rw [hb_mem]; exact inv.m1
          m2 := by unfold MemWord; change b.getMem 0x2030 = _; rw [hb_mem]; exact inv.m2
          m3 := by unfold MemWord; change b.getMem 0x2038 = _; rw [hb_mem]; exact inv.m3
          rhi := by unfold MemWord; change b.getMem 136 = r0.2; rw [hb_mem]; exact inv.rhi
          seed := ⟨by unfold MemWord; change b.getMem 0 = seed.1; rw [hb_mem]; exact inv.seed.1,
                   by unfold MemWord; change b.getMem 8 = seed.2; rw [hb_mem]; exact inv.seed.2⟩
        }
        have hrec := ih (ctr + 1) c2 (by omega) inv'
        cases hg : Spec.grindHMsgAux h r0 msg (ctr + 1) (fuel' + 1) with
        | none =>
          rw [hg] at hrec
          obtain ⟨t, ctail, htail, hs, hc, hb, hq, hpc⟩ := hrec
          exact ⟨t, _, hseg1.trans htail, by simp [Cost.add]; omega, by simp [Cost.add]; omega,
            by simp [Cost.add]; omega, by simp [Cost.add]; omega, hpc⟩
        | some val =>
          rcases val with ⟨winCtr, r', d'⟩
          rw [hg] at hrec
          obtain ⟨t, ctail, htail, hs, hc, hb, hq, hfe, hr', hsd, hdig⟩ := hrec
          have hge : ctr + 1 ≤ winCtr := by
            -- winCtr ≥ ctr + 1 since grindHMsgAux starts at ctr + 1
            clear hrec htail hs hc hb hq hfe hr' hsd hdig
            revert ctr
            induction fuel' + 1 with
            | zero => intro ctr hg; simp [Spec.grindHMsgAux] at hg
            | succ m ihm =>
              intro ctr hg
              unfold Spec.grindHMsgAux at hg
              dsimp only at hg
              split at hg
              · simp only [Option.some.injEq, Prod.mk.injEq] at hg; omega
              · have := ihm (ctr + 1) hg; omega
          exact ⟨t, _, hseg1.trans htail, by simp [Cost.add]; omega, by simp [Cost.add]; omega,
            by simp [Cost.add]; omega, by simp [Cost.add]; omega, hfe, hr', hsd, hdig⟩

theorem randomState_regs (s : MachineState) (prf : BitVec 256) :
    (randomState s prf).pc = 0x105c ∧
    (randomState s prf).getReg .x5 = 0 ∧
    (randomState s prf).getReg .x8 = 0x2000 ∧
    (randomState s prf).getReg .x9 = 0x2200 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem randomState_seed (s : MachineState) (prf : BitVec 256) (seed : Node)
    (hs : MemNode s 0 seed) : MemNode (randomState s prf) 0 seed := by
  obtain ⟨h₀, h₁⟩ := hs
  constructor
  · change (randomState s prf).getMem 0 = _
    rw [randomState_memory]
    exact h₀
  · change (randomState s prf).getMem 8 = _
    rw [randomState_memory]
    exact h₁

private theorem signEntry_setup (h : Hash) (sk : SecretKey) (msg : Message) :
    let s := initialState Images.submission .sign (sk, msg)
    let r0 := loNode (h (reqPrfMsg (Spec.skPrf sk) msg))
    ∃ a, Segment h s a ⟨36, 165, 1, 1⟩ ∧ HMsgInv r0 (Spec.skSeed sk) msg 0 a := by
  dsimp only
  obtain ⟨hp, hseed, hprf, hm₀, hm₁, hm₂, hm₃⟩ := initialSignInput sk msg
  let s := initialState Images.submission .sign (sk, msg)
  let prf := h (reqPrfMsg (Spec.skPrf sk) msg)
  let r0 := loNode prf
  let r := randomState s prf
  obtain ⟨hr_seg, hr_node, h0, h1, h2, h3⟩ := randomState_prefix h s sk msg hp hprf hm₀ hm₁ hm₂ hm₃
  obtain ⟨hpc, h5, h8, h9⟩ := randomState_regs s prf
  let a := hMsgSetup.res.toState r
  have ha_seg : Segment h r a ⟨13, 13, 0, 0⟩ := Segment.ordinary h (hMsgSetup_steps hpc h8 h9)
  have hseed' := randomState_seed s prf _ hseed
  refine ⟨a, hr_seg.trans ha_seg, {
    pc := rfl, x5 := h5, x6 := hr_node.1, x8 := rfl, x9 := rfl,
    x10 := rfl, x11 := rfl, x12 := rfl, x29 := rfl, x30 := rfl,
    w0 := rfl, w1 := rfl, w3 := hr_node.2,
    m0 := h0, m1 := h1, m2 := h2, m3 := h3,
    rhi := hr_node.2, seed := hseed'
  }⟩

theorem signEntry_none (h : Hash) (sk : SecretKey) (msg : Message)
    (hgrind : Spec.grindHMsgF h (loNode (h (reqPrfMsg (Spec.skPrf sk) msg))) msg = none) :
    let s := initialState Images.submission .sign (sk, msg)
    ∃ t c, Segment h s t c ∧
      c.Fits (45 + 7 * Spec.HMSG_GRIND_MAX) (303 + 136 * Spec.HMSG_GRIND_MAX)
        (1 + Spec.HMSG_GRIND_MAX) (1 + Spec.HMSG_GRIND_MAX) ∧
      t.pc = 0x10ac := by
  dsimp only
  let r0 := loNode (h (reqPrfMsg (Spec.skPrf sk) msg))
  obtain ⟨a, ha, inv⟩ := signEntry_setup h sk msg
  have hloop := hMsgGrindLoop h r0 (Spec.skSeed sk) msg Spec.HMSG_GRIND_MAX 0 a (by omega) inv
  change match Spec.grindHMsgF h r0 msg with | none => _ | some _ => _ at hloop
  rw [hgrind] at hloop
  obtain ⟨t, c, ht, hs, hc, hb, hq, hpc⟩ := hloop
  exact ⟨t, _, ha.trans ht, ⟨by simp [Cost.add]; omega, by simp [Cost.add]; omega,
    by simp [Cost.add]; omega, by simp [Cost.add]; omega⟩, hpc⟩

theorem signEntry_some (h : Hash) (sk : SecretKey) (msg : Message)
    {ctr : Nat} {r : Node} {d : BitVec 256}
    (hgrind : Spec.grindHMsgF h (loNode (h (reqPrfMsg (Spec.skPrf sk) msg))) msg = some (ctr, r, d)) :
    let s := initialState Images.submission .sign (sk, msg)
    let r0 := loNode (h (reqPrfMsg (Spec.skPrf sk) msg))
    ∃ t c, Segment h s t c ∧
      c.Fits (45 + 7 * Spec.HMSG_GRIND_MAX) (303 + 136 * Spec.HMSG_GRIND_MAX)
        (1 + Spec.hmsgGrindStepsF h r0 msg) (1 + Spec.hmsgGrindStepsF h r0 msg) ∧
      ForsEntry t (Spec.parseDigest d).1 ∧ MemNode t 128 r ∧
      MemNode t 0 (Spec.skSeed sk) ∧
      ∀ i : Fin 4, MemWord t (0x2220 + 8 * i.val) (d.extractLsb' (64 * i.val) 64) := by
  dsimp only
  let r0 := loNode (h (reqPrfMsg (Spec.skPrf sk) msg))
  obtain ⟨a, ha, inv⟩ := signEntry_setup h sk msg
  have hloop := hMsgGrindLoop h r0 (Spec.skSeed sk) msg Spec.HMSG_GRIND_MAX 0 a (by omega) inv
  change match Spec.grindHMsgF h r0 msg with | none => _ | some _ => _ at hloop
  rw [hgrind] at hloop
  obtain ⟨t, c, ht, hs, hc, hb, hq, hfe, hr, hsd, hdig⟩ := hloop
  have hsteps : Spec.hmsgGrindStepsF h r0 msg = ctr + 1 := by
    unfold Spec.hmsgGrindStepsF; rw [hgrind]
  have hle : ctr + 1 ≤ Spec.HMSG_GRIND_MAX := by
    rw [← hsteps]; exact Spec.hmsgGrindStepsF_le h r0 msg
  exact ⟨t, _, ha.trans ht, ⟨by simp [Cost.add]; omega, by simp [Cost.add]; omega,
    by simp [Cost.add, hsteps]; omega, by simp [Cost.add, hsteps]; omega⟩, hfe, hr, hsd, hdig⟩

private def forsTreeBase : SymState :=
  { hashBases with regs := hashBases.regs.set .x25 (.c 0x20000) }

private theorem forsTreeBase_toState (s : MachineState) (pc : Word)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) (h₂₅ : s.getReg .x25 = 0x20000) :
    forsTreeBase.toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h₈.symm | exact h₉.symm | exact h₂₅.symm

shrincs_block forsNodeRequest := pathRun { noAlias := true } Images.signImage 0 22 0x123c forsTreeBase

private theorem forsNodeRequest_obligs (s : MachineState)
    (hj : s.getReg .x28 < 32768#64) : forsNodeRequest.res.obligs s := by
  simp [Result.obligs, forsNodeRequest.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    BinOp.eval, accessValid, rangeValid, MEMORY_BYTES]
  have hj' : (s.getReg .x28).toNat < 32768 := hj
  simp only [Nat.shiftLeft_eq]
  repeat' apply And.intro
  all_goals first
    | omega
    | (intro he
       have hn := congrArg (fun w : Word => w.toNat) he
       simp [Nat.shiftLeft_eq] at hn
       omega)


theorem forsNodeRequest_steps {s : MachineState} (hpc : s.pc = 0x123c)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200)
    (h₂₅ : s.getReg .x25 = 0x20000) (hj : s.getReg .x28 < 32768#64) :
    Steps Images.signImage s 21 21 (forsNodeRequest.res.toState s) := by
  have hh := (pathRun_sound { noAlias := true } Images.signImage 0 s _ _ _ _ forsNodeRequest
    ((Oblig.all_iff s _).mp (forsNodeRequest_obligs s hj))).1
  rwa [forsTreeBase_toState s _ h₈ h₉ h₂₅, ← hpc, SignCommon.setPC_self] at hh

private def forsNodeHeader (k height j : Word) : Word :=
  24#64 ||| (k <<< 8) ||| (height <<< 16) ||| (j <<< 24)

private theorem forsNodeHeader_eq (k height j : Word)
    (hk : k < 256#64) (hh : height < 256#64) (hj : j < 65536#64) :
    forsNodeHeader k height j = w0ForsNode k.toNat height.toNat j.toNat := by
  have hk' : k.toNat < 256 := hk
  have hh' : height.toNat < 256 := hh
  have hj' : j.toNat < 65536 := hj
  have h₁ := headerField_toNat 24#64 k 8 (by decide) (by omega)
  have h₂ := headerField_toNat (24#64 ||| (k <<< 8)) height 16
    (by rw [h₁]; change 24 + k.toNat * 256 < 65536; omega) (by omega)
  have h₃ := headerField_toNat (24#64 ||| (k <<< 8) ||| (height <<< 16)) j 24
    (by rw [h₂, h₁]; change 24 + k.toNat * 256 + height.toNat * 65536 < 16777216; omega)
    (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [forsNodeHeader, h₃, h₂, h₁, w0ForsNode, BitVec.toNat_ofNat]
  simp only [Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hh', Nat.mod_eq_of_lt hj',
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega


private theorem forsNodeRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (forsNodeRequest.res.toState s) (0x2000 + 8 * i.val)
      (let tree := s.getReg .x28 <<< 5
       ![forsNodeHeader (s.getReg .x19) (s.getReg .x23) (s.getReg .x28), s.getMem 0x2008,
        s.getMem (tree + 0x20000), s.getMem (tree + 0x20008),
        s.getMem (tree + 0x20010), s.getMem (tree + 0x20018),
        s.getMem 0x2030, s.getMem 0x2038] i) := by
  fin_cases i <;> rfl

theorem forsNodeRequest_hash (h : Hash) (s : MachineState) (tree : Word) (left right : Node)
    (h₅ : s.getReg .x5 = 0)
    (hk : s.getReg .x19 < 256#64) (hh : s.getReg .x23 < 256#64)
    (hj : s.getReg .x28 < 32768#64)
    (htree : s.getMem 0x2008 = tree)
    (hl₀ : s.getMem ((s.getReg .x28 <<< 5) + 0x20000) = left.1)
    (hl₁ : s.getMem ((s.getReg .x28 <<< 5) + 0x20008) = left.2)
    (hr₀ : s.getMem ((s.getReg .x28 <<< 5) + 0x20010) = right.1)
    (hr₁ : s.getMem ((s.getReg .x28 <<< 5) + 0x20018) = right.2)
    (hz₀ : s.getMem 0x2030 = 0) (hz₁ : s.getMem 0x2038 = 0) :
    let q := reqForsNode (s.getReg .x19).toNat (s.getReg .x23).toNat (s.getReg .x28).toNat
      tree left right
    Segment h (forsNodeRequest.res.toState s)
      (writeHash (forsNodeRequest.res.toState s) (h q)) ⟨1, 130, 1, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall forsNodeRequest s (forsNodeRequest_obligs s hj) rfl) h₅
  · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
  · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
    intro i
    have hh' := forsNodeRequest_words s i
    dsimp only at hh'
    have hidx : s.getReg .x28 < 65536#64 := by
      have hh : (s.getReg .x28).toNat < 32768 := hj
      change (s.getReg .x28).toNat < 65536
      omega
    rw [forsNodeHeader_eq _ _ _ hk hh hidx, htree, hl₀, hl₁, hr₀, hr₁, hz₀, hz₁] at hh'
    exact hh'

shrincs_block forsNodeReturn := pathRun { noAlias := true } Images.signImage 0x12b0 8 0x1294 forsTreeBase
shrincs_block forsNodeBranch := symRun {} [0xf98e66e3#32] 0x12b0 1

private theorem forsNodeReturn_obligs (s : MachineState) (hj : s.getReg .x28 < 32768#64) :
    forsNodeReturn.res.obligs s := by
  simp [Result.obligs, forsNodeReturn.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    BinOp.eval, accessValid, rangeValid, MEMORY_BYTES]
  have hj' : (s.getReg .x28).toNat < 32768 := hj
  simp only [Nat.shiftLeft_eq]
  repeat' apply And.intro
  all_goals first
    | omega
    | (intro he
       have hn := congrArg (fun w : Word => w.toNat) he
       simp [Nat.shiftLeft_eq] at hn
       omega)

theorem forsNodeReturn_steps {s : MachineState} (hp : s.pc = 0x1294)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200)
    (h₂₅ : s.getReg .x25 = 0x20000) (hj : s.getReg .x28 < 32768#64) :
    Steps Images.signImage s 7 7 (forsNodeReturn.res.toState s) := by
  have hh := (pathRun_sound { noAlias := true } Images.signImage 0x12b0 s _ _ _ _ forsNodeReturn
    ((Oblig.all_iff s _).mp (forsNodeReturn_obligs s hj))).1
  rwa [forsTreeBase_toState s _ h₈ h₉ h₂₅, ← hp, SignCommon.setPC_self] at hh

theorem forsNodeReturn_mem (s : MachineState) (a : Word) :
    (forsNodeReturn.res.toState s).getMem a =
      if a = (s.getReg .x28 <<< 4) + 0x20008 then s.getMem 0x2208
      else if a = (s.getReg .x28 <<< 4) + 0x20000 then s.getMem 0x2200
      else s.getMem a := rfl

theorem forsNodeReturn_index (s : MachineState) :
    (forsNodeReturn.res.toState s).getReg .x28 = s.getReg .x28 + 1#64 := rfl

private theorem forsNodeBranch_code : CodeAt Images.signImage 0x12b0 [0xf98e66e3#32] := by
  unfold CodeAt
  decide +kernel

theorem forsNodeBranch_steps {s : MachineState} (hp : s.pc = 0x12b0) :
    Steps Images.signImage s 1 1 (forsNodeBranch.res.toState s) :=
  symRun_sound forsNodeBranch forsNodeBranch_code s hp trivial

theorem forsNodeBranch_pc (s : MachineState) :
    (forsNodeBranch.res.toState s).pc =
      if s.getReg .x28 < s.getReg .x24 then 0x123c#64 else 0x12b4#64 := by
  change (if BitVec.ult (s.getReg .x28) (s.getReg .x24) then _ else _) = _
  simp only [BitVec.ult_iff_lt, E.eval]

structure ForsNodeReady (s : MachineState) (tree : Word) : Prop where
  pc : s.pc = 0x123c
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x25 : s.getReg .x25 = 0x20000
  treeIndex : s.getReg .x19 < 256#64
  height : s.getReg .x23 < 256#64
  nodeIndex : s.getReg .x28 < 32768#64
  treeWord : s.getMem 0x2008 = tree
  zero0 : s.getMem 0x2030 = 0
  zero1 : s.getMem 0x2038 = 0

def forsNodeQuery (s : MachineState) (tree : Word) : Query :=
  let a := s.getReg .x28 <<< 5
  reqForsNode (s.getReg .x19).toNat (s.getReg .x23).toNat (s.getReg .x28).toNat tree
    (s.getMem (a + 0x20000), s.getMem (a + 0x20008))
    (s.getMem (a + 0x20010), s.getMem (a + 0x20018))

private theorem forsNodeRequest_frame (s : MachineState) (addr : Word)
    (ha : 0x20000#64 ≤ addr) :
    (forsNodeRequest.res.toState s).getMem addr = s.getMem addr := by
  apply Result.toState_getMem_frame
  intro p hp
  simp only [forsNodeRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  have ha' : 131072 ≤ addr.toNat := ha
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    apply word_ne_of_toNat_gt <;> simp [Addr.eval] <;> omega

/-- One in-place FORS reduction round. The only modified tree node is the parent slot. -/
theorem forsNodeRound (h : Hash) (s : MachineState) (tree : Word) (ready : ForsNodeReady s tree) :
    let ans := h (forsNodeQuery s tree)
    let parent := s.getReg .x28 <<< 4
    ∃ t, Segment h s t ⟨30, 159, 1, 1⟩ ∧
      t.getReg .x28 = s.getReg .x28 + 1#64 ∧
      t.pc = (if s.getReg .x28 + 1#64 < s.getReg .x24 then 0x123c#64 else 0x12b4#64) ∧
      ∀ addr : Word, 0x20000#64 ≤ addr →
        t.getMem addr =
          if addr = parent + 0x20008 then ans.extractLsb' 64 64
          else if addr = parent + 0x20000 then ans.extractLsb' 0 64
          else s.getMem addr := by
  dsimp only
  let a := forsNodeRequest.res.toState s
  let b := writeHash a (h (forsNodeQuery s tree))
  let c := forsNodeReturn.res.toState b
  let t := forsNodeBranch.res.toState c
  have h₁ : Segment h s a ⟨21, 21, 0, 0⟩ :=
    Segment.ordinary h (forsNodeRequest_steps ready.pc ready.x8 ready.x9 ready.x25 ready.nodeIndex)
  have h₂ : Segment h a b ⟨1, 130, 1, 1⟩ :=
    forsNodeRequest_hash h s tree _ _ ready.x5 ready.treeIndex ready.height ready.nodeIndex
      ready.treeWord rfl rfl rfl rfl ready.zero0 ready.zero1
  have hb : b.getReg .x28 = s.getReg .x28 := rfl
  have hb' : b.getReg .x28 < 32768#64 := by rw [hb]; exact ready.nodeIndex
  have h₃ : Segment h b c ⟨7, 7, 0, 0⟩ :=
    Segment.ordinary h (forsNodeReturn_steps (by rfl) (by rfl) (by rfl) (by rfl) hb')
  have h₄ : Segment h c t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (forsNodeBranch_steps (by rfl))
  refine ⟨t, ((h₁.trans h₂).trans h₃).trans h₄, rfl, ?_, ?_⟩
  · have hc : c.getReg .x24 = s.getReg .x24 := rfl
    change (forsNodeBranch.res.toState c).pc = _
    rw [forsNodeBranch_pc, forsNodeReturn_index, hb, hc]
  · intro addr ha
    have hdest : a.getReg .x12 = 0x2200#64 := rfl
    have hmem (addr : Word) : b.getMem addr =
        if addr = 0x2218#64 then (h (forsNodeQuery s tree)).extractLsb' 192 64 else
        if addr = 0x2210#64 then (h (forsNodeQuery s tree)).extractLsb' 128 64 else
        if addr = 0x2208#64 then (h (forsNodeQuery s tree)).extractLsb' 64 64 else
        if addr = 0x2200#64 then (h (forsNodeQuery s tree)).extractLsb' 0 64 else a.getMem addr := by
      unfold b
      rw [writeHash_getMem, hdest]
      rfl
    have hb₀ : b.getMem 0x2200 = (h (forsNodeQuery s tree)).extractLsb' 0 64 := by rw [hmem]; rfl
    have hb₁ : b.getMem 0x2208 = (h (forsNodeQuery s tree)).extractLsb' 64 64 := by rw [hmem]; rfl
    have hbframe : b.getMem addr = s.getMem addr := by
      have hn₀ : addr ≠ 0x2200#64 := by
        apply word_ne_of_toNat_gt
        have ha' : 131072 ≤ addr.toNat := ha
        change 8704 < addr.toNat
        omega
      have hn₁ : addr ≠ 0x2208#64 := by
        apply word_ne_of_toNat_gt
        have ha' : 131072 ≤ addr.toNat := ha
        change 8712 < addr.toNat
        omega
      have hn₂ : addr ≠ 0x2210#64 := by
        apply word_ne_of_toNat_gt
        have ha' : 131072 ≤ addr.toNat := ha
        change 8720 < addr.toNat
        omega
      have hn₃ : addr ≠ 0x2218#64 := by
        apply word_ne_of_toNat_gt
        have ha' : 131072 ≤ addr.toNat := ha
        change 8728 < addr.toNat
        omega
      rw [hmem]
      simp only [hn₀, hn₁, hn₂, hn₃, if_false]
      exact forsNodeRequest_frame s addr ha
    change (forsNodeReturn.res.toState b).getMem addr = _
    rw [forsNodeReturn_mem, hb, hb₀, hb₁, hbframe]

-- All eighteen loop branches are determined by the literal copy counter.
shrincs_block forsCompressSetup := pathRun {} Images.signImage 0 114 0x12e4 hashBases

theorem forsCompressSetup_steps {s : MachineState} (hpc : s.pc = 0x12e4)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200) :
    Steps Images.signImage s 113 113 (forsCompressSetup.res.toState s) :=
  hashBasesSteps forsCompressSetup hpc h₈ h₉ trivial

private def forsCompressWords (s : MachineState) (i : Fin 24) : Word :=
  if i.val = 0 then 28
  else if i.val = 1 then s.getReg .x18
  else if i.val < 18 then s.getMem (BitVec.ofNat 64 (0x2260 + 8 * (i.val - 2)))
  else 0

theorem forsCompressSetup_words (s : MachineState) (i : Fin 24) :
    MemWord (forsCompressSetup.res.toState s) (0x2000 + 8 * i.val) (forsCompressWords s i) := by
  fin_cases i <;> rfl

private theorem forsCompressWords_eq (s : MachineState) (roots : Fin 8 → Node)
    (hm : ∀ i, MemNode s (0x2260 + 16 * i.val) (roots i)) :
    (⟨2, Requests.packWords 24 (forsCompressWords s)⟩ : Query) =
      reqForsCompress (s.getReg .x18) roots := by
  unfold reqForsCompress qBlock3
  apply congrArg (fun words => (⟨2, Requests.packWords 24 words⟩ : Query))
  funext i
  by_cases h₀ : i.val = 0
  · simp [forsCompressWords, h₀]
  by_cases h₁ : i.val = 1
  · simp [forsCompressWords, h₁]
  by_cases h₂ : i.val < 18
  · simp only [forsCompressWords, h₀, h₁, h₂, ite_false, ite_true, dite_true]
    let j : Fin 8 := ⟨(i.val - 2) / 2, by omega⟩
    obtain ⟨hl, hr⟩ := hm j
    split
    · rename_i heven
      have he : 8 * (i.val - 2) = 16 * j.val := by dsimp [j]; omega
      rw [he]
      exact hl
    · rename_i hodd
      have he : 8 * (i.val - 2) = 16 * j.val + 8 := by dsimp [j]; omega
      rw [he, ← Nat.add_assoc]
      exact hr
  · simp [forsCompressWords, h₀, h₁, h₂]

theorem forsCompressSetup_hash (h : Hash) (s : MachineState)
    (roots : Fin 8 → Node) (h₅ : s.getReg .x5 = 0)
    (hm : ∀ i, MemNode s (0x2260 + 16 * i.val) (roots i)) :
    let q := reqForsCompress (s.getReg .x18) roots
    Segment h (forsCompressSetup.res.toState s)
      (writeHash (forsCompressSetup.res.toState s) (h q)) ⟨1, 390, 3, 1⟩ := by
  dsimp only
  apply Segment.hash h (blocks_ecall forsCompressSetup s trivial rfl) h₅
  · have h₁₀ : (forsCompressSetup.res.toState s).getReg .x10 = 0x2000 := rfl
    have h₁₁ : (forsCompressSetup.res.toState s).getReg .x11 = 192 := rfl
    have h₁₂ : (forsCompressSetup.res.toState s).getReg .x12 = 0x2240 := rfl
    simp [hashArgumentsValid, h₁₀, h₁₁, h₁₂, rangeValid, MEMORY_BYTES]
  · have h₁₀ : (forsCompressSetup.res.toState s).getReg .x10 = 0x2000 := rfl
    have h₁₁ : (forsCompressSetup.res.toState s).getReg .x11 = 192 := rfl
    unfold hashInput
    rw [h₁₀, h₁₁]
    change (⟨2, readBuffer _ 0x2000 (8 * 24)⟩ : Query) = _
    rw [readBuffer_packWords _ 0x2000 (forsCompressWords s) (by decide) (by decide)
      (forsCompressSetup_words s)]
    exact forsCompressWords_eq s roots hm

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- Registers that identify the FORS tree and its signature slot. -/
structure ForsTreeRegs (s : MachineState) (tree : Word) (k sig : Nat) : Prop where
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x18 : s.getReg .x18 = tree
  x19 : s.getReg .x19 = BitVec.ofNat 64 k
  x20 : s.getReg .x20 = BitVec.ofNat 64 sig
  x25 : s.getReg .x25 = 0x20000

private abbrev forsScratch (a : Nat) : Prop := 0x2000 ≤ a ∧ a < 0x2220

private abbrev inNode (base a : Nat) : Prop := a = base ∨ a = base + 8

private abbrev forestAddr (i : Nat) : Nat := 0x20000 + 16 * i

private abbrev regNat (s : MachineState) (r : Reg) (n : Nat) : Prop :=
  s.getReg r = BitVec.ofNat 64 n

private theorem validNode {a : Nat} (h : a + 16 ≤ MEMORY_BYTES) (ha : a % 8 = 0) :
    accessValid (BitVec.ofNat 64 a) 8 = true ∧
    accessValid (BitVec.ofNat 64 (a + 8)) 8 = true :=
  ⟨word_access (by (try dsimp only [forestAddr, inNode] at *); omega) ha, word_access (by (try dsimp only [forestAddr, inNode] at *); omega) (by (try dsimp only [forestAddr, inNode] at *); omega)⟩

private theorem fors_addr (n : Nat) :
    (BitVec.ofNat 64 n <<< (4 : Nat)) + 0x20000#64 = BitVec.ofNat 64 (forestAddr n) := by
  rw [word_shiftNat]
  change BitVec.ofNat 64 (n * 16) + BitVec.ofNat 64 0x20000 = _
  rw [word_addNat, Nat.mul_comm n, Nat.add_comm]

private theorem sameNode {s t : MachineState} {p : Nat → Prop} {a : Nat} {n : Node}
    (h : Frame s t p) (ha : a + 8 < 2 ^ 64) (h₀ : ¬ p a) (h₁ : ¬ p (a + 8))
    (hn : MemNode s a n) : MemNode t a n := h.node ha h₀ h₁ hn

private theorem hashFrame (s : MachineState) (ans : BitVec 256)
    (hreg : s.getReg .x12 = 0x2200) : Frame s (writeHash s ans) forsScratch := by
  intro a ha hout
  rw [writeHash_getMem, hreg]
  have h (i : Nat) (hi : 0x2200 ≤ i) (hj : i < 0x2220) :
      BitVec.ofNat 64 a ≠ BitVec.ofNat 64 i :=
    word_neNat ha (by (try dsimp only [forestAddr, inNode] at *); omega) (by (try dsimp only [forestAddr, inNode] at *); omega)
  change (if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2218 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2210 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2208 then _ else
    if BitVec.ofNat 64 a = BitVec.ofNat 64 0x2200 then _ else _) = _
  rw [if_neg (h 0x2218 (by decide) (by decide)), if_neg (h 0x2210 (by decide) (by decide)),
    if_neg (h 0x2208 (by decide) (by decide)), if_neg (h 0x2200 (by decide) (by decide))]

private theorem pairRequestFrame (s : MachineState) :
    Frame s (forsPairRequest.res.toState s) forsScratch := by
  intro a ha hout
  apply Result.toState_getMem_frame
  intro p hp
  simp only [forsPairRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    apply word_neNat ha (by decide) <;> omega

shrincs_block forsPairLoad := pathRun {} Images.signImage 0x114c 6 0x1138 hashBases
shrincs_block forsLeaf0Branch := symRun {} (signSlice 0x114c 1) 0x114c 1
shrincs_block forsLeaf1Branch := symRun {} (signSlice 0x11a4 1) 0x11a4 1
shrincs_block forsLeaf0Save := pathRun {} Images.signImage 0x1158 3 0x1150 SymState.init
shrincs_block forsLeaf1Save := pathRun {} Images.signImage 0x11b0 3 0x11a8 SymState.init
shrincs_block forsLeaf0Req := pathRun {} Images.signImage 0 12 0x1158 hashBases
shrincs_block forsLeaf1Req := pathRun {} Images.signImage 0 12 0x11b0 hashBases
shrincs_block forsLeaf0Store := pathRun {noAlias := true} Images.signImage 0x11a4 8 0x1188 forsTreeBase
shrincs_block forsLeaf1Store :=
  symRunAux {noAlias := true} (signSlice 0x11e0 7) 0x11e0 7 forsTreeBase

private theorem branch_ne (a b yes no : Word) :
    (if a != b then yes else no) = if a = b then no else yes := by
  by_cases hh : a = b <;> simp [hh]

private def leafSelect (s : MachineState) (second : Bool) : MachineState :=
  let t := if second then forsLeaf1Branch.res.toState s else forsLeaf0Branch.res.toState s
  if s.getReg .x28 = s.getReg .x22 then
    if second then forsLeaf1Save.res.toState t else forsLeaf0Save.res.toState t
  else t

private theorem leafSelect_pc (s : MachineState) (b : Bool) :
    (leafSelect s b).pc = if b then 0x11b0#64 else 0x1158#64 := by
  cases b <;> by_cases he : s.getReg .x28 = s.getReg .x22
  all_goals
    simp only [leafSelect, Bool.false_eq_true, if_false, if_true, he]
    first | rfl | (change (if s.getReg .x28 != s.getReg .x22 then _ else _) = _
                   rw [branch_ne, if_neg he]
                   rfl)

private theorem leafSelect_reg (s : MachineState) (b : Bool) (r : Reg) :
    (leafSelect s b).getReg r = s.getReg r := by
  cases b <;> unfold leafSelect <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    split <;> cases r <;> rfl

private theorem leafSelect_mem (s : MachineState) (b : Bool)
    (sig : Nat) (hs : regNat s .x20 sig) (a : Word) :
    (leafSelect s b).getMem a =
      if s.getReg .x28 = s.getReg .x22 then
        if a = BitVec.ofNat 64 (sig + 8) then (if b then s.getReg .x17 else s.getReg .x15)
        else if a = BitVec.ofNat 64 sig then (if b then s.getReg .x16 else s.getReg .x14)
        else s.getMem a
      else s.getMem a := by
  have ha : s.getReg .x20 + 8#64 = BitVec.ofNat 64 (sig + 8) := by
    rw [hs]
    exact word_addNat _ _
  cases b <;> unfold leafSelect <;> simp only [Bool.false_eq_true, if_false, if_true] <;> split
  all_goals first
    | rfl
    | (simp only [forsLeaf0Save.res, forsLeaf1Save.res, Result.toState_getMem,
         memEval, Addr.eval, E.eval, Result.toState_getReg, forsLeaf0Branch.res,
         forsLeaf1Branch.res, RegFile.get, RegFile.init, BitVec.add_zero];
       rw [ha, hs])


private theorem leafSelect_steps (h : Hash) (s : MachineState) (b : Bool) (sig : Nat)
    (hp : s.pc = if b then 0x11a4#64 else 0x114c#64)
    (hs : regNat s .x20 sig) (hb : sig + 16 ≤ MEMORY_BYTES) (ha : sig % 8 = 0) :
    ∃ c, Segment h s (leafSelect s b) c ∧ c.Fits 3 3 0 0 := by
  obtain ⟨hv₀, hv₁⟩ := validNode hb ha
  have hplus : s.getReg .x20 + 8#64 = BitVec.ofNat 64 (sig + 8) := by
    rw [hs]
    exact word_addNat _ _
  cases b
  · have step := symRun_sound forsLeaf0Branch (signSlice_code (by decide) (by decide) (by decide)) s hp trivial
    let t := forsLeaf0Branch.res.toState s
    by_cases he : s.getReg .x28 = s.getReg .x22
    · have hpc : t.pc = 0x1150 := by
        change (if s.getReg .x28 != s.getReg .x22 then _ else _) = _
        rw [branch_ne, if_pos he]
        rfl
      have hob : forsLeaf0Save.res.obligs t := by
        simp only [Result.obligs, forsLeaf0Save.res, forsLeaf1Save.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
        change accessValid (s.getReg .x20 + 8#64) 8 = true ∧ accessValid (s.getReg .x20 + 0#64) 8 = true
        rw [BitVec.add_zero, hplus, hs]
        exact ⟨hv₁, hv₀⟩
      have hh := (Segment.ordinary h step).trans (Segment.ordinary h (blockSteps forsLeaf0Save hpc hob))
      exact ⟨_, by simpa only [leafSelect, Bool.false_eq_true, if_false, if_pos he] using hh,
        by decide⟩
    · exact ⟨_, by simpa only [leafSelect, Bool.false_eq_true, if_false, if_neg he] using Segment.ordinary h step,
        by decide⟩
  · have step := symRun_sound forsLeaf1Branch (signSlice_code (by decide) (by decide) (by decide)) s hp trivial
    let t := forsLeaf1Branch.res.toState s
    by_cases he : s.getReg .x28 = s.getReg .x22
    · have hpc : t.pc = 0x11a8 := by
        change (if s.getReg .x28 != s.getReg .x22 then _ else _) = _
        rw [branch_ne, if_pos he]
        rfl
      have hob : forsLeaf1Save.res.obligs t := by
        simp only [Result.obligs, forsLeaf0Save.res, forsLeaf1Save.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
        change accessValid (s.getReg .x20 + 8#64) 8 = true ∧ accessValid (s.getReg .x20 + 0#64) 8 = true
        rw [BitVec.add_zero, hplus, hs]
        exact ⟨hv₁, hv₀⟩
      have hh := (Segment.ordinary h step).trans (Segment.ordinary h (blockSteps forsLeaf1Save hpc hob))
      exact ⟨_, by simpa only [leafSelect, if_true, if_pos he] using hh, by decide⟩
    · exact ⟨_, by simpa only [leafSelect, if_true, if_neg he] using Segment.ordinary h step, by decide⟩

private def forsLeafHeader (k leaf : Word) : Word :=
  20#64 ||| (k <<< 8) ||| (leaf <<< 16)

private theorem forsLeafHeader_eq (k leaf : Nat) (hk : k < 8) (hl : leaf < 65536) :
    forsLeafHeader (BitVec.ofNat 64 k) (BitVec.ofNat 64 leaf) = w0ForsLeaf k leaf := by
  have hk' := word_toNat_of_lt k (by (try dsimp only [forestAddr, inNode] at *); omega)
  have hl' := word_toNat_of_lt leaf (by (try dsimp only [forestAddr, inNode] at *); omega)
  have h₁ := headerField_toNat 20#64 (BitVec.ofNat 64 k) 8 (by decide) (by rw [hk']; omega)
  have h₂ := headerField_toNat (20#64 ||| (BitVec.ofNat 64 k <<< 8))
    (BitVec.ofNat 64 leaf) 16 (by rw [h₁, hk']; change 20 + k * 256 < 65536; omega)
    (by rw [hl']; omega)
  apply BitVec.eq_of_toNat_eq
  rw [forsLeafHeader, h₂, h₁, hk', hl', w0ForsLeaf, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by (try dsimp only [forestAddr, inNode] at *); omega : k < 256), Nat.mod_eq_of_lt hl]
  change 20 + k * 256 + leaf * 65536 = (20 + 256 * k + 65536 * leaf) % 2^64
  omega

private def leafRequest (s : MachineState) (b : Bool) : MachineState :=
  if b then forsLeaf1Req.res.toState s else forsLeaf0Req.res.toState s

private theorem leafRequest_frame (s : MachineState) (b : Bool) :
    Frame s (leafRequest s b) forsScratch := by
  intro a ha hout
  cases b <;> simp only [leafRequest, Bool.false_eq_true, if_false, if_true] <;>
    apply Result.toState_getMem_frame <;> intro p hp
  all_goals
    simp only [forsLeaf0Req.res, forsLeaf1Req.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> apply word_neNat ha (by decide) <;> omega

private theorem leafRequest_segment (h : Hash) (s : MachineState) (b : Bool) (tree : Word)
    (k sig leaf : Nat) (secret : Node) (hk : k < 8) (hl : leaf < 65536)
    (hr : ForsTreeRegs s tree k sig) (hi : regNat s .x28 leaf)
    (hp : s.pc = if b then 0x11b0#64 else 0x1158#64)
    (ht : s.getMem 0x2008 = tree)
    (hs₀ : (if b then s.getReg .x16 else s.getReg .x14) = secret.1)
    (hs₁ : (if b then s.getReg .x17 else s.getReg .x15) = secret.2)
    (hz₀ : s.getMem 0x2020 = 0) (hz₁ : s.getMem 0x2028 = 0)
    (hz₂ : s.getMem 0x2030 = 0) (hz₃ : s.getMem 0x2038 = 0) :
    let a := leafRequest s b
    Segment h s (writeHash a (h (reqForsLeaf k leaf tree secret))) ⟨12, 141, 1, 1⟩ := by
  dsimp only
  have hh (i : Fin 8) : MemWord (leafRequest s b) (0x2000 + 8 * i.val)
      (![forsLeafHeader (s.getReg .x19) (s.getReg .x28), s.getMem 0x2008,
        (if b then s.getReg .x16 else s.getReg .x14),
        (if b then s.getReg .x17 else s.getReg .x15),
        s.getMem 0x2020, s.getMem 0x2028, s.getMem 0x2030, s.getMem 0x2038] i) := by
    cases b <;> fin_cases i <;> rfl
  have words (i : Fin 8) := hh i
  simp only [hr.x19, hi, forsLeafHeader_eq _ _ hk hl, ht, hs₀, hs₁, hz₀, hz₁, hz₂, hz₃] at words
  have hargs : hashArgumentsValid (leafRequest s b) = true := by
    cases b <;> exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64)
      (by decide) (by decide)
  have hinput : hashInput (leafRequest s b) = reqForsLeaf k leaf tree secret := by
    have h₁₀ : (leafRequest s b).getReg .x10 = BitVec.ofNat 64 0x2000 := by cases b <;> rfl
    have h₁₁ : (leafRequest s b).getReg .x11 = 64 := by cases b <;> rfl
    exact hashInput_one (a := 0x2000) h₁₀ h₁₁ (by decide) (by decide) _ words
  cases b
  · have step := hashBasesSteps forsLeaf0Req hp hr.x8 hr.x9 trivial
    exact (Segment.ordinary h step).trans
      (Segment.hash h (blocks_ecall forsLeaf0Req s trivial rfl) hr.x5 hargs hinput)
  · have step := hashBasesSteps forsLeaf1Req hp hr.x8 hr.x9 trivial
    exact (Segment.ordinary h step).trans
      (Segment.hash h (blocks_ecall forsLeaf1Req s trivial rfl) hr.x5 hargs hinput)

private def leafStore (s : MachineState) (b : Bool) : MachineState :=
  if b then forsLeaf1Store.res.toState s else forsLeaf0Store.res.toState s

private theorem leafStore_frame (s : MachineState) (b : Bool) (i : Nat)
    (hi : regNat s .x28 i) (ha : b = true → regNat s .x29 (forestAddr (i - 1)))
    (hi₁ : b = true → 0 < i)
    (a : Word) :
    (leafStore s b).getMem a =
      if a = BitVec.ofNat 64 (forestAddr i + 8) then s.getMem 0x2208
      else if a = BitVec.ofNat 64 (forestAddr i) then s.getMem 0x2200
      else s.getMem a := by
  cases b
  · have hb : (s.getReg .x28 <<< (4 : Nat)) + 0x20000#64 =
        BitVec.ofNat 64 (forestAddr i) := by simpa only [hi] using fors_addr i
    have hc : (s.getReg .x28 <<< (4 : Nat)) + 0x20008#64 =
        BitVec.ofNat 64 (forestAddr i + 8) := by
      change _ + (0x20000#64 + BitVec.ofNat 64 8) = _
      rw [← BitVec.add_assoc, hb, word_addNat]
    simp only [leafStore, Bool.false_eq_true, if_false, Result.toState_getMem,
      forsLeaf0Store.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero,
      show (4#64).toNat % 64 = 4 by decide, hb, hc]
    rfl

  · change (if a = s.getReg .x29 + BitVec.ofNat 64 24 then _
      else if a = s.getReg .x29 + BitVec.ofNat 64 16 then _ else _) = _
    rw [ha rfl, word_addNat (forestAddr (i - 1)) 24, word_addNat (forestAddr (i - 1)) 16]
    have := hi₁ rfl
    have h₀ : forestAddr (i - 1) + 16 = forestAddr i := by (try dsimp only [forestAddr, inNode] at *); omega
    have h₁ : forestAddr (i - 1) + 24 = forestAddr i + 8 := by (try dsimp only [forestAddr, inNode] at *); omega
    rw [h₀, h₁]
    rfl

private theorem leafStore_segment (h : Hash) (s : MachineState) (b : Bool)
    (tree : Word) (k sig i p : Nat) (hr : ForsTreeRegs s tree k sig)
    (hp : s.pc = if b then 0x11e0#64 else 0x1188#64)
    (hi : regNat s .x28 i) (ip : i = 2 * p + if b then 1 else 0) (_hpair : regNat s .x23 p)
    (hb : p < 32768) (ha : b = true → regNat s .x29 (forestAddr (2 * p))) :
    Segment h s (leafStore s b) ⟨7, 7, 0, 0⟩ := by
  have v₀ : accessValid (BitVec.ofNat 64 (forestAddr i)) 8 = true :=
    word_access (by unfold MEMORY_BYTES; cases b <;> simp_all [forestAddr] <;> omega) (by (try dsimp only [forestAddr, inNode] at *); omega)
  have v₁ : accessValid (BitVec.ofNat 64 (forestAddr i + 8)) 8 = true :=
    word_access (by unfold MEMORY_BYTES; cases b <;> simp_all [forestAddr] <;> omega) (by (try dsimp only [forestAddr, inNode] at *); omega)
  have hn : (0x2208 : Word) ≠ BitVec.ofNat 64 (forestAddr i) :=
    word_neNat (by decide) (by cases b <;> simp_all [forestAddr] <;> omega) (by (try dsimp only [forestAddr, inNode] at *); omega)
  cases b
  · have hob : forsLeaf0Store.res.obligs s := by
      have hbase : (s.getReg .x28 <<< (4 : Nat)) + 0x20000#64 =
          BitVec.ofNat 64 (forestAddr i) := by simpa only [hi] using fors_addr i
      have hend : (s.getReg .x28 <<< (4 : Nat)) + 0x20008#64 =
          BitVec.ofNat 64 (forestAddr i + 8) := by
        change _ + (0x20000#64 + BitVec.ofNat 64 8) = _
        rw [← BitVec.add_assoc, hbase, word_addNat]
      simp only [Result.obligs, forsLeaf0Store.res, Oblig.all, Oblig.holds, Addr.eval,
        E.eval, BinOp.eval, BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hbase, hend]
      exact ⟨v₁, hn, v₀⟩
    have step := (pathRun_sound {noAlias := true} Images.signImage 0x11a4 s _ _ _ _ forsLeaf0Store
      ((Oblig.all_iff s _).mp hob)).1
    change s.pc = 0x1188 at hp
    rw [forsTreeBase_toState s _ hr.x8 hr.x9 hr.x25, ← hp, SignCommon.setPC_self] at step
    exact Segment.ordinary h step
  · have hob : forsLeaf1Store.res.obligs s := by
      change accessValid (s.getReg .x29 + BitVec.ofNat 64 24) 8 = true ∧
        (0x2208 : Word) ≠ s.getReg .x29 + BitVec.ofNat 64 16 ∧ accessValid (s.getReg .x29 + BitVec.ofNat 64 16) 8 = true
      rw [ha rfl, word_addNat (forestAddr (2 * p)) 24, word_addNat (forestAddr (2 * p)) 16]
      have h₀ : forestAddr (2 * p) + 16 = forestAddr i := by simp at ip; dsimp only [forestAddr]; omega
      have h₁ : forestAddr (2 * p) + 24 = forestAddr i + 8 := by simp at ip; dsimp only [forestAddr]; omega
      rw [h₀, h₁]
      exact ⟨v₁, hn, v₀⟩
    change s.pc = 0x11e0 at hp
    exact Segment.ordinary h (signBlockSteps forsLeaf1Store
      (signSlice_code (by decide) (by decide) (by decide))
      (by rw [forsTreeBase_toState s _ hr.x8 hr.x9 hr.x25, ← hp, SignCommon.setPC_self]) hob)

private def leafHalfState (h : Hash) (s : MachineState) (b : Bool)
    (tree : Word) (k i : Nat) (secret : Node) : MachineState :=
  leafStore (writeHash (leafRequest (leafSelect s b) b) (h (reqForsLeaf k i tree secret))) b

private theorem leafHalfState_mem (h : Hash) (s : MachineState) (b : Bool) (tree : Word)
    (k sig i target : Nat) (secret : Node) (hs : regNat s .x20 sig)
    (hi : regNat s .x28 i) (ht : regNat s .x22 target)
    (is : i < 65536) (ts : target < 65536) (hsBound : sig + 16 ≤ 0x2000)
    (hv₀ : (if b then s.getReg .x16 else s.getReg .x14) = secret.1)
    (hv₁ : (if b then s.getReg .x17 else s.getReg .x15) = secret.2)
    (ha : b = true → regNat s .x29 (forestAddr (i - 1))) (hi₁ : b = true → 0 < i) :
    let t := leafHalfState h s b tree k i secret
    MemNode t (forestAddr i) (loNode (h (reqForsLeaf k i tree secret))) ∧
    (i = target → MemNode t sig secret) ∧
    Frame s t (fun a => forsScratch a ∨ inNode (forestAddr i) a ∨ (i = target ∧ inNode sig a)) := by
  dsimp only
  let a := leafSelect s b
  let q := leafRequest a b
  let ans := h (reqForsLeaf k i tree secret)
  let r := writeHash q ans
  let t := leafHalfState h s b tree k i secret
  have hreg : r.getReg .x28 = s.getReg .x28 := by
    change q.getReg .x28 = _
    cases b
    · exact leafSelect_reg s false .x28
    · exact leafSelect_reg s true .x28
  have h29 : b = true → r.getReg .x29 = s.getReg .x29 := by
    intro he
    subst b
    exact leafSelect_reg s true .x29
  have hd : q.getReg .x12 = 0x2200 := by cases b <;> rfl
  have hw (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (forestAddr i + 8) then r.getMem 0x2208
      else if addr = BitVec.ofNat 64 (forestAddr i) then r.getMem 0x2200
      else r.getMem addr :=
    leafStore_frame r b i (hreg.trans hi) (fun hb => (h29 hb).trans (ha hb)) hi₁ addr
  have hf := (leafRequest_frame a b).trans (hashFrame q ans hd)
  have ha₀ : forestAddr i < 2 ^ 64 := by (try dsimp only [forestAddr, inNode] at *); omega
  have ha₁ : forestAddr i + 8 < 2 ^ 64 := by (try dsimp only [forestAddr, inNode] at *); omega
  have hre : s.getReg .x28 = s.getReg .x22 ↔ i = target := by
    rw [hi, ht]
    exact ⟨fun he => by
      simpa only [word_toNat_of_lt _ (by (try dsimp only [forestAddr, inNode] at *); omega : i < 2^64),
        word_toNat_of_lt _ (by (try dsimp only [forestAddr, inNode] at *); omega : target < 2^64)] using congrArg BitVec.toNat he,
      fun he => congrArg (BitVec.ofNat 64) he⟩
  have before (addr : Nat) (haddr : addr < 2 ^ 64) (hscratch : ¬ forsScratch addr) :
      r.getMem (BitVec.ofNat 64 addr) = a.getMem (BitVec.ofNat 64 addr) :=
    hf addr haddr hscratch
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold MemWord
    change t.getMem _ = _
    rw [hw, if_neg (word_neNat ha₀ ha₁ (by (try dsimp only [forestAddr, inNode] at *); omega)), if_pos rfl]
    change r.getMem _ = _
    rw [show r.getMem 0x2200 = ans.extractLsb' 0 64 by rw [writeHash_getMem, hd]; rfl]
    rfl
  · unfold MemWord
    change t.getMem _ = _
    rw [hw, if_pos rfl]
    change r.getMem _ = _
    rw [show r.getMem 0x2208 = ans.extractLsb' 64 64 by rw [writeHash_getMem, hd]; rfl]
    rfl
  · intro he
    have hsl : sig < 2 ^ 64 := by (try dsimp only [forestAddr, inNode] at *); omega
    have hsh : sig + 8 < 2 ^ 64 := by (try dsimp only [forestAddr, inNode] at *); omega
    constructor
    · change t.getMem (BitVec.ofNat 64 sig) = _
      rw [hw, if_neg (word_neNat hsl ha₁ (by (try dsimp only [forestAddr, inNode] at *); omega)), if_neg (word_neNat hsl ha₀ (by (try dsimp only [forestAddr, inNode] at *); omega)),
        before _ hsl (by (try dsimp only [forestAddr, inNode] at *); omega), leafSelect_mem s b sig hs, if_pos (hre.mpr he),
        if_neg (word_neNat hsl hsh (by (try dsimp only [forestAddr, inNode] at *); omega)), if_pos rfl, hv₀]
    · change t.getMem (BitVec.ofNat 64 (sig + 8)) = _
      rw [hw, if_neg (word_neNat hsh ha₁ (by (try dsimp only [forestAddr, inNode] at *); omega)), if_neg (word_neNat hsh ha₀ (by (try dsimp only [forestAddr, inNode] at *); omega)),
        before _ hsh (by (try dsimp only [forestAddr, inNode] at *); omega), leafSelect_mem s b sig hs, if_pos (hre.mpr he), if_pos rfl, hv₁]
  · intro addr ha' hout
    have ht₀ : addr ≠ forestAddr i := by (try dsimp only [forestAddr, inNode] at *); omega
    have ht₁ : addr ≠ forestAddr i + 8 := by (try dsimp only [forestAddr, inNode] at *); omega
    change t.getMem _ = _
    rw [hw, if_neg (word_neNat ha' ha₁ ht₁), if_neg (word_neNat ha' ha₀ ht₀),
      before _ ha' (by tauto), leafSelect_mem s b sig hs]
    split
    · rename_i he
      have := hre.mp he
      have hsig₀ : addr ≠ sig := by (try dsimp only [forestAddr, inNode] at *); omega
      have hsig₁ : addr ≠ sig + 8 := by (try dsimp only [forestAddr, inNode] at *); omega
      rw [if_neg (word_neNat ha' (by (try dsimp only [forestAddr, inNode] at *); omega) hsig₁), if_neg (word_neNat ha' (by (try dsimp only [forestAddr, inNode] at *); omega) hsig₀)]
    · rfl

private structure ForsPairData (s : MachineState) (tree : Word) (target : Nat) (seed : Node) : Prop where
  targetReg : regNat s .x22 target
  seedLo : s.getReg .x26 = seed.1
  seedHi : s.getReg .x27 = seed.2
  treeWord : s.getMem 0x2008 = tree
  zero0 : s.getMem 0x2020 = 0
  zero1 : s.getMem 0x2028 = 0
  zero2 : s.getMem 0x2030 = 0
  zero3 : s.getMem 0x2038 = 0

private theorem leafHalfState_segment (h : Hash) (s : MachineState) (b : Bool)
    (tree : Word) (k sig p target : Nat) (seed secret : Node)
    (hr : ForsTreeRegs s tree k sig) (hd : ForsPairData s tree target seed)
    (hp : s.pc = if b then 0x11a4#64 else 0x114c#64)
    (hpair : regNat s .x23 p) (hpb : p < 32768) (hk : k < 8)
    (hs : sig + 16 ≤ 0x2000) (halign : sig % 8 = 0)
    (ha : b = true → regNat s .x29 (forestAddr (2 * p)))
    (hs₀ : (if b then s.getReg .x16 else s.getReg .x14) = secret.1)
    (hs₁ : (if b then s.getReg .x17 else s.getReg .x15) = secret.2)
    (hi : regNat s .x28 (2 * p + if b then 1 else 0)) :
    let i := 2 * p + if b then 1 else 0
    ∃ c, Segment h s (leafHalfState h s b tree k i secret) c ∧ c.Fits 22 151 1 1 := by
  dsimp only
  let i := 2 * p + if b then 1 else 0
  let a := leafSelect s b
  let q := leafRequest a b
  let ans := h (reqForsLeaf k i tree secret)
  let r := writeHash q ans
  have hib : i < 65536 := by cases b <;> simp [i] <;> omega
  have f (addr : Nat) (haddr : 0x2000 ≤ addr) (hend : addr < 0x2040) :
      a.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
    rw [leafSelect_mem s b sig hr.x20]
    split
    · rw [if_neg (word_neNat (by (try dsimp only [forestAddr, inNode] at *); omega) (by (try dsimp only [forestAddr, inNode] at *); omega) (by (try dsimp only [forestAddr, inNode] at *); omega)),
        if_neg (word_neNat (by (try dsimp only [forestAddr, inNode] at *); omega) (by (try dsimp only [forestAddr, inNode] at *); omega) (by (try dsimp only [forestAddr, inNode] at *); omega))]
    · rfl
  have hregs : ForsTreeRegs a tree k sig :=
    ⟨(leafSelect_reg s b .x5).trans hr.x5, (leafSelect_reg s b .x8).trans hr.x8,
      (leafSelect_reg s b .x9).trans hr.x9, (leafSelect_reg s b .x18).trans hr.x18,
      (leafSelect_reg s b .x19).trans hr.x19, (leafSelect_reg s b .x20).trans hr.x20,
      (leafSelect_reg s b .x25).trans hr.x25⟩
  have hidx : regNat a .x28 i := (leafSelect_reg s b .x28).trans hi
  have h₀ : (if b then a.getReg .x16 else a.getReg .x14) = secret.1 := by
    simpa only [a, leafSelect_reg] using hs₀
  have h₁ : (if b then a.getReg .x17 else a.getReg .x15) = secret.2 := by
    simpa only [a, leafSelect_reg] using hs₁
  obtain ⟨c, hstep, hc⟩ := leafSelect_steps h s b sig hp hr.x20 (by unfold MEMORY_BYTES; omega) halign
  have hreq : Segment h a r ⟨12, 141, 1, 1⟩ :=
    leafRequest_segment h a b tree k sig i secret hk hib hregs hidx (leafSelect_pc s b)
      ((f _ (by decide) (by decide)).trans hd.treeWord) h₀ h₁
      ((f _ (by decide) (by decide)).trans hd.zero0)
      ((f _ (by decide) (by decide)).trans hd.zero1)
      ((f _ (by decide) (by decide)).trans hd.zero2)
      ((f _ (by decide) (by decide)).trans hd.zero3)
  have hR : ForsTreeRegs r tree k sig := by
    cases b <;> exact ⟨hregs.x5, rfl, rfl, hregs.x18, hregs.x19, hregs.x20, hregs.x25⟩
  have hri : regNat r .x28 i := by cases b <;> exact hidx
  have hrp : regNat r .x23 p := by cases b <;> exact (leafSelect_reg s _ .x23).trans hpair
  have hpc : r.pc = if b then 0x11e0#64 else 0x1188#64 := by cases b <;> rfl
  have hr29 : b = true → regNat r .x29 (forestAddr (2 * p)) := by
    intro he
    subst b
    exact (leafSelect_reg s true .x29).trans (ha rfl)
  have hstore : Segment h r (leafHalfState h s b tree k i secret) ⟨7, 7, 0, 0⟩ :=
    leafStore_segment h r b tree k sig i p hR hpc hri rfl hrp hpb hr29
  exact ⟨_, (hstep.trans hreq).trans hstore, (hc.add (by decide : (⟨12, 141, 1, 1⟩ : Cost).Fits 12 141 1 1)).add
    (by decide : (⟨7, 7, 0, 0⟩ : Cost).Fits 7 7 0 0)⟩

private theorem leafHalfState_regs (h : Hash) (s : MachineState) (b : Bool)
    (tree : Word) (k sig i target : Nat) (seed secret : Node)
    (hr : ForsTreeRegs s tree k sig) (hd : ForsPairData s tree target seed)
    (hi : regNat s .x28 i) (hib : i < 65536) (hs : sig + 16 ≤ 0x2000)
    (h29 : b = true → regNat s .x29 (forestAddr (i - 1))) (hi₁ : b = true → 0 < i)
    (p : Nat) (hp : regNat s .x23 p) :
    let t := leafHalfState h s b tree k i secret
    ForsTreeRegs t tree k sig ∧ ForsPairData t tree target seed ∧
    (t.getReg .x16, t.getReg .x17) = (s.getReg .x16, s.getReg .x17) ∧
    (if b then regNat t .x23 (p + 1)
      else t.pc = 0x11a4 ∧ t.getReg .x23 = s.getReg .x23 ∧
        regNat t .x28 (i + 1) ∧ regNat t .x29 (forestAddr i)) := by
  dsimp only
  have h₀ : regNat (leafSelect s false) .x28 i := (leafSelect_reg s false .x28).trans hi
  let a := leafSelect s b
  let q := leafRequest a b
  let r := writeHash q (h (reqForsLeaf k i tree secret))
  let t := leafHalfState h s b tree k i secret
  have hdq : q.getReg .x12 = 0x2200 := by cases b <;> rfl
  have hr28 : regNat r .x28 i := by cases b <;> exact (leafSelect_reg s _ .x28).trans hi
  have hr29 : b = true → regNat r .x29 (forestAddr (i - 1)) := by
    intro he
    subst b
    exact (leafSelect_reg s true .x29).trans (h29 rfl)
  have wf (addr : Nat) (ha : 0x2008 ≤ addr) (hb : addr ≤ 0x2038)
      (hx₁ : addr ≠ 0x2010) (hx₂ : addr ≠ 0x2018) :
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
    have hw := leafStore_frame r b i hr28 hr29 hi₁ (BitVec.ofNat 64 addr)
    change t.getMem _ = _ at hw
    rw [hw, if_neg (word_neNat (by omega) (by dsimp only [forestAddr]; omega)
      (by dsimp only [forestAddr]; omega)),
      if_neg (word_neNat (by omega) (by dsimp only [forestAddr]; omega)
        (by dsimp only [forestAddr]; omega))]
    change (writeHash q _).getMem _ = _
    rw [writeHash_getMem, hdq]
    change (if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2218 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2210 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2208 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2200 then _ else _) = _
    have far (j : Nat) (hj : 0x2200 ≤ j ∧ j ≤ 0x2218) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 j := word_neNat (by omega) (by omega) (by omega)
    rw [if_neg (far 0x2218 (by decide)), if_neg (far 0x2210 (by decide)),
      if_neg (far 0x2208 (by decide)), if_neg (far 0x2200 (by decide))]
    have hq : q.getMem (BitVec.ofNat 64 addr) = a.getMem (BitVec.ofNat 64 addr) := by
      cases b
      all_goals
        change (if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2018 then _ else
          if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2010 then _ else
          if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2000 then _ else _) = _
        rw [if_neg (word_neNat (by omega) (by decide) hx₂),
          if_neg (word_neNat (by omega) (by decide) hx₁),
          if_neg (word_neNat (by omega) (by decide) (by omega))]
        rfl
    rw [hq]
    change (leafSelect s b).getMem _ = _
    rw [leafSelect_mem s b sig hr.x20]
    split
    · rw [if_neg (word_neNat (by omega) (by omega) (by omega)),
        if_neg (word_neNat (by omega) (by omega) (by omega))]
    · rfl
  have hTree := (wf 0x2008 (by decide) (by decide) (by decide) (by decide)).trans hd.treeWord
  have hZero₀ := (wf 0x2020 (by decide) (by decide) (by decide) (by decide)).trans hd.zero0
  have hZero₁ := (wf 0x2028 (by decide) (by decide) (by decide) (by decide)).trans hd.zero1
  have hZero₂ := (wf 0x2030 (by decide) (by decide) (by decide) (by decide)).trans hd.zero2
  have hZero₃ := (wf 0x2038 (by decide) (by decide) (by decide) (by decide)).trans hd.zero3
  have stay (reg : Reg) (hreg : reg = .x5 ∨ reg = .x18 ∨ reg = .x19 ∨ reg = .x20 ∨
      reg = .x22 ∨ reg = .x26 ∨ reg = .x27 ∨ reg = .x16 ∨ reg = .x17) :
      t.getReg reg = s.getReg reg := by
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases b
      · exact leafSelect_reg s false .x5
      · exact leafSelect_reg s true .x5
    · cases b
      · exact leafSelect_reg s false .x18
      · exact leafSelect_reg s true .x18
    · cases b
      · exact leafSelect_reg s false .x19
      · exact leafSelect_reg s true .x19
    · cases b
      · exact leafSelect_reg s false .x20
      · exact leafSelect_reg s true .x20
    · cases b
      · exact leafSelect_reg s false .x22
      · exact leafSelect_reg s true .x22
    · cases b
      · exact leafSelect_reg s false .x26
      · exact leafSelect_reg s true .x26
    · cases b
      · exact leafSelect_reg s false .x27
      · exact leafSelect_reg s true .x27
    · cases b
      · exact leafSelect_reg s false .x16
      · exact leafSelect_reg s true .x16
    · cases b
      · exact leafSelect_reg s false .x17
      · exact leafSelect_reg s true .x17
  have hx8 : t.getReg .x8 = 0x2000 := by cases b <;> rfl
  have hx9 : t.getReg .x9 = 0x2200 := by cases b <;> rfl
  have hx25 : t.getReg .x25 = 0x20000 := by cases b <;> rfl
  refine ⟨⟨(stay .x5 (by decide)).trans hr.x5, hx8, hx9, (stay .x18 (by decide)).trans hr.x18,
    (stay .x19 (by decide)).trans hr.x19, (stay .x20 (by decide)).trans hr.x20, hx25⟩,
    ⟨(stay .x22 (by decide)).trans hd.targetReg, (stay .x26 (by decide)).trans hd.seedLo,
      (stay .x27 (by decide)).trans hd.seedHi, hTree, hZero₀, hZero₁, hZero₂, hZero₃⟩,
    Prod.ext (stay .x16 (by decide)) (stay .x17 (by decide)), ?_⟩
  cases b
  · refine ⟨rfl, leafSelect_reg s false .x23, ?_, ?_⟩
    · change (leafSelect s false).getReg .x28 + BitVec.ofNat 64 1 = _
      rw [h₀, word_addNat]
    · change ((leafSelect s false).getReg .x28 <<< (4 : Nat)) + 0x20000#64 = _
      rw [h₀, fors_addr]
  · change (leafSelect s true).getReg .x23 + BitVec.ofNat 64 1 = _
    rw [leafSelect_reg, hp, word_addNat]


private def pairLoadState (h : Hash) (s : MachineState) (tree : Word)
    (k p : Nat) (seed : Node) : MachineState :=
  forsPairLoad.res.toState
    (writeHash (forsPairRequest.res.toState s) (h (reqPrfSecret 1 k p tree seed)))

private theorem pairLoad (h : Hash) (s : MachineState) (tree : Word)
    (k sig p target : Nat) (seed : Node) (hk : k < 8) (hp : p < 32768)
    (hr : ForsTreeRegs s tree k sig) (hd : ForsPairData s tree target seed)
    (hpc : s.pc = 0x1108) (hpair : regNat s .x23 p) :
    let t := pairLoadState h s tree k p seed
    let out := h (reqPrfSecret 1 k p tree seed)
    Segment h s t ⟨17, 146, 1, 1⟩ ∧ ForsTreeRegs t tree k sig ∧
    ForsPairData t tree target seed ∧ regNat t .x23 p ∧ regNat t .x28 (2 * p) ∧ t.pc = 0x114c ∧
    (t.getReg .x14, t.getReg .x15) = loNode out ∧
    (t.getReg .x16, t.getReg .x17) = hiNode out ∧
    t.getReg .x21 = s.getReg .x21 ∧ Frame s t forsScratch := by
  dsimp only
  let a := forsPairRequest.res.toState s
  let ans := h (reqPrfSecret 1 k p tree seed)
  let r := writeHash a ans
  let t := pairLoadState h s tree k p seed
  have hkn : (s.getReg .x19).toNat = k := by rw [hr.x19, word_toNat_of_lt _ (by omega)]
  have hpn : (s.getReg .x23).toNat = p := by rw [hpair, word_toNat_of_lt _ (by omega)]
  have hs := forsPairRequest_hash h s tree seed hr.x5
    (by change (s.getReg .x19).toNat < 256; omega)
    (by change (s.getReg .x23).toNat < 32768; omega)
    hd.treeWord hd.seedLo hd.seedHi hd.zero0 hd.zero1 hd.zero2 hd.zero3
  dsimp only at hs
  rw [hkn, hpn] at hs
  have hm := (pairRequestFrame s).trans (hashFrame a ans rfl)
  have hlo : r.getMem 0x2200 = (loNode ans).1 ∧ r.getMem 0x2208 = (loNode ans).2 := by
    constructor <;> (change (writeHash a ans).getMem _ = _; rw [writeHash_getMem,
      show a.getReg .x12 = 0x2200 by rfl]; rfl)
  have hhi : r.getMem 0x2210 = (hiNode ans).1 ∧ r.getMem 0x2218 = (hiNode ans).2 := by
    constructor <;> (change (writeHash a ans).getMem _ = _; rw [writeHash_getMem,
      show a.getReg .x12 = 0x2200 by rfl]; rfl)
  refine ⟨((Segment.ordinary h (forsPairRequest_steps hpc hr.x8 hr.x9)).trans hs).trans
    (Segment.ordinary h (hashBasesSteps forsPairLoad (by rfl) (by rfl) (by rfl) trivial)),
    ⟨hr.x5, rfl, rfl, hr.x18, hr.x19, hr.x20, hr.x25⟩,
    ⟨hd.targetReg, hd.seedLo, hd.seedHi, hd.treeWord, hd.zero0, hd.zero1, hd.zero2, hd.zero3⟩,
    hpair, ?_, rfl, Prod.ext hlo.1 hlo.2, Prod.ext hhi.1 hhi.2, rfl, hm⟩
  change s.getReg .x23 <<< (1 : Nat) = _
  rw [hpair, word_shiftNat, Nat.mul_comm]
  rfl

private theorem halfRootPtr (h : Hash) (s : MachineState) (b : Bool)
    (tree : Word) (k i : Nat) (secret : Node) :
    (leafHalfState h s b tree k i secret).getReg .x21 = s.getReg .x21 := by
  cases b
  · exact leafSelect_reg s false .x21
  · exact leafSelect_reg s true .x21

private theorem halfLastPc (h : Hash) (s : MachineState)
    (tree : Word) (k i p : Nat) (secret : Node) (hp : regNat s .x23 p) (hb : p < 32768) :
    (leafHalfState h s true tree k i secret).pc =
      if p + 1 < 32768 then 0x1108#64 else 0x11fc#64 := by
  change (if BitVec.ult ((leafSelect s true).getReg .x23 + BitVec.ofNat 64 1) 32768#64 then
    E.eval _ (.c 0x1108) else E.eval _ (.c 0x11fc)) = _
  rw [leafSelect_reg, hp, word_addNat]
  simp only [BitVec.ult_iff_lt, E.eval, word_ltNat (by omega : p + 1 < 2 ^ 64) (by decide : 32768 < 2 ^ 64)]
  split <;> rfl

private theorem forsPair (h : Hash) (sk : SecretKey) (s : MachineState) (tree : Word)
    (k : Fin 8) (sig p target : Nat) (hp : p < 32768) (ht : target < 65536)
    (hs : sig + 16 ≤ 0x2000) (ha : sig % 8 = 0)
    (hr : ForsTreeRegs s tree k.val sig) (hd : ForsPairData s tree target (Spec.skSeed sk))
    (hpc : s.pc = 0x1108) (hpair : regNat s .x23 p) :
    ∃ t c, Segment h s t c ∧ c.Fits 61 448 3 3 ∧ ForsTreeRegs t tree k.val sig ∧
      ForsPairData t tree target (Spec.skSeed sk) ∧ regNat t .x23 (p + 1) ∧
      t.pc = (if p + 1 < 32768 then 0x1108#64 else 0x11fc#64) ∧
      MemNode t (forestAddr (2*p)) (Spec.forsLeafPkF h sk tree k (2*p)) ∧
      MemNode t (forestAddr (2*p+1)) (Spec.forsLeafPkF h sk tree k (2*p+1)) ∧
      (target / 2 = p → MemNode t sig (Spec.forsSecretF h sk tree k target)) ∧
      t.getReg .x21 = s.getReg .x21 ∧
      Frame s t (fun addr => forsScratch addr ∨
        inNode (forestAddr (2*p)) addr ∨ inNode (forestAddr (2*p+1)) addr ∨
        (target / 2 = p ∧ inNode sig addr)) := by
  let seed := Spec.skSeed sk
  let a := pairLoadState h s tree k.val p seed
  let ans := h (reqPrfSecret 1 k.val p tree seed)
  let b := leafHalfState h a false tree k.val (2*p) (loNode ans)
  let t := leafHalfState h b true tree k.val (2*p+1) (hiNode ans)
  obtain ⟨hsa, haR, haD, hap, hai, hapc, haLo, haHi, haPtr, haFrame⟩ :=
    pairLoad h s tree k.val sig p target seed k.isLt hp hr hd hpc hpair
  have lo₀ : a.getReg .x14 = (loNode ans).1 := congrArg Prod.fst haLo
  have lo₁ : a.getReg .x15 = (loNode ans).2 := congrArg Prod.snd haLo
  obtain ⟨c, hc, hcc⟩ := leafHalfState_segment h a false tree k.val sig p target seed (loNode ans)
    haR haD hapc hap hp k.isLt hs ha (fun hn => nomatch hn) lo₀ lo₁ hai
  obtain ⟨hbR, hbD, hbi, hbpc, hbp, hbj, hbbase⟩ := leafHalfState_regs h a false
    tree k.val sig (2*p) target seed (loNode ans) haR haD hai (by omega) hs
    (fun hn => nomatch hn) (fun hn => nomatch hn) p hap
  have hib : regNat b .x23 p := hbp.trans hap
  have hi₀ : b.getReg .x16 = (hiNode ans).1 := congrArg Prod.fst (hbi.trans haHi)
  have hi₁ : b.getReg .x17 = (hiNode ans).2 := congrArg Prod.snd (hbi.trans haHi)
  obtain ⟨d, hsd, hdd⟩ := leafHalfState_segment h b true tree k.val sig p target seed (hiNode ans)
    hbR hbD hbpc hib hp k.isLt hs ha (fun _ => hbbase) hi₀ hi₁ hbj
  have hone : 2*p+1-1 = 2*p := by omega
  have hbase : regNat b .x29 (forestAddr (2*p+1-1)) := by rw [hone]; exact hbbase
  obtain ⟨htR, htD, _, htp⟩ := leafHalfState_regs h b true tree k.val sig (2*p+1) target seed
    (hiNode ans) hbR hbD hbj (by omega) hs (fun _ => hbase) (by omega) p hib
  obtain ⟨hbLeaf, hbSecret, hbF⟩ := leafHalfState_mem h a false tree k.val sig (2*p) target
    (loNode ans) haR.x20 hai haD.targetReg (by omega) ht hs lo₀ lo₁ (fun hn => nomatch hn) (fun hn => nomatch hn)
  obtain ⟨htLeaf, htSecret, htF⟩ := leafHalfState_mem h b true tree k.val sig (2*p+1) target
    (hiNode ans) hbR.x20 hbj hbD.targetReg (by omega) ht hs hi₀ hi₁ (fun _ => hbase) (by omega)
  have heven : Spec.forsSecretF h sk tree k (2*p) = loNode ans := by
    unfold Spec.forsSecretF
    rw [show (2*p)/2 = p by omega, if_pos (by omega)]
  have hodd : Spec.forsSecretF h sk tree k (2*p+1) = hiNode ans := by
    unfold Spec.forsSecretF
    rw [show (2*p+1)/2 = p by omega, if_neg (by omega)]
  have hframe (addr : Nat) (hb : inNode (forestAddr (2*p)) addr) :
      ¬ (forsScratch addr ∨ inNode (forestAddr (2*p+1)) addr ∨ (2*p+1 = target ∧ inNode sig addr)) := by
    dsimp only [forsScratch, inNode, forestAddr] at *
    omega
  refine ⟨t, _, (hsa.trans hc).trans hsd,
    ((by decide : (⟨17, 146, 1, 1⟩ : Cost).Fits 17 146 1 1).add hcc).add hdd,
    htR, htD, htp, halfLastPc h b tree k.val (2*p+1) p (hiNode ans) hib hp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Spec.forsLeafPkF, heven]
    exact htF.node (by dsimp only [forestAddr]; omega) (hframe _ (Or.inl rfl)) (hframe _ (Or.inr rfl)) hbLeaf
  · rw [Spec.forsLeafPkF, hodd]
    exact htLeaf
  · intro hm
    by_cases htar : target = 2*p
    · rw [htar, heven]
      exact htF.node (by omega) (by dsimp only [forsScratch, inNode, forestAddr]; omega)
        (by dsimp only [forsScratch, inNode, forestAddr]; omega) (hbSecret htar.symm)
    · have htar' : target = 2*p+1 := by omega
      rw [htar', hodd]
      exact htSecret htar'.symm
  · exact (halfRootPtr h b true tree k.val (2*p+1) (hiNode ans)).trans
      ((halfRootPtr h a false tree k.val (2*p) (loNode ans)).trans haPtr)
  · apply (haFrame.weaken (fun _ hw => Or.inl hw)).trans
    apply (hbF.weaken ?_).trans (htF.weaken ?_)
    all_goals intro addr hw; dsimp only [forsScratch, inNode, forestAddr] at *; omega

private structure ForsPairs (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 8)
    (sig target : Nat) (start : MachineState) (p : Nat) (s : MachineState) : Prop where
  regs : ForsTreeRegs s tree k.val sig
  data : ForsPairData s tree target (Spec.skSeed sk)
  pair : regNat s .x23 p
  pc : s.pc = if p < 32768 then 0x1108#64 else 0x11fc#64
  leaves : ∀ i < 2*p, MemNode s (forestAddr i) (Spec.forsLeafPkF h sk tree k i)
  secret : target / 2 < p → MemNode s sig (Spec.forsSecretF h sk tree k target)
  rootPtr : s.getReg .x21 = start.getReg .x21
  frame : Frame start s (fun a => forsScratch a ∨ (0x20000 ≤ a ∧ a < 0x122800) ∨ inNode sig a)

private theorem forsPairs (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 8) (sig target : Nat)
    (s : MachineState) (ht : target < 65536) (hs : sig + 16 ≤ 0x2000) (ha : sig % 8 = 0)
    (hr : ForsTreeRegs s tree k.val sig) (hd : ForsPairData s tree target (Spec.skSeed sk))
    (hpc : s.pc = 0x1108) (hpair : regNat s .x23 0) :
    ∃ t c, Segment h s t c ∧ c.Fits (61*32768) (448*32768) (3*32768) (3*32768) ∧
      ForsPairs h sk tree k sig target s 32768 t := by
  refine countedLoop h (ForsPairs h sk tree k sig target s) 61 448 3 3 ?_ s ?_
  · intro p a hp hA
    obtain ⟨t, c, ht, hc, hreg, hdata, hregp, hpc, he, ho, hsecret, hptr, hf⟩ :=
      forsPair h sk a tree k sig p target hp ht hs ha hA.regs hA.data
        (by have he := hA.pc; rw [if_pos hp] at he; exact he) hA.pair
    refine ⟨t, c, ht, hc, hreg, hdata, hregp, hpc, ?_, ?_, hptr.trans hA.rootPtr, ?_⟩
    · intro i hi
      by_cases heq : i = 2*p
      · simpa only [heq] using he
      by_cases heq' : i = 2*p+1
      · simpa only [heq'] using ho
      apply hf.node _ _ _ (hA.leaves i (by omega))
      all_goals (try dsimp only [forsScratch, inNode, forestAddr]); omega
    · intro htar
      by_cases hm : target / 2 = p
      · exact hsecret hm
      apply hf.node _ _ _ (hA.secret (by omega))
      all_goals (try dsimp only [forsScratch, inNode, forestAddr]); omega
    · exact hA.frame.trans (hf.weaken (by intro a hw; dsimp only [forsScratch, inNode, forestAddr] at *; omega))
  · exact ⟨hr, hd, hpair, hpc, fun _ hi => by omega, fun hi => by omega, rfl, Frame.refl s _⟩

private def forsNodeNext (h : Hash) (s : MachineState) (tree : Word) : MachineState :=
  forsNodeBranch.res.toState
    (forsNodeReturn.res.toState
      (writeHash (forsNodeRequest.res.toState s) (h (forsNodeQuery s tree))))

private theorem forsNodeNext_exec (h : Hash) (s : MachineState) (tree : Word)
    (ready : ForsNodeReady s tree) :
    Segment h s (forsNodeNext h s tree) ⟨30, 159, 1, 1⟩ := by
  let a := forsNodeRequest.res.toState s
  let b := writeHash a (h (forsNodeQuery s tree))
  let c := forsNodeReturn.res.toState b
  have h₁ : Segment h s a ⟨21, 21, 0, 0⟩ :=
    Segment.ordinary h (forsNodeRequest_steps ready.pc ready.x8 ready.x9 ready.x25 ready.nodeIndex)
  have h₂ : Segment h a b ⟨1, 130, 1, 1⟩ :=
    forsNodeRequest_hash h s tree _ _ ready.x5 ready.treeIndex ready.height ready.nodeIndex
      ready.treeWord rfl rfl rfl rfl ready.zero0 ready.zero1
  have hb : b.getReg .x28 < 32768#64 := ready.nodeIndex
  have h₃ : Segment h b c ⟨7, 7, 0, 0⟩ :=
    Segment.ordinary h (forsNodeReturn_steps (by rfl) (by rfl) (by rfl) (by rfl) hb)
  exact ((h₁.trans h₂).trans h₃).trans
    (Segment.ordinary h (forsNodeBranch_steps (by rfl : c.pc = 0x12b0)))

private theorem forsNodeNext_mem (h : Hash) (s : MachineState) (tree : Word) (j : Nat)
    (hj : regNat s .x28 j) (hb : j < 32768) :
    let ans := h (forsNodeQuery s tree)
    let t := forsNodeNext h s tree
    MemNode t (forestAddr j) (loNode ans) ∧
    Frame s t (fun a => forsScratch a ∨ inNode (forestAddr j) a) := by
  dsimp only
  let a := forsNodeRequest.res.toState s
  let ans := h (forsNodeQuery s tree)
  let b := writeHash a ans
  let t := forsNodeNext h s tree
  have ha : Frame s a forsScratch := by
    intro addr haddr hout
    apply Result.toState_getMem_frame
    intro p hp
    simp only [forsNodeRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply word_neNat haddr (by decide) <;> omega
  have hf := ha.trans (hashFrame a ans rfl)
  have hbase : s.getReg .x28 <<< (4 : Nat) + 0x20000#64 = BitVec.ofNat 64 (forestAddr j) := by
    rw [hj, fors_addr]
  have hend : s.getReg .x28 <<< (4 : Nat) + 0x20008#64 = BitVec.ofNat 64 (forestAddr j + 8) := by
    change _ + (0x20000#64 + BitVec.ofNat 64 8) = _
    rw [← BitVec.add_assoc, hbase, word_addNat]
  have hw (addr : Word) : t.getMem addr =
      if addr = BitVec.ofNat 64 (forestAddr j + 8) then (loNode ans).2
      else if addr = BitVec.ofNat 64 (forestAddr j) then (loNode ans).1
      else b.getMem addr := by
    change (forsNodeReturn.res.toState b).getMem addr = _
    rw [forsNodeReturn_mem, show b.getReg .x28 = s.getReg .x28 by rfl]
    change (if addr = (s.getReg .x28 <<< (4 : Nat)) + 0x20008#64 then _
      else if addr = (s.getReg .x28 <<< (4 : Nat)) + 0x20000#64 then _ else _) = _
    rw [hend, hbase]
    have w₀ : b.getMem 0x2200 = (loNode ans).1 := by
      change (writeHash a ans).getMem 0x2200 = _
      rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
      rfl
    have w₁ : b.getMem 0x2208 = (loNode ans).2 := by
      change (writeHash a ans).getMem 0x2208 = _
      rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
      rfl
    rw [w₀, w₁]
  have h₀ : forestAddr j < 2 ^ 64 := by dsimp only [forestAddr]; omega
  have h₁ : forestAddr j + 8 < 2 ^ 64 := by dsimp only [forestAddr]; omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 (forestAddr j)) = _
    rw [hw, if_neg (word_neNat h₀ h₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (forestAddr j + 8)) = _
    rw [hw, if_pos rfl]
  · intro addr ha' hout
    change t.getMem _ = _
    rw [hw, if_neg (word_neNat ha' h₁ (by omega)), if_neg (word_neNat ha' h₀ (by omega))]
    exact hf _ ha' (by tauto)

private structure ForsLevelRegs (s : MachineState) (tree : Word) (k sig lvl count idx : Nat) : Prop where
  treeRegs : ForsTreeRegs s tree k sig
  rootPtr : regNat s .x21 (0x2260 + 16 * k)
  height : regNat s .x23 lvl
  countReg : regNat s .x24 count
  target : regNat s .x22 idx
  treeWord : s.getMem 0x2008 = tree
  zero0 : s.getMem 0x2030 = 0
  zero1 : s.getMem 0x2038 = 0

private def forsMerkle (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 8) :=
  Spec.merkleNodeF (Spec.forsCombineF h tree k) (Spec.forsLeafPkF h sk tree k)

private theorem forsNodeAdvance (h : Hash) (sk : SecretKey) (s : MachineState) (tree : Word)
    (k : Fin 8) (sig lv count idx j : Nat) (hl : lv < 16) (hc : count ≤ 32768) (hj : j < count)
    (hr : ForsLevelRegs s tree k.val sig (lv + 1) count idx)
    (hp : s.pc = 0x123c) (hi : regNat s .x28 j)
    (children : MemNode s (forestAddr (2*j)) (forsMerkle h sk tree k lv (2*j)) ∧
      MemNode s (forestAddr (2*j+1)) (forsMerkle h sk tree k lv (2*j+1))) :
    let t := forsNodeNext h s tree
    Segment h s t ⟨30, 159, 1, 1⟩ ∧ ForsLevelRegs t tree k.val sig (lv + 1) count idx ∧
      regNat t .x28 (j + 1) ∧ t.pc = (if j + 1 < count then 0x123c#64 else 0x12b4#64) ∧
      MemNode t (forestAddr j) (forsMerkle h sk tree k (lv+1) j) ∧
      Frame s t (fun a => forsScratch a ∨ inNode (forestAddr j) a) := by
  dsimp only
  let t := forsNodeNext h s tree
  have hk := k.isLt
  have hK : (s.getReg .x19).toNat = k.val := by rw [hr.treeRegs.x19, word_toNat_of_lt _ (by omega)]
  have hL : (s.getReg .x23).toNat = lv + 1 := by rw [hr.height, word_toNat_of_lt _ (by omega)]
  have hJ : (s.getReg .x28).toNat = j := by rw [hi, word_toNat_of_lt _ (by omega)]
  have ready : ForsNodeReady s tree :=
    ⟨hp, hr.treeRegs.x5, hr.treeRegs.x8, hr.treeRegs.x9, hr.treeRegs.x25,
      by change (s.getReg .x19).toNat < 256; omega,
      by change (s.getReg .x23).toNat < 256; omega,
      by change (s.getReg .x28).toNat < 32768; omega, hr.treeWord, hr.zero0, hr.zero1⟩
  obtain ⟨hm, hf⟩ := forsNodeNext_mem h s tree j hi (by omega)
  have hidx : regNat t .x28 (j + 1) := by
    change s.getReg .x28 + BitVec.ofNat 64 1 = _
    rw [hi, word_addNat]
  have hpc : t.pc = if j + 1 < count then 0x123c#64 else 0x12b4#64 := by
    change (forsNodeBranch.res.toState _).pc = _
    rw [forsNodeBranch_pc]
    have i : (forsNodeReturn.res.toState
        (writeHash (forsNodeRequest.res.toState s) (h (forsNodeQuery s tree)))).getReg .x28 =
          BitVec.ofNat 64 (j + 1) := hidx
    rw [i, show (forsNodeReturn.res.toState
        (writeHash (forsNodeRequest.res.toState s) (h (forsNodeQuery s tree)))).getReg .x24 =
          s.getReg .x24 by rfl, hr.countReg]
    simp only [word_ltNat (by omega : j+1 < 2^64) (by omega : count < 2^64)]
  have hQuery : forsNodeQuery s tree =
      reqForsNode k.val (lv + 1) j tree (forsMerkle h sk tree k lv (2*j))
        (forsMerkle h sk tree k lv (2*j+1)) := by
    unfold forsNodeQuery
    dsimp only
    rw [hK, hL, hJ, hi, word_shiftNat]
    have wordAddr (o : Nat) : BitVec.ofNat 64 (j * 2^5) + BitVec.ofNat 64 (0x20000 + o) =
        BitVec.ofNat 64 (forestAddr (2*j) + o) := by
      rw [word_addNat]
      congr 1
      dsimp only [forestAddr]
      omega
    change reqForsNode k.val (lv+1) j tree
      (s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x20000+0)),
       s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x20000+8)))
      (s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x20000+16)),
       s.getMem (BitVec.ofNat 64 (j*2^5) + BitVec.ofNat 64 (0x20000+24))) = _
    rw [wordAddr 0, wordAddr 8, wordAddr 16, wordAddr 24, Nat.add_zero]
    have he₀ : forestAddr (2*j) + 16 = forestAddr (2*j+1) := by dsimp only [forestAddr]; omega
    have he₁ : forestAddr (2*j) + 24 = forestAddr (2*j+1) + 8 := by dsimp only [forestAddr]; omega
    rw [he₀, he₁]
    have m₀ : s.getMem (BitVec.ofNat 64 (forestAddr (2*j))) = _ := children.1.1
    have m₁ : s.getMem (BitVec.ofNat 64 (forestAddr (2*j)+8)) = _ := children.1.2
    have m₂ : s.getMem (BitVec.ofNat 64 (forestAddr (2*j+1))) = _ := children.2.1
    have m₃ : s.getMem (BitVec.ofNat 64 (forestAddr (2*j+1)+8)) = _ := children.2.2
    simp only [Nat.add_zero, m₀, m₁, m₂, m₃]
  have keep (addr : Nat) (ha : 0x2008 ≤ addr) (hb : addr ≤ 0x2038)
      (hx : addr = 0x2008 ∨ addr = 0x2030 ∨ addr = 0x2038) :
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
    let a := forsNodeRequest.res.toState s
    let b := writeHash a (h (forsNodeQuery s tree))
    change (forsNodeReturn.res.toState b).getMem _ = _
    rw [forsNodeReturn_mem]
    have hbase : (b.getReg .x28 <<< (4 : Nat)) + 0x20000 = BitVec.ofNat 64 (forestAddr j) :=
      (congrArg (fun w : Word => (w <<< (4 : Nat)) + 0x20000) hi).trans (fors_addr j)
    have hend : (b.getReg .x28 <<< (4 : Nat)) + 0x20008 = BitVec.ofNat 64 (forestAddr j + 8) := by
      change _ + ((0x20000 : Word) + BitVec.ofNat 64 8) = _
      rw [← BitVec.add_assoc, hbase, word_addNat]
    have hne (i : Nat) (hi₀ : 0x20000 ≤ i) (hi₁ : i < 2 ^ 64) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 i :=
      word_neNat (by omega) hi₁ (by omega)
    rw [hbase, hend, if_neg (hne _ (by dsimp only [forestAddr]; omega) (by dsimp only [forestAddr]; omega)),
      if_neg (hne _ (by dsimp only [forestAddr]; omega) (by dsimp only [forestAddr]; omega))]
    change (writeHash a _).getMem _ = _
    rw [writeHash_getMem, show a.getReg .x12 = 0x2200 by rfl]
    have hh : a.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
      apply Result.toState_getMem_frame
      intro p hp
      simp only [forsNodeRequest.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply word_neNat (by omega) (by decide) <;> omega
    change (if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2218 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2210 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2208 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2200 then _ else _) = _
    have far (i : Nat) (hi : 0x2200 ≤ i ∧ i ≤ 0x2218) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 i := word_neNat (by omega) (by omega) (by omega)
    rw [if_neg (far 0x2218 (by decide)), if_neg (far 0x2210 (by decide)),
      if_neg (far 0x2208 (by decide)), if_neg (far 0x2200 (by decide))]
    exact hh
  rw [hQuery] at hm
  exact ⟨forsNodeNext_exec h s tree ready,
    ⟨⟨hr.treeRegs.x5, rfl, rfl, hr.treeRegs.x18, hr.treeRegs.x19, hr.treeRegs.x20, rfl⟩,
      hr.rootPtr, hr.height, hr.countReg, hr.target,
      (keep 0x2008 (by decide) (by decide) (by decide)).trans hr.treeWord,
      (keep 0x2030 (by decide) (by decide) (by decide)).trans hr.zero0,
      (keep 0x2038 (by decide) (by decide) (by decide)).trans hr.zero1⟩,
    hidx, hpc, hm, hf⟩

private structure ForsNodeInv (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 8)
    (sig lv count idx : Nat) (a : MachineState) (j : Nat) (s : MachineState) : Prop where
  regs : ForsLevelRegs s tree k.val sig (lv + 1) count idx
  pos : regNat s .x28 j
  pc : s.pc = if j < count then 0x123c#64 else 0x12b4#64
  row : FoldRow s 0x20000 count j (forsMerkle h sk tree k lv) (forsMerkle h sk tree k (lv+1))
  frame : Frame a s (fun a => forsScratch a ∨ 0x20000 ≤ a ∧ a < 0x122800)

private theorem forsNodes (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 8)
    (sig lv count idx : Nat) (s : MachineState) (hl : lv < 16) (hc : count ≤ 32768)
    (hr : ForsLevelRegs s tree k.val sig (lv + 1) count idx)
    (hp : s.pc = if 0 < count then 0x123c#64 else 0x12b4#64) (hi : regNat s .x28 0)
    (nodes : NodeRow s 0x20000 (2*count) (forsMerkle h sk tree k lv)) :
    ∃ t c, Segment h s t c ∧ c.Fits (30 * count) (159 * count) count count ∧
      ForsLevelRegs t tree k.val sig (lv + 1) count idx ∧ t.pc = 0x12b4 ∧
      NodeRow t 0x20000 count (forsMerkle h sk tree k (lv+1)) ∧
      Frame s t (fun a => forsScratch a ∨ 0x20000 ≤ a ∧ a < 0x122800) := by
  have init : ForsNodeInv h sk tree k sig lv count idx s 0 s :=
    ⟨hr, hi, hp, fun j hj => by simpa only [if_neg (Nat.not_lt_zero _)] using nodes j hj, Frame.refl s _⟩
  have step (j : Nat) (a : MachineState) (hj : j < count) (ha : ForsNodeInv h sk tree k sig lv count idx s j a) :
      ∃ t c, Segment h a t c ∧ c.Fits 30 159 1 1 ∧ ForsNodeInv h sk tree k sig lv count idx s (j+1) t := by
    obtain ⟨hs, hreg, hidx, hpc, hnode, hf⟩ := forsNodeAdvance h sk a tree k sig lv count idx j hl hc hj ha.regs
      (by have he := ha.pc; rw [if_pos hj] at he; exact he) ha.pos (ha.row.children hj)
    refine ⟨_, _, hs, by decide, hreg, hidx, hpc,
      ha.row.next hj (by omega) (fun _ _ _ => by omega) hnode hf, ?_⟩
    exact ha.frame.trans (hf.weaken (by intro a hw; dsimp only [inNode, forestAddr] at *; omega))
  obtain ⟨t, c, ht, hcost, hf⟩ := countedLoop h _ 30 159 1 1 step s init
  exact ⟨t, c, ht, by simpa only [Nat.one_mul] using hcost, hf.regs,
    by have he := hf.pc; rw [if_neg (Nat.lt_irrefl _)] at he; exact he, hf.row.finish, hf.frame⟩

shrincs_block forsLevelsInit := pathRun {} Images.signImage 0x1214 7 0x11fc hashBases
shrincs_block forsAuthSave := pathRun {noAlias := true} Images.signImage 0x123c 11 0x1214 forsTreeBase
shrincs_block forsLevelAdvance := symRun {} (signSlice 0x12b4 4) 0x12b4 4
shrincs_block forsRootSave := symRunAux {noAlias := true} (signSlice 0x12c4 8) 0x12c4 8 forsTreeBase

private theorem slot_addr {base idx : Nat} :
    (BitVec.ofNat 64 idx <<< (4 : Nat)) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16 * idx) := by
  rw [word_shiftNat, word_addNat, Nat.mul_comm idx, Nat.add_comm]
  rfl

private theorem protectNode {s t : MachineState} {p : Nat → Prop} {a : Nat} {n : Node}
    (h : Frame s t p) (hbound : a + 8 < 2 ^ 64)
    (hNo : ∀ b, a ≤ b → b ≤ a + 8 → ¬ p b) (hm : MemNode s a n) : MemNode t a n :=
  h.node hbound (hNo a (by omega) (by omega)) (hNo (a+8) (by omega) (by omega)) hm

private theorem forsAuth (h : Hash) (s : MachineState) (tree : Word)
    (k sig lvl count idx : Nat) (hs : sig + 16 ≤ 0x2000) (ha : sig % 8 = 0)
    (hi : idx < 2 * count) (hc : 0 < count) (hb : count ≤ 32768)
    (hp : s.pc = 0x1214) (hr : ForsLevelRegs s tree k sig lvl count idx)
    (hsibling : idx ^^^ 1 < 2 * count)
    (node : Node) (hm : MemNode s (forestAddr (idx ^^^ 1)) node) :
    let t := forsAuthSave.res.toState s
    Segment h s t ⟨10, 10, 0, 0⟩ ∧ t.pc = (if 0 < count then 0x123c#64 else 0x12b4#64) ∧
    ForsLevelRegs t tree k (sig + 16) lvl count (idx / 2) ∧ regNat t .x28 0 ∧ MemNode t sig node ∧
    Frame s t (inNode sig) := by
  dsimp only
  let t := forsAuthSave.res.toState s
  let j := idx ^^^ 1
  have b₀ : forestAddr j < 2^64 := by dsimp only [forestAddr, j]; omega
  have b₁ : forestAddr j + 8 < 2^64 := by dsimp only [forestAddr, j]; omega
  have hs₀ : sig < 2^64 := by omega
  have hs₁ : sig + 8 < 2^64 := by omega
  have hidx : (s.getReg .x22 ^^^ 1#64) = BitVec.ofNat 64 j := by
    rw [hr.target]
    exact word_xor_ofNat idx 1 (by omega) (by decide)
  have hlo : (s.getReg .x22 ^^^ 1#64) <<< (4 : Nat) + 0x20000#64 =
      BitVec.ofNat 64 (forestAddr j) := by rw [hidx, fors_addr]
  have hhi : (s.getReg .x22 ^^^ 1#64) <<< (4 : Nat) + 0x20008#64 =
      BitVec.ofNat 64 (forestAddr j + 8) := by
    change _ + (0x20000#64 + BitVec.ofNat 64 8) = _
    rw [← BitVec.add_assoc, hlo, word_addNat]
  have sigHi : s.getReg .x20 + 8#64 = BitVec.ofNat 64 (sig+8) := by
    rw [hr.treeRegs.x20]
    exact word_addNat sig 8
  have ob : forsAuthSave.res.obligs s := by
    simp only [Result.obligs, forsAuthSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hlo, hhi, sigHi, hr.treeRegs.x20]
    obtain ⟨v₀, v₁⟩ := validNode (a := sig) (by unfold MEMORY_BYTES; omega) ha
    obtain ⟨q₀, q₁⟩ := validNode (a := forestAddr j) (by unfold MEMORY_BYTES; dsimp only [forestAddr, j]; omega)
      (by dsimp only [forestAddr]; omega)
    change accessValid (BitVec.ofNat 64 sig + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [word_addNat]
    exact ⟨v₁, word_neNat b₁ hs₀ (by dsimp only [forestAddr]; omega), q₁, v₀, q₀⟩
  have hsteps := (pathRun_sound {noAlias := true} Images.signImage 0x123c s _ _ _ _ forsAuthSave
    ((Oblig.all_iff s _).mp ob)).1
  rw [forsTreeBase_toState s _ hr.treeRegs.x8 hr.treeRegs.x9 hr.treeRegs.x25, ← hp, SignCommon.setPC_self] at hsteps
  have mem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (sig+8) then node.2
      else if a = BitVec.ofNat 64 sig then node.1 else s.getMem a := by
    have hm₀ : s.getMem (BitVec.ofNat 64 (forestAddr j)) = node.1 := hm.1
    have hm₁ : s.getMem (BitVec.ofNat 64 (forestAddr j + 8)) = node.2 := hm.2
    change (forsAuthSave.res.toState s).getMem a = _
    simp only [Result.toState_getMem, forsAuthSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
      BitVec.add_zero, show (4#64).toNat % 64 = 4 by decide, hlo, hhi, sigHi, hr.treeRegs.x20, hm₀, hm₁, show BitVec.ofNat 64 sig + 8#64 = BitVec.ofNat 64 (sig+8) from word_addNat sig 8]
  have hf : Frame s t (inNode sig) := by
    intro a ha hn
    rw [mem, if_neg (word_neNat ha hs₁ (fun he => hn (Or.inr he))),
      if_neg (word_neNat ha hs₀ (fun he => hn (Or.inl he)))]
  have hs' : regNat t .x20 (sig+16) := by
    change s.getReg .x20 + BitVec.ofNat 64 16 = _
    rw [hr.treeRegs.x20, word_addNat]
  have hi' : regNat t .x22 (idx/2) := by
    change s.getReg .x22 >>> (1 : Nat) = _
    rw [hr.target, word_ushift_ofNat idx 1 (by omega)]
    rfl
  refine ⟨Segment.ordinary h hsteps, by rw [if_pos hc]; rfl,
    ⟨⟨hr.treeRegs.x5, rfl, rfl, hr.treeRegs.x18, hr.treeRegs.x19, hs', rfl⟩,
      hr.rootPtr, hr.height, hr.countReg, hi', ?_, ?_, ?_⟩, rfl, ⟨?_, ?_⟩, hf⟩
  · exact (hf 0x2008 (by decide) (by dsimp only [inNode]; omega)).trans hr.treeWord
  · exact (hf 0x2030 (by decide) (by dsimp only [inNode]; omega)).trans hr.zero0
  · exact (hf 0x2038 (by decide) (by dsimp only [inNode]; omega)).trans hr.zero1
  · change t.getMem (BitVec.ofNat 64 sig) = _
    rw [mem, if_neg (word_neNat hs₀ hs₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (sig+8)) = _
    rw [mem, if_pos rfl]

private theorem forsLevel (h : Hash) (sk : SecretKey) (s : MachineState) (tree : Word) (k : Fin 8)
    (sig lv rem idx : Nat) (hl : lv < 16) (hrm : rem ≤ 15) (hi : idx < 2 ^ (rem + 1))
    (hs : sig + 16 ≤ 0x2000) (ha : sig % 8 = 0) (hp : s.pc = 0x1214)
    (hr : ForsLevelRegs s tree k.val sig (lv+1) (2^rem) idx)
    (nodes : NodeRow s 0x20000 (2^(rem+1)) (forsMerkle h sk tree k lv)) :
    ∃ t c, Segment h s t c ∧ c.Fits (14 + 30 * 2^rem) (14 + 159 * 2^rem) (2^rem) (2^rem) ∧
      t.pc = (if lv + 1 < 16 then 0x1214#64 else 0x12c4#64) ∧
      ForsLevelRegs t tree k.val (sig+16) (lv+2) (2^rem/2) (idx/2) ∧
      NodeRow t 0x20000 (2^rem) (forsMerkle h sk tree k (lv+1)) ∧
      MemNode t sig (forsMerkle h sk tree k lv (idx ^^^ 1)) ∧
      Frame s t (fun a => forsScratch a ∨ (0x20000 ≤ a ∧ a < 0x122800) ∨ inNode sig a) := by
  have hc : 2^rem ≤ 32768 := Nat.pow_le_pow_right (by decide) hrm
  have hcp : 0 < 2^rem := Nat.two_pow_pos _
  have hn : 2 ^ (rem + 1) = 2 * 2^rem := by rw [pow_succ, Nat.mul_comm]
  have hsib := sibling_lt hi
  have aidx : idx < 2 * 2^rem := hn ▸ hi
  have asib : idx ^^^ 1 < 2 * 2^rem := hn ▸ hsib
  obtain ⟨hstep, hpc, har, haidx, hsave, haf⟩ := forsAuth h s tree k.val sig (lv+1) (2^rem) idx
    hs ha aidx hcp hc hp hr asib _ (nodes (idx ^^^ 1) hsib)
  let a := forsAuthSave.res.toState s
  have anodes : NodeRow a 0x20000 (2*2^rem) (forsMerkle h sk tree k lv) := by
    intro i hi'
    exact protectNode haf (by omega) (by intro j hj hj' hbad; dsimp only [inNode] at hbad; omega)
      (nodes i (hn.symm ▸ hi'))
  obtain ⟨b, cb, hsb, hcb, hbr, hbpc, hbn, hbf⟩ :=
    forsNodes h sk tree k (sig+16) lv (2^rem) (idx/2) a hl hc har hpc haidx anodes
  let t := forsLevelAdvance.res.toState b
  have hst : Segment h b t ⟨4, 4, 0, 0⟩ := Segment.ordinary h (symRun_sound forsLevelAdvance
    (signSlice_code (by decide) (by decide) (by decide)) b hbpc trivial)
  have htl : regNat t .x23 (lv+2) := by
    change b.getReg .x23 + BitVec.ofNat 64 1 = _
    rw [hbr.height, word_addNat]
  have htc : regNat t .x24 (2^rem/2) := by
    change b.getReg .x24 >>> (1 : Nat) = _
    rw [hbr.countReg, word_ushift_ofNat _ _ (by omega)]
    rfl
  have htpc : t.pc = if lv+1 < 16 then 0x1214#64 else 0x12c4#64 := by
    change (if BitVec.ult (b.getReg .x23 + BitVec.ofNat 64 1) 17#64 then
      E.eval b (.c 0x1214) else E.eval b (.c 0x12c4)) = _
    rw [hbr.height, word_addNat]
    have hlt : lv + 1 + 1 < 17 ↔ lv + 1 < 16 := by omega
    simp only [E.eval, BitVec.ult_iff_lt, word_ltNat (by omega : lv+1+1 < 2^64) (by decide : 17 < 2^64), hlt]
    split <;> rfl
  refine ⟨t, _, (hstep.trans hsb).trans hst, ?_, htpc,
    ⟨⟨hbr.treeRegs.x5, hbr.treeRegs.x8, hbr.treeRegs.x9, hbr.treeRegs.x18, hbr.treeRegs.x19,
      hbr.treeRegs.x20, hbr.treeRegs.x25⟩, hbr.rootPtr, htl, htc, hbr.target, hbr.treeWord, hbr.zero0, hbr.zero1⟩,
    hbn, protectNode hbf (by omega) (by intro j hj hj' hbad; omega) hsave, ?_⟩
  · obtain ⟨hs', hc', hblocks, hcalls⟩ := hcb
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · apply (haf.weaken ?_).trans (hbf.weaken ?_)
    · exact fun _ hh => Or.inr (Or.inr hh)
    · intro a ha
      rcases ha with ha | ha
      · exact Or.inl ha
      · exact Or.inr (Or.inl ha)

private theorem forsLevels (h : Hash) (sk : SecretKey) (tree : Word) (k : Fin 8)
    (sig target : Nat) (htarget : target < 65536) (hs : sig + 256 ≤ 0x2000) (ha : sig % 8 = 0) :
    ∀ (rem lv : Nat) (s : MachineState), lv + rem = 16 →
    let idx := target / 2^lv
    let pos := sig + 16*lv
    s.pc = (if lv < 16 then 0x1214#64 else 0x12c4#64) →
    ForsLevelRegs s tree k.val pos (lv+1) (2^rem / 2) idx →
    NodeRow s 0x20000 (2^rem) (forsMerkle h sk tree k lv) →
    ∃ t c, Segment h s t c ∧
      c.Fits (14*rem + 30*(2^rem-1)) (14*rem + 159*(2^rem-1)) (2^rem-1) (2^rem-1) ∧
      t.pc = 0x12c4 ∧ ForsTreeRegs t tree k.val (sig+256) ∧
      regNat t .x21 (0x2260 + 16*k.val) ∧
      MemNode t 0x20000 (forsMerkle h sk tree k 16 0) ∧
      (∀ i : Fin 16, lv ≤ i.val → MemNode t (sig + 16*i.val)
        (forsMerkle h sk tree k i.val ((target / 2^i.val) ^^^ 1))) ∧
      Frame s t (fun a => forsScratch a ∨ (0x20000 ≤ a ∧ a < 0x122800) ∨
        (sig + 16*lv ≤ a ∧ a < sig + 256)) := by
  intro rem
  induction rem with
  | zero =>
    intro lv s hl
    have hv : lv = 16 := by omega
    subst lv
    dsimp only
    intro hp hr hn
    exact ⟨s, _, Segment.refl h s, by decide, hp, hr.treeRegs, hr.rootPtr, hn 0 (by decide),
      fun i hi => by have := i.isLt; omega, Frame.refl s _⟩
  | succ rem ih =>
    intro lv s hl
    dsimp only
    intro hp hr hn
    have hlv : lv < 16 := by omega
    have hrm : rem ≤ 15 := by omega
    have hpw : 2 ^ (rem+1) / 2 = 2^rem := by
      rw [pow_succ]
      omega
    have hidx : target / 2^lv < 2^(rem+1) := by
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
      rw [← pow_add, show rem+1+lv = 16 by omega]
      exact htarget
    rw [if_pos hlv] at hp
    have hr' : ForsLevelRegs s tree k.val (sig + 16*lv) (lv+1) (2^rem) (target / 2^lv) := by
      rwa [hpw] at hr
    obtain ⟨a, c, hsa, hca, hpc, hreg, hnodes, hsave, hframe⟩ :=
      forsLevel h sk s tree k (sig+16*lv) lv rem (target/2^lv) hlv hrm hidx (by omega) (by omega) hp hr' hn
    have htarg : target / 2^lv / 2 = target / 2^(lv+1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hsig : sig + 16*lv + 16 = sig + 16*(lv+1) := by omega
    rw [htarg, hsig] at hreg
    obtain ⟨t, d, hsd, hcd, htp, htr, hptr, hroot, hauth, htf⟩ :=
      ih (lv+1) a (by omega) hpc hreg hnodes
    refine ⟨t, _, hsa.trans hsd, ?_, htp, htr, hptr, hroot, ?_, ?_⟩
    · have hpos := Nat.two_pow_pos rem
      have hh := hca.add hcd
      simp only [Nat.mul_succ, pow_succ]
      have hcount : 2^rem + (2^rem - 1) = 2^rem * 2 - 1 := by omega
      refine ⟨?_, ?_, hh.2.2.1.trans hcount, hh.2.2.2.trans hcount⟩
      · have := hh.1
        omega
      · have := hh.2.1
        omega
    · intro i hi
      by_cases he : i.val = lv
      · rw [he]
        exact protectNode htf (by omega) (by intro addr ha hb hd; omega) hsave
      · exact hauth i (by omega)
    · apply (hframe.weaken ?_).trans (htf.weaken ?_)
      all_goals intro a ha; dsimp only [inNode] at *; omega

private def forsIndexBase (k : Nat) : SymState :=
  { hashBases with regs := hashBases.regs.set .x19 (.c (BitVec.ofNat 64 k)) }

private theorem forsIndexBase_toState (s : MachineState) (pc : Word) (k : Nat)
    (h₈ : s.getReg .x8 = 0x2000) (h₉ : s.getReg .x9 = 0x2200)
    (hk : regNat s .x19 k) :
    (forsIndexBase k).toState s pc = s.setPC pc := by
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact h₈.symm | exact h₉.symm | exact hk.symm

shrincs_block forsIdx0 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 0)
shrincs_block forsIdx1 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 1)
shrincs_block forsIdx2 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 2)
shrincs_block forsIdx3 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 3)
shrincs_block forsIdx4 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 4)
shrincs_block forsIdx5 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 5)
shrincs_block forsIdx6 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 6)
shrincs_block forsIdx7 := pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase 7)
shrincs_block forsPairInit := pathRun {} Images.signImage 0x1108 9 0x10e8 hashBases
shrincs_block htEntrySetup := pathRun {} Images.signImage 0x134c 3 0x1344 hashBases

private def forsIdxResult (k : Fin 8) : Result :=
  ![forsIdx0.res, forsIdx1.res, forsIdx2.res, forsIdx3.res, forsIdx4.res,
    forsIdx5.res, forsIdx6.res, forsIdx7.res] k

private theorem forsIdxChecked (k : Fin 8) :
    pathRun {} Images.signImage 0x10e8 4 0x10dc (forsIndexBase k.val) = some (forsIdxResult k) := by
  fin_cases k

  · exact forsIdx0
  · exact forsIdx1
  · exact forsIdx2
  · exact forsIdx3
  · exact forsIdx4
  · exact forsIdx5
  · exact forsIdx6
  · exact forsIdx7

def forsSigF (h : Hash) (sk : SecretKey) (d : BitVec 256) (k : Fin 8) : Spec.ForsTreeSig :=
  let tree := (Spec.parseDigest d).1
  let i := (Spec.parseDigest d).2 k
  ⟨Spec.forsSecretF h sk tree k i,
    Spec.merkleAuthF (Spec.forsCombineF h tree k) (Spec.forsLeafPkF h sk tree k) 16 i⟩

private abbrev DigestAt (s : MachineState) (d : BitVec 256) : Prop :=
  ∀ i : Fin 4, MemWord s (0x2220 + 8*i.val) (d.extractLsb' (64*i.val) 64)

private theorem extractHalf (d : BitVec 256) (w j : Nat) (hj : (j/2)*16 + 16 ≤ 64) :
    LoadKind.fromWord .hu (d.extractLsb' w 64) j =
      BitVec.ofNat 64 (d.extractLsb' (w + (j/2)*16) 16).toNat := by
  change (extractHalfword (d.extractLsb' w 64) (j/2)).zeroExtend 64 = _
  have hh (v : Word) (i : Nat) : extractHalfword v i = v.extractLsb' (i*16) 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [extractHalfword, BitVec.truncate, BitVec.extractLsb'_toNat,
      BitVec.toNat_ushiftRight, BitVec.toNat_setWidth]
  rw [hh, extract_nested _ _ _ _ _ hj]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth]

private theorem forsIndex (h : Hash) (s : MachineState) (d : BitVec 256) (k : Fin 8) (sig : Nat)
    (hr : ForsTreeRegs s (Spec.parseDigest d).1 k.val sig) (hp : s.pc = 0x10dc)
    (hd : DigestAt s d) :
    let t := (forsIdxResult k).toState s
    Segment h s t ⟨3, 3, 0, 0⟩ ∧ t.pc = 0x10e8 ∧
    ForsTreeRegs t (Spec.parseDigest d).1 k.val sig ∧ regNat t .x22 ((Spec.parseDigest d).2 k) ∧
    t.getReg .x21 = s.getReg .x21 ∧ Frame s t (fun _ => False) := by
  dsimp only
  have hc := (pathRun_sound {} Images.signImage 0x10e8 s _ _ _ _ (forsIdxChecked k)
    (by
      have hh : (forsIdxResult k).st.obl = [] := by fin_cases k <;> rfl
      simp only [hh, List.not_mem_nil, false_implies, implies_true])).1
  rw [forsIndexBase_toState s _ _ hr.x8 hr.x9 hr.x19, ← hp, SignCommon.setPC_self] at hc
  have hh (i : Fin 4) : s.getMem (BitVec.ofNat 64 (0x2220 + 8*i.val)) =
      d.extractLsb' (64*i.val) 64 := hd i
  fin_cases k <;>
    refine ⟨Segment.ordinary h hc, rfl, ⟨hr.x5, rfl, rfl, hr.x18, rfl, hr.x20, hr.x25⟩,
      ?_, rfl, fun _ _ _ => rfl⟩

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8744)) 0 =
      BitVec.ofNat 64 (d.extractLsb' 64 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8744) = d.extractLsb' 64 64 from hh (1 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8744)) 2 =
      BitVec.ofNat 64 (d.extractLsb' 80 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8744) = d.extractLsb' 64 64 from hh (1 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8744)) 4 =
      BitVec.ofNat 64 (d.extractLsb' 96 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8744) = d.extractLsb' 64 64 from hh (1 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8744)) 6 =
      BitVec.ofNat 64 (d.extractLsb' 112 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8744) = d.extractLsb' 64 64 from hh (1 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8752)) 0 =
      BitVec.ofNat 64 (d.extractLsb' 128 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8752) = d.extractLsb' 128 64 from hh (2 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8752)) 2 =
      BitVec.ofNat 64 (d.extractLsb' 144 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8752) = d.extractLsb' 128 64 from hh (2 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8752)) 4 =
      BitVec.ofNat 64 (d.extractLsb' 160 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8752) = d.extractLsb' 128 64 from hh (2 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8752)) 6 =
      BitVec.ofNat 64 (d.extractLsb' 176 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8752) = d.extractLsb' 128 64 from hh (2 : Fin 4),
      extractHalf _ _ _ (by decide)]

  · change LoadKind.fromWord .hu (s.getMem (BitVec.ofNat 64 8760)) 0 =
      BitVec.ofNat 64 (d.extractLsb' 192 16).toNat
    rw [show s.getMem (BitVec.ofNat 64 8760) = d.extractLsb' 192 64 from hh (3 : Fin 4),
      extractHalf _ _ _ (by decide)]


private theorem seedAndDigest {s t : MachineState} {p : Nat → Prop} {d : BitVec 256} {seed : Node}
    (h : Frame s t p) (hseed : MemNode s 0 seed) (hd : DigestAt s d)
    (hz : ∀ a, a = 0 ∨ a = 8 ∨ (0x2220 ≤ a ∧ a ≤ 0x2238) → ¬ p a) :
    MemNode t 0 seed ∧ DigestAt t d := by
  refine ⟨h.node (by decide) (hz 0 (by decide)) (hz 8 (by decide)) hseed, ?_⟩
  intro i
  have := i.isLt
  exact (h _ (by omega) (hz _ (by omega))).trans (hd i)

private theorem pairInit (h : Hash) (s : MachineState) (tree : Word) (k sig target : Nat)
    (seed : Node) (hp : s.pc = 0x10e8) (hr : ForsTreeRegs s tree k sig)
    (ht : regNat s .x22 target) (hm : MemNode s 0 seed) :
    let t := forsPairInit.res.toState s
    Segment h s t ⟨8, 8, 0, 0⟩ ∧ t.pc = 0x1108 ∧ ForsTreeRegs t tree k sig ∧
      ForsPairData t tree target seed ∧ regNat t .x23 0 ∧
      t.getReg .x21 = s.getReg .x21 ∧ Frame s t forsScratch := by
  dsimp only
  refine ⟨Segment.ordinary h (hashBasesSteps forsPairInit hp hr.x8 hr.x9 trivial), rfl,
    ⟨hr.x5, rfl, rfl, hr.x18, hr.x19, hr.x20, hr.x25⟩,
    ⟨ht, hm.1, hm.2, hr.x18, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_⟩
  intro a ha hout
  apply Result.toState_getMem_frame
  intro p hp
  simp only [forsPairInit.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> apply word_neNat ha (by decide) <;> omega

private theorem forsRootCommit (h : Hash) (s : MachineState) (tree : Word) (k : Fin 8) (sig : Nat)
    (hp : s.pc = 0x12c4) (hr : ForsTreeRegs s tree k.val sig)
    (hptr : regNat s .x21 (0x2260 + 16*k.val)) (root : Node) (hm : MemNode s 0x20000 root) :
    let t := forsRootSave.res.toState s
    Segment h s t ⟨8, 8, 0, 0⟩ ∧ ForsTreeRegs t tree (k.val+1) sig ∧
      t.pc = (if k.val + 1 < 8 then 0x10dc#64 else 0x12e4#64) ∧
      regNat t .x21 (0x2260 + 16*(k.val+1)) ∧
      MemNode t (0x2260 + 16*k.val) root ∧ Frame s t (inNode (0x2260 + 16*k.val)) := by
  dsimp only
  let base := 0x2260 + 16*k.val
  let t := forsRootSave.res.toState s
  have hk := k.isLt
  have hhi : s.getReg .x21 + 8#64 = BitVec.ofNat 64 (base+8) := by
    rw [hptr]
    exact word_addNat base 8
  have hb₀ : base < 2^64 := by dsimp [base]; omega
  have hb₁ : base + 8 < 2^64 := by dsimp [base]; omega
  have ob : forsRootSave.res.obligs s := by
    simp only [Result.obligs, forsRootSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, hhi, hptr]
    have hv := validNode (a := base) (by unfold MEMORY_BYTES; dsimp [base]; omega) (by dsimp [base]; omega)
    change accessValid (BitVec.ofNat 64 base + BitVec.ofNat 64 8) 8 = true ∧ _
    rw [word_addNat]
    exact ⟨hv.2, word_neNat (by decide) hb₀ (by dsimp [base]; omega), hv.1⟩
  have hstep := signBlockSteps forsRootSave
    (signSlice_code (by decide) (by decide) (by decide))
    (by rw [forsTreeBase_toState s _ hr.x8 hr.x9 hr.x25, ← hp, SignCommon.setPC_self]) ob
  have hk' : regNat t .x19 (k.val+1) := by
    change s.getReg .x19 + BitVec.ofNat 64 1 = _
    rw [hr.x19, word_addNat]
  have hptr' : regNat t .x21 (0x2260 + 16*(k.val+1)) := by
    change s.getReg .x21 + BitVec.ofNat 64 16 = _
    rw [hptr, word_addNat]
    congr 1
  have hpc : t.pc = if k.val+1 < 8 then 0x10dc#64 else 0x12e4#64 := by
    change (if BitVec.ult (s.getReg .x19 + BitVec.ofNat 64 1) 8#64 then
      E.eval s (.c 0x10dc) else E.eval s (.c 0x12e4)) = _
    rw [hr.x19, word_addNat]
    simp only [BitVec.ult_iff_lt, E.eval, word_ltNat (by omega : k.val+1 < 2^64) (by decide : 8 < 2^64)]
    split <;> rfl
  have mem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (base+8) then root.2
      else if a = BitVec.ofNat 64 base then root.1 else s.getMem a := by
    have hm₀ : s.getMem 0x20000#64 = root.1 := hm.1
    have hm₁ : s.getMem 0x20008#64 = root.2 := hm.2
    change (forsRootSave.res.toState s).getMem a = _
    simp only [Result.toState_getMem, forsRootSave.res, memEval, Addr.eval, E.eval,
      BitVec.add_zero, hhi, hptr, hm₀, hm₁]
    change (if a = BitVec.ofNat 64 base + BitVec.ofNat 64 8 then _ else _) = _
    rw [word_addNat]
  refine ⟨Segment.ordinary h hstep, ⟨hr.x5, rfl, rfl, hr.x18, hk', hr.x20, rfl⟩,
    hpc, hptr', ⟨?_, ?_⟩, ?_⟩
  · change t.getMem (BitVec.ofNat 64 base) = _
    rw [mem, if_neg (word_neNat hb₀ hb₁ (by omega)), if_pos rfl]
  · change t.getMem (BitVec.ofNat 64 (base+8)) = _
    rw [mem, if_pos rfl]
  · intro a ha hx
    rw [mem, if_neg (word_neNat ha hb₁ (fun he => hx (Or.inr he))),
      if_neg (word_neNat ha hb₀ (fun he => hx (Or.inl he)))]

private theorem forsLevelsStart (h : Hash) (s : MachineState) (tree : Word)
    (k sig idx : Nat) (hr : ForsTreeRegs s tree k sig) (hp : s.pc = 0x11fc)
    (hi : regNat s .x22 idx) (hptr : regNat s .x21 (0x2260 + 16*k)) :
    let t := forsLevelsInit.res.toState s
    Segment h s t ⟨6, 6, 0, 0⟩ ∧ t.pc = 0x1214 ∧
      ForsLevelRegs t tree k (sig+16) 1 32768 idx ∧ Frame s t forsScratch := by
  dsimp only
  have hsig : regNat (forsLevelsInit.res.toState s) .x20 (sig+16) := by
    change s.getReg .x20 + BitVec.ofNat 64 16 = _
    rw [hr.x20, word_addNat]
  refine ⟨Segment.ordinary h (hashBasesSteps forsLevelsInit hp hr.x8 hr.x9 trivial), rfl,
    ⟨⟨hr.x5, rfl, rfl, hr.x18, hr.x19, hsig, hr.x25⟩, hptr, rfl, rfl, hi, hr.x18, rfl, rfl⟩, ?_⟩
  intro a ha hout
  apply Result.toState_getMem_frame
  intro p hp
  simp only [forsLevelsInit.res, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> apply word_neNat ha (by decide) <;> omega

private abbrev forsSigAddr (k : Nat) : Nat := 144 + 272*k
private abbrev forsRootAddr (k : Nat) : Nat := 0x2260 + 16*k

private abbrev forsChanges (k : Nat) (a : Nat) : Prop :=
  forsScratch a ∨ (0x20000 ≤ a ∧ a < 0x122800) ∨
    (forsSigAddr k ≤ a ∧ a < forsSigAddr (k+1)) ∨ inNode (forsRootAddr k) a

private theorem forestTree (h : Hash) (sk : SecretKey) (s : MachineState) (d : BitVec 256)
    (k : Fin 8) (hp : s.pc = 0x10dc)
    (hr : ForsTreeRegs s (Spec.parseDigest d).1 k.val (forsSigAddr k.val))
    (hptr : regNat s .x21 (forsRootAddr k.val))
    (hm : MemNode s 0 (Spec.skSeed sk)) (hd : DigestAt s d) :
    let tree := (Spec.parseDigest d).1
    let sig := forsSigAddr k.val
    let want := forsSigF h sk d k
    ∃ t c, Segment h s t c ∧ c.Fits 4000000 26000000 163839 163839 ∧
      ForsTreeRegs t tree (k.val+1) (forsSigAddr (k.val+1)) ∧
      regNat t .x21 (forsRootAddr (k.val+1)) ∧
      t.pc = (if k.val+1 < 8 then 0x10dc#64 else 0x12e4#64) ∧
      MemNode t sig want.skLeaf ∧
      (∀ i : Fin 16, MemNode t (sig+16+16*i.val) (want.auth i)) ∧
      MemNode t (forsRootAddr k.val) (forsMerkle h sk tree k 16 0) ∧
      Frame s t (forsChanges k.val) := by
  dsimp only
  let tree := (Spec.parseDigest d).1
  let sig := forsSigAddr k.val
  let target := (Spec.parseDigest d).2 k
  have hK := k.isLt
  have hTarget : target < 65536 := (d.extractLsb' (64 + 16*k.val) 16).isLt
  have hSig : sig + 272 ≤ 0x2000 := by dsimp [sig, forsSigAddr]; omega
  have hAlign : sig % 8 = 0 := by dsimp [sig, forsSigAddr]; omega
  obtain ⟨h₁, hp₁, hr₁, hidx₁, hptr₁, hf₁⟩ := forsIndex h s d k sig hr hp hd
  let a := (forsIdxResult k).toState s
  have hseed : MemNode a 0 (Spec.skSeed sk) := hf₁.node (by decide) id id hm
  obtain ⟨h₂, hp₂, hr₂, hd₂, hi₂, hptr₂, hf₂⟩ :=
    pairInit h a tree k.val sig target (Spec.skSeed sk) hp₁ hr₁ hidx₁ hseed
  let b := forsPairInit.res.toState a
  obtain ⟨c, cc, h₃, hc, hpairs⟩ := forsPairs h sk tree k sig target b hTarget (by omega) hAlign hr₂ hd₂ hp₂ hi₂
  have hs₃ : MemNode c sig (forsSigF h sk d k).skLeaf := hpairs.secret (by omega)
  have hpc₃ : c.pc = 0x11fc := hpairs.pc
  have hp₃ : regNat c .x21 (forsRootAddr k.val) := hpairs.rootPtr.trans (hptr₂.trans (hptr₁.trans hptr))
  obtain ⟨h₄, hp₄, hr₄, hf₄⟩ := forsLevelsStart h c tree k.val sig target hpairs.regs hpc₃ hpairs.data.targetReg hp₃
  let e := forsLevelsInit.res.toState c
  have leaves : NodeRow e 0x20000 (2^16) (forsMerkle h sk tree k 0) := by
    intro i hi
    exact protectNode hf₄ (by omega) (by intro a ha hb hbad; omega) (hpairs.leaves i hi)
  obtain ⟨f, cf, h₅, hcf, hp₅, hr₅, hptr₅, hroot, hauth, hf₅⟩ :=
    forsLevels h sk tree k (sig+16) target hTarget (by omega) (by omega) 16 0 e rfl hp₄
      (by simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, pow_zero, Nat.div_one, show 2^16/2 = 32768 by decide] using hr₄) leaves
  obtain ⟨h₆, hr₆, hp₆, hptr₆, hm₆, hf₆⟩ :=
    forsRootCommit h f tree k (sig+16+256) hp₅ hr₅ hptr₅ _ hroot
  let t := forsRootSave.res.toState f
  have sigEq : sig+16+256 = forsSigAddr (k.val+1) := by dsimp [sig, forsSigAddr]; omega
  rw [sigEq] at hr₆
  have hs₅ : MemNode f sig (forsSigF h sk d k).skLeaf :=
    protectNode hf₅ (by omega) (by intro a ha hb hh; omega)
      (protectNode hf₄ (by omega) (by intro a ha hb hh; omega) hs₃)
  have save {i : Nat} {n : Node} (hi : sig ≤ i) (hj : i+8 < sig+272)
      (hm : MemNode f i n) : MemNode t i n :=
    protectNode hf₆ (by omega) (by intro a ha hb hh; dsimp only [inNode] at hh; omega) hm
  refine ⟨t, _, (((((h₁.trans h₂).trans h₃).trans h₄).trans h₅).trans h₆),
    ?_, hr₆, hptr₆, hp₆, save (by omega) (by omega) hs₅,
    ?_, hm₆, ?_⟩
  · obtain ⟨hs₁, hc₁, hb₁, hq₁⟩ := hc
    obtain ⟨hs₂, hc₂, hb₂, hq₂⟩ := hcf
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · intro i
    have := i.isLt
    exact save (by omega) (by omega) (hauth i (by omega))
  · apply (hf₁.weaken (fun _ hz => hz.elim)).trans
    apply (hf₂.weaken (fun _ hh => Or.inl hh)).trans
    apply (hpairs.frame.weaken ?_).trans
    apply (hf₄.weaken (fun _ hh => Or.inl hh)).trans
    apply (hf₅.weaken ?_).trans (hf₆.weaken ?_)
    all_goals intro a ha; dsimp only [forsChanges, forsSigAddr, forsRootAddr, inNode, sig] at *; omega

private structure ForestInv (h : Hash) (sk : SecretKey) (d : BitVec 256) (r : Node)
    (k : Nat) (s : MachineState) : Prop where
  regs : ForsTreeRegs s (Spec.parseDigest d).1 k (forsSigAddr k)
  rootPtr : regNat s .x21 (forsRootAddr k)
  pc : s.pc = if k < 8 then 0x10dc#64 else 0x12e4#64
  seed : MemNode s 0 (Spec.skSeed sk)
  digest : DigestAt s d
  rand : MemNode s 128 r
  leaf : ∀ i : Fin 8, i.val < k → MemNode s (forsSigAddr i.val) (forsSigF h sk d i).skLeaf
  auth : ∀ (i : Fin 8) (j : Fin 16), i.val < k →
    MemNode s (forsSigAddr i.val + 16 + 16*j.val) ((forsSigF h sk d i).auth j)
  roots : ∀ i : Fin 8, i.val < k →
    MemNode s (forsRootAddr i.val) (forsMerkle h sk (Spec.parseDigest d).1 i 16 0)

private theorem forest (h : Hash) (sk : SecretKey) (s : MachineState) (d : BitVec 256) (r : Node)
    (he : ForsEntry s (Spec.parseDigest d).1) (hm : MemNode s 0 (Spec.skSeed sk))
    (hd : DigestAt s d) (hr : MemNode s 128 r) :
    ∃ t c, Segment h s t c ∧ c.Fits 32000000 208000000 1310712 1310712 ∧ ForestInv h sk d r 8 t := by
  have step (k : Nat) (a : MachineState) (hk : k < 8) (ha : ForestInv h sk d r k a) :
      ∃ t c, Segment h a t c ∧ c.Fits 4000000 26000000 163839 163839 ∧ ForestInv h sk d r (k+1) t := by
    let i : Fin 8 := ⟨k, hk⟩
    have hp := ha.pc
    rw [if_pos hk] at hp
    obtain ⟨t, c, ht, hc, hregs, hptr, hpc, hleaf, hauth, hroot, hf⟩ :=
      forestTree h sk a d i hp ha.regs ha.rootPtr ha.seed ha.digest
    obtain ⟨hseed, hdigest⟩ := seedAndDigest hf ha.seed ha.digest
      (by intro addr hh; dsimp only [forsChanges, forsSigAddr, forsRootAddr, inNode, i]; omega)
    have hKeep {base : Nat} {n : Node} (hbase : base + 8 < 2 ^ 64)
        (hn : ∀ addr, base ≤ addr → addr ≤ base+8 → ¬ forsChanges k addr) (hm : MemNode a base n) :
        MemNode t base n := protectNode hf hbase hn hm
    refine ⟨t, c, ht, hc, hregs, hptr, hpc, hseed, hdigest, ?_, ?_, ?_, ?_⟩
    · exact hKeep (by decide)
        (by intro a ha hb; dsimp only [forsChanges, forsSigAddr, forsRootAddr, inNode] at *; omega) ha.rand
    · intro j hj
      by_cases her : j.val = k
      · have : j = i := Fin.ext her
        subst j
        exact hleaf
      have := j.isLt
      exact hKeep (by dsimp only [forsSigAddr]; omega)
        (by intro a ha hb; dsimp only [forsChanges, forsSigAddr, forsRootAddr, inNode] at *; omega)
        (ha.leaf j (by omega))
    · intro j w hj
      by_cases her : j.val = k
      · have : j = i := Fin.ext her
        subst j
        exact hauth w
      have := j.isLt
      have := w.isLt
      exact hKeep (by dsimp only [forsSigAddr]; omega)
        (by intro a ha hb; dsimp only [forsChanges, forsSigAddr, forsRootAddr, inNode] at *; omega)
        (ha.auth j w (by omega))
    · intro j hj
      by_cases her : j.val = k
      · have : j = i := Fin.ext her
        subst j
        exact hroot
      have := j.isLt
      exact hKeep (by dsimp only [forsRootAddr]; omega)
        (by intro a ha hb; dsimp only [forsChanges, forsSigAddr, forsRootAddr, inNode] at *; omega)
        (ha.roots j (by omega))
  obtain ⟨hp, h5, h8, h9, h18, h19, h20, h21, h25⟩ := he
  exact countedLoop h (ForestInv h sk d r) 4000000 26000000 163839 163839 step s
    ⟨⟨h5, h8, h9, h18, h19, h20, h25⟩, h21, hp, hm, hd, hr,
      fun i hi => by omega, fun _ _ hi => by omega, fun i hi => by omega⟩

/-- State at the first hypertree layer, with all FORS signature slots filled. -/
structure ForestExit (h : Hash) (sk : SecretKey) (d : BitVec 256) (r : Node) (s : MachineState) : Prop where
  pc : s.pc = 0x134c
  x5 : s.getReg .x5 = 0
  x8 : s.getReg .x8 = 0x2000
  x9 : s.getReg .x9 = 0x2200
  x18 : s.getReg .x18 = (Spec.parseDigest d).1
  x19 : s.getReg .x19 = 0
  x20 : s.getReg .x20 = 0x910
  x25 : s.getReg .x25 = 0x10000
  seed : MemNode s 0 (Spec.skSeed sk)
  child : MemNode s 0x2240 (Spec.forsRootF h sk (Spec.parseDigest d).1)
  rand : MemNode s 128 r
  leaf : ∀ i : Fin 8, MemNode s (forsSigAddr i.val) (forsSigF h sk d i).skLeaf
  auth : ∀ (i : Fin 8) (j : Fin 16),
    MemNode s (forsSigAddr i.val + 16 + 16*j.val) ((forsSigF h sk d i).auth j)

theorem forsExecution (h : Hash) (sk : SecretKey) (s : MachineState) (d : BitVec 256) (r : Node)
    (he : ForsEntry s (Spec.parseDigest d).1) (hm : MemNode s 0 (Spec.skSeed sk))
    (hd : DigestAt s d) (hr : MemNode s 128 r) :
    ∃ t c, Segment h s t c ∧ c.Fits 32000126 208000515 1310715 1310713 ∧ ForestExit h sk d r t := by
  obtain ⟨a, ca, hsa, hca, ha⟩ := forest h sk s d r he hm hd hr
  let roots (k : Fin 8) := forsMerkle h sk (Spec.parseDigest d).1 k 16 0
  let q := reqForsCompress (a.getReg .x18) roots
  let b := forsCompressSetup.res.toState a
  let ans := h q
  let c := writeHash b ans
  let t := htEntrySetup.res.toState c
  have hb : Segment h a b ⟨113, 113, 0, 0⟩ :=
    Segment.ordinary h (forsCompressSetup_steps ha.pc ha.regs.x8 ha.regs.x9)
  have hsc : Segment h b c ⟨1, 390, 3, 1⟩ :=
    forsCompressSetup_hash h a roots ha.regs.x5 (fun i => ha.roots i i.isLt)
  have hst : Segment h c t ⟨2, 2, 0, 0⟩ :=
    Segment.ordinary h (hashBasesSteps htEntrySetup (by rfl) (by rfl) (by rfl) trivial)
  have hframe : Frame a t (fun addr => 0x2000 ≤ addr ∧ addr < 0x2260) := by
    intro addr haddr hout
    change (writeHash b ans).getMem _ = _
    rw [writeHash_getMem, show b.getReg .x12 = 0x2240 by rfl]
    have far (i : Nat) (hi : 0x2240 ≤ i ∧ i < 0x2260) :
        BitVec.ofNat 64 addr ≠ BitVec.ofNat 64 i :=
      word_neNat haddr (by omega) (by omega)
    change (if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2258 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2250 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2248 then _ else
      if BitVec.ofNat 64 addr = BitVec.ofNat 64 0x2240 then _ else _) = _
    rw [if_neg (far 0x2258 (by decide)), if_neg (far 0x2250 (by decide)),
      if_neg (far 0x2248 (by decide)), if_neg (far 0x2240 (by decide))]
    apply Result.toState_getMem_frame
    intro p hp
    simp only [forsCompressSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (apply word_neNat haddr (by decide); omega)
  have hroot : MemNode t 0x2240 (Spec.forsRootF h sk (Spec.parseDigest d).1) := by
    have hq : q = reqForsCompress (Spec.parseDigest d).1 roots := by
      unfold q
      rw [ha.regs.x18]
    have heq : loNode ans = Spec.forsRootF h sk (Spec.parseDigest d).1 :=
      congrArg (fun q' => loNode (h q')) hq
    rw [← heq]
    have hmem (addr : Word) : t.getMem addr = (writeHash b ans).getMem addr := rfl
    constructor
    · change t.getMem 0x2240 = _
      rw [hmem, writeHash_getMem, show b.getReg .x12 = 0x2240 by rfl]
      rfl
    · change t.getMem 0x2248 = _
      rw [hmem, writeHash_getMem, show b.getReg .x12 = 0x2240 by rfl]
      rfl
  refine ⟨t, _, ((hsa.trans hb).trans hsc).trans hst, ?_,
    ⟨rfl, ha.regs.x5, rfl, rfl, ha.regs.x18, rfl, ha.regs.x20, rfl,
      protectNode hframe (by decide) (by omega) ha.seed, hroot,
      protectNode hframe (by decide) (by omega) ha.rand, ?_, ?_⟩⟩
  · obtain ⟨hs, hc, hb, hq⟩ := hca
    exact ⟨by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega,
      by dsimp [Cost.add]; omega, by dsimp [Cost.add]; omega⟩
  · intro i
    have := i.isLt
    exact protectNode hframe (by dsimp only [forsSigAddr]; omega)
      (by intro a ha hb; dsimp only [forsSigAddr] at *; omega) (ha.leaf i i.isLt)
  · intro i j
    have := i.isLt
    have := j.isLt
    exact protectNode hframe (by dsimp only [forsSigAddr]; omega)
      (by intro a ha hb; dsimp only [forsSigAddr] at *; omega) (ha.auth i j i.isLt)

end ShrincsGolfCandidate.V1.SignForsRefinement
