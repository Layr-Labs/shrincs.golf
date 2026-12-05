import ShrincsGolfCandidate.V3.SignHtXmss
import ShrincsGolfCandidate.V3.SignBgsSignature

set_option Elab.async false

namespace ShrincsGolfCandidate.V3.SignHtRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon
open Requests Digits BgsCode SignBgsLeaves SignBgsSignature SignHtGrind SignHtXmss

/-! ### Alternating WOTS Chain Step (`0x1e18..0x1e88`) -/

shrincs_block wotsLinkRequest := pathRun {} Images.signImage 0 23 0x1e18 hashBases
shrincs_block wotsLinkReturn := pathRun {} Images.signImage 0x1db0 8 0x1e70 hashBases

private def wotsLinkSavedRegs : List Reg := [.x13, .x19, .x20, .x22, .x23]

private def WotsLinkStable (s t : MachineState) : Prop :=
  ∀ r ∈ wotsLinkSavedRegs, t.getReg r = s.getReg r

private theorem WotsLinkStable.trans {s t u : MachineState} (h : WotsLinkStable s t)
    (h' : WotsLinkStable t u) : WotsLinkStable s u :=
  fun r hr => (h' r hr).trans (h r hr)

structure WotsLinkReady (l : Fin 4) (tree : Word) (lf chain step : Nat)
    (cur : Node129) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  leafReg : s.getReg .x18 = BitVec.ofNat 64 lf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 chain
  stepReg : s.getReg .x14 = BitVec.ofNat 64 step
  currentLo : s.getReg .x26 = cur.1
  currentHi : s.getReg .x27 = cur.2.1
  currentTop : s.getReg .x15 = topBit64 cur.2.2
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def wotsLinkHeader (l f c st : Word) : Word :=
  24 ||| (l <<< 8) ||| (f <<< 12) ||| (c <<< 24) ||| (st <<< 32)

private theorem wotsLinkHeader_eq (l f c st : Nat)
    (hl : l < 4) (hf : f < 4096) (hc : c < 22) (hs : st < 74) :
    wotsLinkHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c)
      (BitVec.ofNat 64 st) = w0WotsStep l f c st := by
  have ha : 24 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 24 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hd : 24 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 < 2 ^ 32 := by omega
  have he : 24 + l * 2 ^ 8 + f * 2 ^ 12 + c * 2 ^ 24 + st * 2 ^ 32 < 2 ^ 40 := by omega
  change (((BitVec.ofNat 64 24 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 f <<< 12)) |||
    (BitVec.ofNat 64 c <<< 24)) ||| (BitVec.ofNat 64 st <<< 32) = _
  rw [word_or_shift 24 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ f 12 ha (hb.trans (by decide)), word_or_shift _ c 24 hb (hd.trans (by decide)),
    word_or_shift _ st 32 hd (he.trans (by decide))]
  unfold w0WotsStep
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (hc.trans (by decide : 22 < 256)), Nat.mod_eq_of_lt (hs.trans (by decide : 74 < 256))]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm c, Nat.mul_comm st]

private theorem wotsLinkRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsLinkRequest.res.toState s) (0x2000 + 8 * i.val)
      (![wotsLinkHeader (s.getReg .x8) (s.getReg .x18) (s.getReg .x21) (s.getReg .x14),
        s.getReg .x9, s.getReg .x26, s.getReg .x27, 0, 0, s.getReg .x15, 0] i) := by
  fin_cases i <;> rfl

private abbrev linkScratch (a : Nat) := (0x2000 ≤ a ∧ a < 0x2040) ∨ (0x2200 ≤ a ∧ a < 0x2220)

/-- Hash a WOTS chain link with alternating 128/129-bit top masking and return to capture test. -/
theorem wotsLink_steps (h : Hash) (l : Fin 4) (tree : Word) (lf chain step : Nat) (cur : Node129)
    (s : MachineState) (hpc : s.pc = 0x1e18) (hs : WotsLinkReady l tree lf chain step cur s)
    (hl : lf < 4096) (hc : chain < 22) (hstep : step < 74) :
    ∃ t c, Segment h s t c ∧ c.Fits 29 158 1 1 ∧ t.pc = 0x1db0 ∧
      WotsLinkReady l tree lf chain (step + 1) (stepNode (step + 1) (h (reqWotsStep l.val lf chain step tree cur))) t ∧
      WotsLinkStable s t ∧ Frame s t linkScratch := by
  let pre := wotsLinkRequest.res.toState s
  let q := reqWotsStep l.val lf chain step tree cur
  let post := writeHash pre (h q)
  let t := wotsLinkReturn.res.toState post
  have hp := Segment.ordinary h (hashBasesSteps wotsLinkRequest hpc hs.inputBase hs.outputBase trivial)
  have he : Segment h pre post ⟨1, 130, 1, 1⟩ := by
    apply Segment.hash h (blocks_ecall wotsLinkRequest s trivial rfl) (by rfl)
    · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
    · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
      intro i
      have hw := wotsLinkRequest_words s i
      rw [hs.layer, hs.leafReg, hs.chainReg, hs.stepReg, hs.treeReg, hs.currentLo, hs.currentHi, hs.currentTop,
        wotsLinkHeader_eq _ _ _ _ l.isLt hl hc hstep] at hw
      exact hw
  have ht := Segment.ordinary h (hashBasesSteps wotsLinkReturn (s := post) (by rfl) (by rfl) (by rfl) trivial)
  have hpFrame : Frame s pre linkScratch :=
    Frame.of_constant_writes s wotsLinkRequest.res linkScratch (by decide +kernel)
  have heFrame : Frame pre post linkScratch := by
    apply Frame.of_hash
    intro i
    change linkScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
    fin_cases i <;> decide
  have hstep1 : s.getReg .x14 + 1 = BitVec.ofNat 64 (step + 1) := by
    rw [hs.stepReg]; exact word_addNat step 1
  have hlo : (stepNode (step + 1) (h q)).1 = (h q).extractLsb' 0 64 := by
    unfold stepNode; split_ifs <;> rfl
  have hhi : (stepNode (step + 1) (h q)).2.1 = (h q).extractLsb' 64 64 := by
    unfold stepNode; split_ifs <;> rfl
  refine ⟨t, _, (hp.trans he).trans ht, by decide, rfl,
    ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hstep1, hlo.symm, hhi.symm, ?_, rfl, rfl⟩,
    ?_, hpFrame.trans heFrame⟩
  · change (((h q).extractLsb' 128 64 &&& (s.getReg .x14 + 1)) &&& 1#64) = topBit64 (stepNode (step + 1) (h q)).2.2
    rw [hstep1]
    exact altTopWord (h q) (step + 1) (by omega)
  · intro r hr
    simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ### Two-Seed WOTS PRF (`0x1d14..0x1db0`) -/

shrincs_block wotsChainParity := symRunAux {} (signSlice 0x1d14 2) 0x1d14 2 SymState.init
shrincs_block wotsPrfRequest := pathRun {} Images.signImage 0 24 0x1d1c hashBases
shrincs_block wotsPrfStoreEven := pathRun {} Images.signImage 0x1da4 9 0x1d78 hashBases
shrincs_block wotsPrfLoadOdd := pathRun {} Images.signImage 0x1da4 4 0x1d98 SymState.init
shrincs_block wotsSeedFinish := pathRun {} Images.signImage 0x1db0 4 0x1da4 SymState.init

structure WotsPrfRegs (l : Fin 4) (tree : Word) (lf p : Nat) (s : MachineState) : Prop where
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  leafReg : s.getReg .x18 = BitVec.ofNat 64 lf
  chainReg : s.getReg .x21 = BitVec.ofNat 64 p
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

private def wotsPrfHeader (l f c : Word) : Word :=
  5 ||| (l <<< 8) ||| (f <<< 12) ||| ((c >>> 1) <<< 24)

private theorem wotsPrfHeader_eq (l f c : Nat) (hl : l < 4) (hf : f < 4096) (hc : c < 22) :
    wotsPrfHeader (BitVec.ofNat 64 l) (BitVec.ofNat 64 f) (BitVec.ofNat 64 c) = w0PrfWots l f (c / 2) := by
  have ha : 5 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb : 5 + l * 2 ^ 8 + f * 2 ^ 12 < 2 ^ 24 := by omega
  have hd : 5 + l * 2 ^ 8 + f * 2 ^ 12 + (c / 2) * 2 ^ 24 < 2 ^ 32 := by omega
  unfold wotsPrfHeader
  rw [word_ushift_ofNat c 1 (hc.trans (by decide))]
  change ((BitVec.ofNat 64 5 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 f <<< 12)) |||
    (BitVec.ofNat 64 (c / 2) <<< 24) = _
  rw [word_or_shift 5 l 8 (by decide) (ha.trans (by decide)),
    word_or_shift _ f 12 ha (hb.trans (by decide)),
    word_or_shift _ (c / 2) 24 hb (hd.trans (by decide))]
  unfold w0PrfWots
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt (show c / 2 < 256 by omega)]
  simp only [Nat.mul_comm l, Nat.mul_comm f, Nat.mul_comm (c / 2)]

private theorem wotsPrfRequest_words (s : MachineState) (i : Fin 8) :
    MemWord (wotsPrfRequest.res.toState s) (0x2000 + 8 * i.val)
      (![wotsPrfHeader (s.getReg .x8) (s.getReg .x18) (s.getReg .x21), s.getReg .x9,
        s.getMem 0, s.getMem 8, 0, 0, 0, 0] i) := by
  fin_cases i <;> rfl

abbrev wotsPrfScratch (a : Nat) : Prop := (0x2000 ≤ a ∧ a < 0x2220) ∨ a = 0x24d0 ∨ a = 0x24d8

private theorem wotsChainParity_pc (s : MachineState) (chain : Nat)
    (hc : s.getReg .x21 = BitVec.ofNat 64 chain) (hb : chain < 22) :
    (wotsChainParity.res.toState s).pc = if chain % 2 = 0 then 0x1d1c else 0x1d98 := by
  change (if (s.getReg .x21 &&& 1#64) != 0#64 then (0x1d98 : Word) else 0x1d1c) = _
  have hm := htLeafWord chain (hb.trans (by decide)) 1 (by decide)
  have he : BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 := by decide
  rw [he] at hm
  rw [hc, hm]
  by_cases h0 : chain % 2 = 0
  · simp [h0]
  · have h1 : chain % 2 = 1 := by omega
    simp [h0, h1]

set_option maxRecDepth 8192 in
/-- Derive the 128-bit WOTS secret seed for `chain`, calling `PRF_WOTS` on even chains and
reusing the cached odd seed at `0x24d0..0x24d8` on odd chains. -/
theorem wotsPrfInit (h : Hash) (l : Fin 4) (tree : Word) (lf chain : Nat)
    (seed : Node) (s : MachineState) (hp : s.pc = 0x1d14)
    (hs : WotsPrfRegs l tree lf chain s) (hl : lf < 4096) (hc : chain < 22)
    (hk : MemNode s 0 seed) (hw : s.getReg .x22 = BitVec.ofNat 64 (htW l))
    (hodd : chain % 2 = 1 → MemNode s 0x24d0 (node129To128 (Spec.wotsSkF h seed l tree lf chain))) :
    let node := Spec.wotsSkF h seed l tree lf chain
    let qn := if chain % 2 = 0 then 1 else 0
    ∃ t c, Segment h s t c ∧ c.Fits 36 165 qn qn ∧ t.pc = 0x1db0 ∧
      WotsLinkReady l tree lf chain 0 node t ∧
      t.getReg .x13 = BitVec.ofNat 64 (htW l - 1) ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
      t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x20 = s.getReg .x20 ∧
      (chain % 2 = 0 → MemNode t 0x24d0 (node129To128 (Spec.wotsSkF h seed l tree lf (chain + 1)))) ∧
      Frame s t wotsPrfScratch := by
  let b := wotsChainParity.res.toState s
  have hbSeg : Segment h s b ⟨2, 2, 0, 0⟩ := Segment.ordinary h (signBlockSteps wotsChainParity (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpb := wotsChainParity_pc s chain hs.chainReg hc
  have hlim (u : MachineState) (hu : u.getReg .x22 = s.getReg .x22) :
      u.getReg .x22 + (-1 : Word) = BitVec.ofNat 64 (htW l - 1) := by
    rw [hu, hw]; fin_cases l <;> decide
  by_cases hev : chain % 2 = 0
  · let q := reqPrfWots l.val lf (chain / 2) tree seed
    let ans := h q
    let pre := wotsPrfRequest.res.toState b
    let post := writeHash pre ans
    let mid := wotsPrfStoreEven.res.toState post
    let t := wotsSeedFinish.res.toState mid
    have hpre := Segment.ordinary h (hashBasesSteps wotsPrfRequest (hpb.trans (if_pos hev)) hs.inputBase hs.outputBase trivial)
    have hecall : Segment h pre post ⟨1, 130, 1, 1⟩ := by
      apply Segment.hash h (blocks_ecall wotsPrfRequest b trivial rfl) (by rfl)
      · exact hashArgumentsValid_one (by rfl) (by rfl) (by rfl : _ = 0x2200#64) (by decide) (by decide)
      · apply hashInput_one (a := 0x2000) (by rfl) (by rfl) (by decide) (by decide)
        intro i
        have hwi := wotsPrfRequest_words b i
        have hk0 : b.getMem 0 = seed.1 := hk.1
        have hk1 : b.getMem 8 = seed.2 := hk.2
        rw [show b.getReg .x8 = _ from hs.layer, show b.getReg .x18 = _ from hs.leafReg,
          show b.getReg .x21 = _ from hs.chainReg, show b.getReg .x9 = _ from hs.treeReg,
          hk0, hk1, wotsPrfHeader_eq _ _ _ l.isLt hl hc] at hwi
        exact hwi
    have hst := Segment.ordinary h (hashBasesSteps wotsPrfStoreEven (s := post) (by rfl) (by rfl) (by rfl) trivial)
    have hfin := Segment.ordinary h (blockSteps wotsSeedFinish (s := mid) rfl trivial)
    have hf1 : Frame b pre wotsPrfScratch :=
      Frame.of_constant_writes b wotsPrfRequest.res wotsPrfScratch (by decide +kernel)
    have hf2 : Frame pre post wotsPrfScratch := by
      apply Frame.of_hash; intro i
      change wotsPrfScratch ((0x2200 : Word) + BitVec.ofNat 64 (8 * i.val)).toNat
      fin_cases i <;> decide
    have hf3 : Frame post mid wotsPrfScratch :=
      Frame.of_constant_writes post wotsPrfStoreEven.res wotsPrfScratch (by decide +kernel)
    have hsk0 : Spec.wotsSkF h seed l tree lf chain = node128To129 (loNode ans) := by
      unfold Spec.wotsSkF; dsimp only; rw [if_pos hev]
    have hsk1 : node129To128 (Spec.wotsSkF h seed l tree lf (chain + 1)) = hiNode ans := by
      unfold Spec.wotsSkF; dsimp only
      have hd : (chain + 1) / 2 = chain / 2 := by omega
      have hm : ¬ ((chain + 1) % 2 = 0) := by omega
      rw [hd, if_neg hm]; rfl
    have hready : WotsLinkReady l tree lf chain 0 (Spec.wotsSkF h seed l tree lf chain) t := by
      rw [hsk0]
      exact ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨t, _, (((hbSeg.trans hpre).trans hecall).trans hst).trans hfin, ?_, rfl, hready,
      hlim mid rfl, rfl, rfl, rfl, rfl, ?_, (hf1.trans hf2).trans hf3⟩
    · simp only [if_pos hev]; decide
    · intro _; rw [hsk1]; exact ⟨rfl, rfl⟩
  · have hodd' : chain % 2 = 1 := by omega
    have hmem := hodd hodd'
    let mid := wotsPrfLoadOdd.res.toState b
    let t := wotsSeedFinish.res.toState mid
    have hld := Segment.ordinary h (blockSteps wotsPrfLoadOdd (hpb.trans (if_neg hev)) trivial)
    have hfin := Segment.ordinary h (blockSteps wotsSeedFinish (s := mid) rfl trivial)
    have htop0 : (Spec.wotsSkF h seed l tree lf chain).2.2 = 0#1 := Spec.wotsSkF_top ..
    have hready : WotsLinkReady l tree lf chain 0 (Spec.wotsSkF h seed l tree lf chain) t :=
      ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, rfl, hmem.1, hmem.2,
        by change 0#64 = topBit64 _; rw [htop0]; rfl, hs.inputBase, hs.outputBase⟩
    refine ⟨t, _, (hbSeg.trans hld).trans hfin, ?_, rfl, hready,
      hlim mid rfl, rfl, rfl, rfl, rfl, fun h0 => False.elim (hev h0), Frame.refl _ _⟩
    simp only [if_neg hev]; decide

/-! ### XMSS Init (`0x1cd8..0x1d08`) -/

private def xmssInitSig (l : Fin 4) : SymState :=
  { SymState.init with regs := RegFile.init.set .x8 (.c (BitVec.ofNat 64 l.val)) }

shrincs_block xmssInit0 := pathRun {} Images.signImage 0x1d08 15 0x1cd8 (xmssInitSig 0)
shrincs_block xmssInit1 := pathRun {} Images.signImage 0x1d08 15 0x1cd8 (xmssInitSig 1)
shrincs_block xmssInit2 := pathRun {} Images.signImage 0x1d08 15 0x1cd8 (xmssInitSig 2)
shrincs_block xmssInit3 := pathRun {} Images.signImage 0x1d08 15 0x1cd8 (xmssInitSig 3)

private def xmssInitResult (l : Fin 4) : Result :=
  ![xmssInit0.res, xmssInit1.res, xmssInit2.res, xmssInit3.res] l

private theorem xmssInit_checked (l : Fin 4) :
    pathRun {} Images.signImage 0x1d08 15 0x1cd8 (xmssInitSig l) = some (xmssInitResult l) := by
  fin_cases l
  · exact xmssInit0
  · exact xmssInit1
  · exact xmssInit2
  · exact xmssInit3

private theorem xmssInit_state (l : Fin 4) (s : MachineState) (hp : s.pc = 0x1cd8)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val) : (xmssInitSig l).toState s 0x1cd8 = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hl.symm

structure XmssLeavesReady (l : Fin 4) (tree : Word) (i target : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1d08
  layer : s.getReg .x8 = BitVec.ofNat 64 l.val
  treeReg : s.getReg .x9 = tree
  index : s.getReg .x18 = BitVec.ofNat 64 i
  count : s.getReg .x19 = BitVec.ofNat 64 (htN l)
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  width : s.getReg .x22 = BitVec.ofNat 64 (htW l)
  chains : s.getReg .x23 = BitVec.ofNat 64 (htL l)
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200

/-- Save the accepted WOTS counter, zero `wotsBitPos` at `0x24c8`, and initialize XMSS leaf generation. -/
theorem xmssInit_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target ctr : Nat) (child : Node) (hs : WotsFound h l tree target ctr child s) :
    let t := (xmssInitResult l).toState s
    Steps Images.signImage s 12 12 t ∧ XmssLeavesReady l tree 0 target t ∧
      MemWord t (0x23e0 + 8 * l.val) (BitVec.ofNat 64 ctr) ∧ MemWord t 0x24c8 0 ∧
      Frame s t (fun a => a = 0x23e0 + 8 * l.val ∨ a = 0x24c8) := by
  have hob : (xmssInitResult l).obligs s := by fin_cases l <;> trivial
  have hstep := (pathRun_sound {} Images.signImage 0x1d08 s _ _ _ _ (xmssInit_checked l)
    ((Oblig.all_iff s _).mp hob)).1
  rw [xmssInit_state l s hs.pc hs.params.layer] at hstep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · fin_cases l <;> exact hstep
  · fin_cases l <;> exact ⟨rfl, rfl, hs.treeReg, rfl, hs.params.count, hs.leafMem,
      hs.params.widthMem, hs.params.chains, hs.inputBase, hs.outputBase⟩
  · fin_cases l <;> exact hs.counter
  · fin_cases l <;> rfl
  · apply Frame.of_constant_writes
    fin_cases l <;> decide +kernel

/-! ### WOTS Compress (`0x1eac..0x1f24`, `w46 = 0`) -/

private def compressEntry (l : Fin 4) : SymState :=
  { hashBases with regs := hashBases.regs.set .x23 (.c (BitVec.ofNat 64 (htL l))) }

private theorem compressEntry_toState (s : MachineState) (l : Fin 4) (hp : s.pc = 0x1eac)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (htL l)) :
    (compressEntry l).toState s 0x1eac = s := by
  rw [← hp]
  apply MachineState.ext' <;> try rfl
  funext r
  cases r
  all_goals first | rfl | exact hi.symm | exact ho.symm | exact hn.symm

set_option maxRecDepth 8192 in
shrincs_block compress0 := pathRun {} Images.signImage 0 600 0x1eac (compressEntry 0)
set_option maxRecDepth 8192 in
shrincs_block compress1 := pathRun {} Images.signImage 0 600 0x1eac (compressEntry 1)
set_option maxRecDepth 8192 in
shrincs_block compress2 := pathRun {} Images.signImage 0 600 0x1eac (compressEntry 2)
set_option maxRecDepth 8192 in
shrincs_block compress3 := pathRun {} Images.signImage 0 600 0x1eac (compressEntry 3)

private def compressResult (l : Fin 4) : Result :=
  ![compress0.res, compress1.res, compress2.res, compress3.res] l

private theorem compress_checked (l : Fin 4) :
    pathRun {} Images.signImage 0 600 0x1eac (compressEntry l) = some (compressResult l) := by
  fin_cases l
  · exact compress0
  · exact compress1
  · exact compress2
  · exact compress3

private def compressHeader (layer leaf : Word) : Word :=
  28 ||| (layer <<< 8) ||| (leaf <<< 12)

private theorem compressHeader_eq (layer leaf : Nat) (hl : layer < 4) (hf : leaf < 4096) :
    compressHeader (BitVec.ofNat 64 layer) (BitVec.ofNat 64 leaf) = w0WotsCompress layer leaf := by
  have hlo : 28 + layer * 2 ^ 8 < 2 ^ 12 := by omega
  have hhi : 28 + layer * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  change (BitVec.ofNat 64 28 ||| (BitVec.ofNat 64 layer <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12) = _
  rw [word_or_shift 28 layer 8 (by decide) (hlo.trans (by decide)),
    word_or_shift _ leaf 12 hlo (hhi.trans (by decide))]
  unfold w0WotsCompress
  rw [Nat.mod_eq_of_lt (hl.trans (by decide : 4 < 16)), Nat.mod_eq_of_lt hf]
  simp only [Nat.mul_comm layer, Nat.mul_comm leaf]

private def compressWords (l : Fin 4) (s : MachineState) (i : Fin 48) : Word :=
  if i.val = 0 then compressHeader (s.getReg .x8) (s.getReg .x18)
  else if i.val = 1 then s.getReg .x9
  else if i.val < 2 + 2 * htL l then
    s.getMem (BitVec.ofNat 64 (0x3800 + 8 * (i.val - 2)))
  else 0

set_option maxHeartbeats 1500000 in
private theorem compressResult_words (l : Fin 4) (s : MachineState) (i : Fin 48) :
    MemWord ((compressResult l).toState s) (0x2000 + 8 * i.val) (compressWords l s i) := by
  fin_cases l <;> fin_cases i <;> rfl

private theorem compressWords_eq (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : wotsTopMask ends = 0#64) :
    Requests.packWords 48 (compressWords l s) =
      (reqWotsCompress (htL l) (htL_le_22 l) l.val leaf tree ends).2 := by
  unfold reqWotsCompress qBlock6
  congr 1
  funext i
  unfold compressWords
  split
  · rw [hLayer, hLeaf, compressHeader_eq _ _ l.isLt hl]
  · split
    · exact hTree
    · split
      · rename_i hi
        let j : Fin (htL l) := ⟨(i.val - 2) / 2, by omega⟩
        have hmem := hm j
        split
        · have ha : 0x3800 + 8 * (i.val - 2) = 0x3800 + 16 * j.val := by dsimp [j]; omega
          rw [ha]; exact hmem.1
        · have ha : 0x3800 + 8 * (i.val - 2) = 0x3800 + 16 * j.val + 8 := by dsimp [j]; omega
          rw [ha]; exact hmem.2
      · split
        · exact htop.symm
        · rfl

private abbrev wotsCompressWrites (a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2180) ∨ (0x2200 ≤ a ∧ a < 0x2220)

private def xmssLeafRegs : List Reg := [.x3, .x8, .x9, .x18, .x19, .x20, .x31]

/-- Zero-pad the narrow WOTS endpoints to six blocks (`w46 = 0`) and issue the leaf compression query. -/
theorem wotsCompress_steps (h : Hash) (l : Fin 4) (leaf : Nat) (tree : Word) (s : MachineState)
    (hp : s.pc = 0x1eac)
    (hLayer : s.getReg .x8 = BitVec.ofNat 64 l.val) (hLeaf : s.getReg .x18 = BitVec.ofNat 64 leaf)
    (hTree : s.getReg .x9 = tree) (hl : leaf < 4096)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (htL l))
    (ends : Fin (htL l) → Node129) (hm : ∀ i : Fin (htL l), MemNode s (0x3800 + 16 * i.val) (node129To128 (ends i)))
    (htop : wotsTopMask ends = 0#64) :
    let query := reqWotsCompress (htL l) (htL_le_22 l) l.val leaf tree ends
    let t := writeHash ((compressResult l).toState s) (h query)
    ∃ c, Segment h s t c ∧ c.Fits 601 1380 6 1 ∧ t.pc = 0x1f24 ∧ MemNode t 0x2200 (loNode (h query)) ∧
      (∀ r ∈ xmssLeafRegs, t.getReg r = s.getReg r) ∧ Frame s t wotsCompressWrites := by
  dsimp only
  let pre := (compressResult l).toState s
  let query := reqWotsCompress (htL l) (htL_le_22 l) l.val leaf tree ends
  have hobl : (compressResult l).obligs s := by fin_cases l <;> trivial
  have hrun := pathRun_sound {} Images.signImage 0 s _ _ _ _ (compress_checked l)
    ((Oblig.all_iff s _).mp hobl)
  have hecall : fetch Images.signImage pre = some (.base .ECALL) :=
    hrun.2.2 (by fin_cases l <;> rfl)
  have hcut := hrun.1
  rw [compressEntry_toState s l hp hi ho hn] at hcut
  have h10 : pre.getReg .x10 = 0x2000#64 := by fin_cases l <;> rfl
  have h11 : pre.getReg .x11 = 384#64 := by fin_cases l <;> rfl
  have h12 : pre.getReg .x12 = 0x2200#64 := by fin_cases l <;> rfl
  have hcall : Segment h pre (writeHash pre (h query)) ⟨1, 780, 6, 1⟩ := by
    apply Segment.hash h hecall (by fin_cases l <;> rfl)
    · simp only [hashArgumentsValid, h10, h11, h12]; decide
    · rw [hashInput_six h10 h11 _ (compressResult_words l s)]
      exact congrArg (fun bytes : Bytes 384 => (⟨5, bytes⟩ : Query))
        (compressWords_eq l leaf tree s hLayer hLeaf hTree hl ends hm htop)
  have hf : Frame s pre wotsCompressWrites := by
    apply Frame.of_constant_writes; fin_cases l <;> decide +kernel
  have he : Frame pre (writeHash pre (h query)) wotsCompressWrites := by
    apply Frame.of_hash; rw [h12]; intro i; fin_cases i <;> decide
  refine ⟨_, (Segment.ordinary h hcut).trans hcall, by fin_cases l <;> decide,
    by fin_cases l <;> rfl, by fin_cases l <;> exact ⟨rfl, rfl⟩, ?_, hf.trans he⟩
  intro r hr
  simp only [xmssLeafRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    fin_cases l <;> first | rfl | exact hi.symm | exact ho.symm

/-! ### WOTS Endpoint Store (`0x1e8c..0x1ea8`) & Dense Wide-Bit Capture (`0x1db0..0x1e18`) -/

shrincs_block wotsEndpoint := pathRun {} Images.signImage 0x1d10 9 0x1e8c SymState.init

private def wotsEndpointWrites (chain a : Nat) : Prop :=
  a = 0x3800 + 16 * chain ∨ a = 0x3800 + 16 * chain + 8

/-- Save the narrow 128-bit WOTS endpoint to `0x3800 + 16 * chain` and advance the chain index. -/
theorem wotsEndpoint_steps (s : MachineState) (chain : Nat) (node : Node129)
    (hp : s.pc = 0x1e8c) (hc : s.getReg .x21 = BitVec.ofNat 64 chain) (hch : chain < 22)
    (hlo : s.getReg .x26 = node.1) (hhi : s.getReg .x27 = node.2.1) :
    let t := wotsEndpoint.res.toState s
    Steps Images.signImage s 8 8 t ∧ t.pc = 0x1d10 ∧ t.getReg .x21 = BitVec.ofNat 64 (chain + 1) ∧
      MemNode t (0x3800 + 16 * chain) (node129To128 node) ∧
      Frame s t (wotsEndpointWrites chain) := by
  let dst := 0x3800 + 16 * chain
  let t := wotsEndpoint.res.toState s
  have ha (off : Nat) :
      (s.getReg .x21 <<< 4) + BitVec.ofNat 64 (0x3800 + off) = BitVec.ofNat 64 (dst + off) := by
    rw [hc, word_shiftNat, word_addNat]; congr 1; dsimp [dst]; omega
  have hd0 : (s.getReg .x21 <<< 4) + 0x3800#64 = BitVec.ofNat 64 dst := ha 0
  have hd1 : (s.getReg .x21 <<< 4) + 0x3808#64 = BitVec.ofNat 64 (dst + 8) := ha 8
  have hb : dst + 8 < 0x4000 := by dsimp [dst]; omega
  have hob : wotsEndpoint.res.obligs s := by
    change accessValid ((s.getReg .x21 <<< 4) + 0x3808#64) 8 = true ∧
      accessValid ((s.getReg .x21 <<< 4) + 0x3800#64) 8 = true
    rw [hd1, hd0]
    exact ⟨word_access ((show dst + 16 ≤ 0x4000 by dsimp [dst]; omega).trans (by decide)) (by dsimp [dst]; omega),
      word_access ((show dst + 8 ≤ 0x4000 by dsimp [dst]; omega).trans (by decide)) (by dsimp [dst]; omega)⟩
  have hmem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = (s.getReg .x21 <<< 4) + 0x3808#64 then s.getReg .x27
      else if a = (s.getReg .x21 <<< 4) + 0x3800#64 then s.getReg .x26 else s.getMem a) = _
    rw [hd1, hd0, hlo, hhi]
  refine ⟨blockSteps wotsEndpoint hp hob, rfl, ?_, nodeStore (hb.trans (by decide)) hmem⟩
  change s.getReg .x21 + 1 = _
  rw [hc]
  exact word_addNat chain 1

shrincs_block wotsTarget := symRunAux {} (signSlice 0x1db0 1) 0x1db0 1 SymState.init
shrincs_block wotsAtCapture := symRunAux {} (signSlice 0x1db4 6) 0x1db4 6 SymState.init
shrincs_block wotsCaptureNode := symRunAux {noAlias := true} (signSlice 0x1dcc 8) 0x1dcc 8 SymState.init
shrincs_block wotsCaptureBit := pathRun {noAlias := true} Images.signImage 0x1e14 11 0x1dec x30Base
shrincs_block wotsChainDone := symRunAux {} (signSlice 0x1e14 1) 0x1e14 1 SymState.init

structure WotsLinkControl (target limit capture sig chain : Nat) (s : MachineState) : Prop where
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  limitReg : s.getReg .x13 = BitVec.ofNat 64 limit
  digitMem : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 capture)
  sigBase : MemWord s 0x24a8 (BitVec.ofNat 64 sig)

def wotsSignatureWrites (l : Fin 4) (sig chain a : Nat) : Prop :=
  a = sig + 16 * chain ∨ a = sig + 16 * chain + 8 ∨ a = 0x2410 + 8 * l.val ∨ a = 0x24c8

def wotsTopWord (s : MachineState) (l : Fin 4) : Word :=
  s.getMem (BitVec.ofNat 64 (0x2410 + 8 * l.val))

structure WotsCaptured (s : MachineState) (l : Fin 4) (sig chain : Nat) (before : Word)
    (pos : Nat) (wide : Bool) (node : Node129) : Prop where
  low : MemNode s (sig + 16 * chain) (node129To128 node)
  top : MemWord s (0x2410 + 8 * l.val) (writeWideBit before pos wide node)
  posMem : MemWord s 0x24c8 (BitVec.ofNat 64 (nextWidePos pos wide))

private theorem wotsCaptureNode_mem (s : MachineState) (sig chain step : Nat) (node : Node129)
    (hc : s.getReg .x21 = BitVec.ofNat 64 chain) (hst : s.getReg .x14 = BitVec.ofNat 64 step)
    (hs : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hch : chain < 22) (hstep : step < 74)
    (halign : sig % 8 = 0) (hbound : sig + 16 * chain + 16 ≤ 0xbe0)
    (hlo : s.getReg .x26 = node.1) (hhi : s.getReg .x27 = node.2.1) :
    let t := wotsCaptureNode.res.toState s
    wotsCaptureNode.res.obligs s ∧
      t.pc = (if step % 2 = 1 then 0x1dec else 0x1e14) ∧
      t.getReg .x30 = 0x2000 ∧
      MemNode t (sig + 16 * chain) (node129To128 node) ∧
      Frame s t (fun a => a = sig + 16 * chain ∨ a = sig + 16 * chain + 8) := by
  let dst := sig + 16 * chain
  let t := wotsCaptureNode.res.toState s
  let adr := s.getMem 0x24a8#64 + (s.getReg .x21 <<< 4)
  have he : adr = BitVec.ofNat 64 dst := by
    change s.getMem 0x24a8#64 + (s.getReg .x21 <<< 4) = _
    rw [show s.getMem 0x24a8#64 = _ from hs, hc, word_shiftNat, word_addNat]
    congr 1; dsimp [dst]; omega
  have hd0 : adr + 0#64 = BitVec.ofNat 64 dst := (add_zero _).trans he
  have hd8 : adr + 8#64 = BitVec.ofNat 64 (dst + 8) := by rw [he]; exact word_addNat dst 8
  have hobl : wotsCaptureNode.res.obligs s := by
    change accessValid (adr + 8#64) 8 = true ∧ accessValid (adr + 0#64) 8 = true
    rw [hd8, hd0]
    exact ⟨word_access (hbound.trans (by decide)) (by dsimp [dst]; omega),
      word_access ((show dst + 8 ≤ 0xbe0 by dsimp [dst]; omega).trans (by decide)) (by dsimp [dst]; omega)⟩
  have hpc : t.pc = if step % 2 = 1 then 0x1dec else 0x1e14 := by
    change (if (s.getReg .x14 &&& 1#64) == 0#64 then (0x1e14 : Word) else 0x1dec) = _
    have hm := htLeafWord step (hstep.trans (by decide)) 1 (by decide)
    have h1 : BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 := by decide
    rw [h1] at hm; rw [hst, hm]
    by_cases hodd : step % 2 = 1
    · simp [hodd]
    · have h0 : step % 2 = 0 := by omega
      simp [hodd, h0]
  have hmem (a : Word) : t.getMem a =
      if a = BitVec.ofNat 64 (dst + 8) then node.2.1
      else if a = BitVec.ofNat 64 dst then node.1 else s.getMem a := by
    change (if a = adr + 8#64 then s.getReg .x27
      else if a = adr + 0#64 then s.getReg .x26 else s.getMem a) = _
    rw [hd8, hd0, hlo, hhi]
  exact ⟨hobl, hpc, rfl, nodeStore ((show dst + 8 < 0xbe0 by dsimp [dst]; omega).trans (by decide)) hmem⟩

private theorem wotsCaptureBit_mem (s : MachineState) (l : Fin 4) (pos : Nat) (node : Node129)
    (hl : s.getReg .x8 = BitVec.ofNat 64 l.val)
    (hpos : MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (htop : s.getReg .x15 = topBit64 node.2.2) :
    let t := wotsCaptureBit.res.toState s
    wotsCaptureBit.res.obligs s ∧
      MemWord t (0x2410 + 8 * l.val) (writeWideBit (wotsTopWord s l) pos true node) ∧
      MemWord t 0x24c8 (BitVec.ofNat 64 (pos + 1)) ∧
      Frame s t (fun a => a = 0x2410 + 8 * l.val ∨ a = 0x24c8) := by
  let top := 0x2410 + 8 * l.val
  let t := wotsCaptureBit.res.toState s
  have htopAddr : (s.getReg .x8 <<< 3) + 0x2410#64 = BitVec.ofNat 64 top := by
    rw [hl, word_shiftNat, show (0x2410#64 : Word) = BitVec.ofNat 64 0x2410 from rfl, word_addNat]
    congr 1; dsimp [top]; omega
  have hli := l.isLt
  have htopLt : top < 0x2430 := by dsimp [top]; omega
  have hne : BitVec.ofNat 64 top ≠ 0x24c8#64 :=
    word_neNat (htopLt.trans (by decide)) (by decide) (by dsimp [top]; omega)
  have hobl : wotsCaptureBit.res.obligs s := by
    change accessValid ((s.getReg .x8 <<< 3) + 0x2410#64) 8 = true
    rw [htopAddr]
    exact word_access ((show top + 8 ≤ 0x2430 by dsimp [top]; omega).trans (by decide)) (by dsimp [top]; omega)
  have hsh : (s.getMem 0x24c8#64).toNat % 64 = pos := by
    rw [show s.getMem 0x24c8#64 = _ from hpos, word_toNat_of_lt _ (hposLt.trans (by decide)),
      Nat.mod_eq_of_lt hposLt]
  have hinc : s.getMem 0x24c8#64 + 1#64 = BitVec.ofNat 64 (pos + 1) := by
    rw [show s.getMem 0x24c8#64 = _ from hpos]; exact word_addNat pos 1
  have hmem (a : Word) : t.getMem a =
      if a = 0x24c8#64 then BitVec.ofNat 64 (pos + 1)
      else if a = BitVec.ofNat 64 top then wotsTopWord s l ||| (topBit64 node.2.2 <<< pos)
      else s.getMem a := by
    change (if a = 0x24c8#64 then s.getMem 0x24c8#64 + 1#64
      else if a = (s.getReg .x8 <<< 3) + 0x2410#64 then
        s.getMem ((s.getReg .x8 <<< 3) + 0x2410#64) ||| (s.getReg .x15 <<< ((s.getMem 0x24c8#64).toNat % 64))
      else s.getMem a) = _
    rw [hinc, htopAddr, htop, hsh]
    rfl
  refine ⟨hobl, ?_, ?_, ?_⟩
  · change t.getMem (BitVec.ofNat 64 top) = writeWideBit (wotsTopWord s l) pos true node
    rw [hmem, if_neg hne, if_pos rfl]; rfl
  · change t.getMem 0x24c8#64 = BitVec.ofNat 64 (pos + 1)
    rw [hmem, if_pos rfl]
  · intro a ha hnot
    rw [hmem, if_neg (word_neNat (b := 0x24c8) ha (by decide) (fun e => hnot (Or.inr e))),
      if_neg (word_neNat ha (htopLt.trans (by decide)) (fun e => hnot (Or.inl e)))]

private theorem wotsAtCapture_pc (s : MachineState) (chain step capture limit : Nat)
    (hchain : s.getReg .x21 = BitVec.ofNat 64 chain) (hstep : s.getReg .x14 = BitVec.ofNat 64 step)
    (hmem : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 capture))
    (hch : chain < 22) (hs : step ≤ limit) (hc : capture ≤ limit) (hlim : limit < 74) :
    wotsAtCapture.res.obligs s ∧
      (wotsAtCapture.res.toState s).pc = if step = capture then 0x1dcc else 0x1e14 := by
  have haddr : (s.getReg .x21 <<< 3) + 0x2320#64 = BitVec.ofNat 64 (0x2320 + 8 * chain) := by
    rw [hchain, word_shiftNat, show (0x2320#64 : Word) = BitVec.ofNat 64 0x2320 from rfl, word_addNat]
    congr 1; omega
  refine ⟨?_, ?_⟩
  · change accessValid ((s.getReg .x21 <<< 3) + 0x2320#64) 8 = true
    rw [haddr]; exact word_access (by unfold MEMORY_BYTES; omega) (by omega)
  · change (if s.getReg .x14 != s.getMem ((s.getReg .x21 <<< 3) + 0x2320#64) then (0x1e14 : Word) else 0x1dcc) = _
    rw [haddr, hstep, show s.getMem (BitVec.ofNat 64 (0x2320 + 8 * chain)) = _ from hmem]
    by_cases he : step = capture
    · simp [he]
    · have hlim' : limit < 2 ^ 64 := hlim.trans (by decide)
      have hne := word_neNat (hs.trans_lt hlim') (hc.trans_lt hlim') he
      simp [he, hne]

private theorem wotsChainDone_pc (s : MachineState) (step limit : Nat)
    (hs : s.getReg .x14 = BitVec.ofNat 64 step) (hl : s.getReg .x13 = BitVec.ofNat 64 limit)
    (hb : step ≤ limit) (hlim : limit < 74) :
    (wotsChainDone.res.toState s).pc = if step < limit then 0x1e18 else 0x1e8c := by
  change (if !BitVec.ult (s.getReg .x14) (s.getReg .x13) then (0x1e8c : Word) else 0x1e18) = _
  rw [hs, hl]
  have hl' : limit < 2 ^ 64 := hlim.trans (by decide)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt hl'), word_toNat_of_lt _ hl']
  split <;> simp_all

private theorem wotsLinkOfCaptured (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain step target limit capture sig pos : Nat) (cur : Node129)
    (hp : s.pc = 0x1db0) (hs : WotsLinkReady l tree lf chain step cur s)
    (hc : WotsLinkControl target limit capture sig chain s)
    (hpos : lf = target → step = capture → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hlf : lf < 4096) (htarget : target < 4096) (hch : chain < 22)
    (hstep : step ≤ limit) (hcap : capture ≤ limit) (hlim : limit < 74)
    (ha : sig % 8 = 0) (hd : sig + 16 * chain + 16 ≤ 0xbe0) :
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits 26 26 0 0 ∧
      t.pc = (if step < limit then 0x1e18 else 0x1e8c) ∧
      WotsLinkReady l tree lf chain step cur t ∧ WotsLinkControl target limit capture sig chain t ∧
      WotsLinkStable s t ∧
      (lf = target → step = capture → WotsCaptured t l sig chain (wotsTopWord s l) pos wide cur) ∧
      Frame s t (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites l sig chain a) := by
  let wide := decide (capture % 2 = 1)
  let u := wotsTarget.res.toState s
  have hu := Segment.ordinary h (signBlockSteps wotsTarget (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hp ▸ SymState.init_toState s) trivial)
  have hpu : u.pc = if lf = target then 0x1db4 else 0x1e14 := by
    change (if s.getReg .x18 != s.getReg .x20 then (0x1e14 : Word) else 0x1db4) = _
    rw [hs.leafReg, hc.targetReg]
    by_cases he : lf = target
    · simp [he]
    · have hne := word_neNat (hlf.trans (by decide)) (htarget.trans (by decide)) he
      simp [he, hne]
  have finish (v : MachineState) (c : Cost) (hv : Segment h s v c) (hcost : c.Fits 25 25 0 0)
      (hpv : v.pc = 0x1e14) (hr : WotsLinkReady l tree lf chain step cur v)
      (hctl : WotsLinkControl target limit capture sig chain v) (hst : WotsLinkStable s v)
      (hm : lf = target → step = capture → WotsCaptured v l sig chain (wotsTopWord s l) pos wide cur)
      (hf : Frame s v (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites l sig chain a)) :
      ∃ t c, Segment h s t c ∧ c.Fits 26 26 0 0 ∧
        t.pc = (if step < limit then 0x1e18 else 0x1e8c) ∧
        WotsLinkReady l tree lf chain step cur t ∧ WotsLinkControl target limit capture sig chain t ∧
        WotsLinkStable s t ∧
        (lf = target → step = capture → WotsCaptured t l sig chain (wotsTopWord s l) pos wide cur) ∧
        Frame s t (fun a => lf = target ∧ step = capture ∧ wotsSignatureWrites l sig chain a) := by
    let t := wotsChainDone.res.toState v
    have ht : Segment h v t ⟨1, 1, 0, 0⟩ :=
      Segment.ordinary h (signBlockSteps wotsChainDone (s := v)
        (signSlice_code (by decide) (by decide) (by decide)) (hpv ▸ SymState.init_toState v) trivial)
    refine ⟨t, _, hv.trans ht, hcost.add (show (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 by decide),
      wotsChainDone_pc v step limit hr.stepReg hctl.limitReg hstep hlim,
      ⟨hr.layer, hr.treeReg, hr.leafReg, hr.chainReg, hr.stepReg, hr.currentLo, hr.currentHi, hr.currentTop,
        hr.inputBase, hr.outputBase⟩, ⟨hctl.targetReg, hctl.limitReg, hctl.digitMem, hctl.sigBase⟩,
      (fun r hr => (by cases r <;> rfl : t.getReg r = v.getReg r).trans (hst r hr)),
      fun h1 h2 => ⟨⟨(hm h1 h2).low.1, (hm h1 h2).low.2⟩, (hm h1 h2).top, (hm h1 h2).posMem⟩, hf⟩
  by_cases hlt : lf = target
  · let v := wotsAtCapture.res.toState u
    obtain ⟨hob, hpv⟩ := wotsAtCapture_pc u chain step capture limit hs.chainReg hs.stepReg hc.digitMem
      hch hstep hcap hlim
    have hv := Segment.ordinary h (signBlockSteps wotsAtCapture (s := u)
      (signSlice_code (by decide) (by decide) (by decide))
      ((hpu.trans (if_pos hlt)) ▸ SymState.init_toState u) hob)
    by_cases hsc : step = capture
    · let w1 := wotsCaptureNode.res.toState v
      obtain ⟨hob1, hpc1, hw1_30, hnode1, hf1⟩ := wotsCaptureNode_mem v sig chain step cur
        hs.chainReg hs.stepReg hc.sigBase hch (hstep.trans_lt hlim) ha hd hs.currentLo hs.currentHi
      have hw1 := Segment.ordinary h (signBlockSteps wotsCaptureNode (s := v)
        (signSlice_code (by decide) (by decide) (by decide))
        ((hpv.trans (if_pos hsc)) ▸ SymState.init_toState v) hob1)
      have hdl : 0x2320 + 8 * chain < 0x23d0 := by omega
      have hsmall := l.isLt
      have htopLt : 0x2410 + 8 * l.val < 0x2430 := by omega
      have hpos1 : MemWord w1 0x24c8 (BitVec.ofNat 64 pos) :=
        (hf1 0x24c8 (by decide) (by omega)).trans (hpos hlt hsc)
      have htop1 : wotsTopWord w1 l = wotsTopWord s l :=
        hf1 _ (htopLt.trans (by decide)) (by omega)
      have hctl1 : WotsLinkControl target limit capture sig chain w1 :=
        ⟨hc.targetReg, hc.limitReg,
          (hf1 _ (hdl.trans (by decide)) (by omega)).trans hc.digitMem,
          (hf1 0x24a8 (by decide) (by omega)).trans hc.sigBase⟩
      have hst1 : WotsLinkStable s w1 := by
        intro r hr
        simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
      by_cases hodd : step % 2 = 1
      · have hwide : wide = true := by dsimp [wide]; rw [← hsc]; simp [hodd]
        let w2 := wotsCaptureBit.res.toState w1
        obtain ⟨hob2, htop2, hpos2, hf2⟩ := wotsCaptureBit_mem w1 l pos cur hs.layer hpos1 hposLt hs.currentTop
        rw [htop1] at htop2
        have hw2 : Segment h w1 w2 ⟨10, 10, 0, 0⟩ := by
          have hr := (pathRun_sound {noAlias := true} Images.signImage 0x1e14 w1 _ _ _ _ wotsCaptureBit
            ((Oblig.all_iff w1 _).mp hob2)).1
          rw [x30Base_toState w1 0x1dec (hpc1.trans (if_pos hodd)) hw1_30] at hr
          exact Segment.ordinary h hr
        have hnode2 : MemNode w2 (sig + 16 * chain) (node129To128 cur) :=
          hf2.node ((show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)) (by omega) (by omega) hnode1
        have hctl2 : WotsLinkControl target limit capture sig chain w2 :=
          ⟨hctl1.targetReg, hctl1.limitReg,
            (hf2 _ (hdl.trans (by decide)) (by omega)).trans hctl1.digitMem,
            (hf2 0x24a8 (by decide) (by omega)).trans hctl1.sigBase⟩
        have hst2 : WotsLinkStable s w2 := by
          intro r hr
          simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
        refine finish w2 _ (((hu.trans hv).trans hw1).trans hw2) (by decide) rfl
          ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
            hs.currentTop, hs.inputBase, hs.outputBase⟩ hctl2 hst2
          (fun _ _ => by rw [hwide]; exact ⟨hnode2, htop2, hpos2⟩)
          ((hf1.weaken (fun a ha' => ⟨hlt, hsc, ha'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩)).trans
            (hf2.weaken (fun a ha' => ⟨hlt, hsc, Or.inr (Or.inr ha')⟩)))
      · have hwide : wide = false := by dsimp [wide]; rw [← hsc]; simp [hodd]
        refine finish w1 _ ((hu.trans hv).trans hw1) (by decide) (hpc1.trans (if_neg hodd))
          ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
            hs.currentTop, hs.inputBase, hs.outputBase⟩ hctl1 hst1
          (fun _ _ => by rw [hwide]; exact ⟨hnode1, htop1, hpos1⟩)
          (hf1.weaken (fun a ha' => ⟨hlt, hsc, ha'.elim Or.inl (fun e => Or.inr (Or.inl e))⟩))
    · refine finish v _ (hu.trans hv) (by decide) (hpv.trans (if_neg hsc))
        ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
          hs.currentTop, hs.inputBase, hs.outputBase⟩
        ⟨hc.targetReg, hc.limitReg, hc.digitMem, hc.sigBase⟩ ?_
        (fun _ h' => False.elim (hsc h')) (Frame.refl _ _)
      intro r hr
      simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
  · refine finish u _ hu (by decide) (hpu.trans (if_neg hlt))
      ⟨hs.layer, hs.treeReg, hs.leafReg, hs.chainReg, hs.stepReg, hs.currentLo, hs.currentHi,
        hs.currentTop, hs.inputBase, hs.outputBase⟩
      ⟨hc.targetReg, hc.limitReg, hc.digitMem, hc.sigBase⟩ ?_
      (fun h' _ => False.elim (hlt h')) (Frame.refl _ _)
    intro r hr
    simp only [wotsLinkSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Walk one WOTS chain to `limit` and capture the signature node (and dense wide bit) at `capture`. -/
theorem wotsChainLoop (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain target limit capture sig pos : Nat) (start : Node129)
    (hp : s.pc = 0x1db0) (hs : WotsLinkReady l tree lf chain 0 start s)
    (hctl : WotsLinkControl target limit capture sig chain s)
    (hpos : lf = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hlf : lf < 4096) (htarget : target < 4096) (hch : chain < 22)
    (hcap : capture ≤ limit) (hlim : limit < 74)
    (halign : sig % 8 = 0) (hbound : sig + 16 * chain + 16 ≤ 0xbe0) :
    let node := Spec.wotsChainF h l lf chain tree start 0
    let wide := decide (capture % 2 = 1)
    ∃ t c, Segment h s t c ∧ c.Fits (55 * limit + 26) (184 * limit + 26) limit limit ∧ t.pc = 0x1e8c ∧
      WotsLinkReady l tree lf chain limit (node limit) t ∧
      WotsLinkControl target limit capture sig chain t ∧ WotsLinkStable s t ∧
      (lf = target → WotsCaptured t l sig chain (wotsTopWord s l) pos wide (node capture)) ∧
      Frame s t (fun a => linkScratch a ∨ (lf = target ∧ wotsSignatureWrites l sig chain a)) := by
  let node := Spec.wotsChainF h l lf chain tree start 0
  let wide := decide (capture % 2 = 1)
  let written := fun a => linkScratch a ∨ (lf = target ∧ wotsSignatureWrites l sig chain a)
  let inv := fun i t =>
    t.pc = 0x1db0 ∧ WotsLinkReady l tree lf chain i (node i) t ∧
    WotsLinkControl target limit capture sig chain t ∧ WotsLinkStable s t ∧
    (lf = target → capture < i → WotsCaptured t l sig chain (wotsTopWord s l) pos wide (node capture)) ∧
    (i ≤ capture → wotsTopWord t l = wotsTopWord s l ∧ (lf = target → MemWord t 0x24c8 (BitVec.ofNat 64 pos))) ∧
    Frame s t written
  have hdst : sig + 16 * chain + 8 < 2 ^ 64 := (show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)
  have hl := l.isLt
  have htop : 0x2410 + 8 * l.val < 2 ^ 64 := (show 0x2410 + 8 * l.val < 0x2430 by clear hdst; omega).trans (by decide)
  have carry (i : Nat) (t u : MachineState) (ht : inv i t)
      (hm : lf = target → i = capture → WotsCaptured u l sig chain (wotsTopWord t l) pos wide (node i))
      (hf : Frame t u (fun a => lf = target ∧ i = capture ∧ wotsSignatureWrites l sig chain a))
      (htgt : lf = target) (hbefore : capture ≤ i) :
      WotsCaptured u l sig chain (wotsTopWord s l) pos wide (node capture) := by
    by_cases he : i = capture
    · have hcap' := hm htgt he
      have hmask : wotsTopWord t l = wotsTopWord s l := (ht.2.2.2.2.2.1 (by clear hdst htop; omega)).1
      rwa [he, hmask] at hcap'
    · have hsaved := ht.2.2.2.2.1 htgt (by clear hdst htop; omega)
      exact ⟨hf.node hdst (fun h => he h.2.1) (fun h => he h.2.1) hsaved.low,
        (hf _ htop (fun h => he h.2.1)).trans hsaved.top,
        (hf 0x24c8 (by decide) (fun h => he h.2.1)).trans hsaved.posMem⟩
  have widen {t u : MachineState} {i : Nat}
      (hf : Frame t u (fun a => lf = target ∧ i = capture ∧ wotsSignatureWrites l sig chain a)) :
      Frame t u written := hf.weaken (fun _ hw => Or.inr ⟨hw.1, hw.2.2⟩)
  have advance (i : Nat) (t : MachineState) (hi : i < limit) (ht : inv i t) :
      ∃ u c, Segment h t u c ∧ c.Fits 55 184 1 1 ∧ inv (i + 1) u := by
    obtain ⟨u, ca, hca, hcosta, hpc, hready, hcontrol, hstable, hmem, hframe⟩ :=
      wotsLinkOfCaptured h t l tree lf chain i target limit capture sig pos (node i) ht.1 ht.2.1 ht.2.2.1
        (fun h1 h2 => (ht.2.2.2.2.2.1 (by clear hdst htop; omega)).2 h1) hposLt
        hlf htarget hch hi.le hcap hlim halign hbound
    obtain ⟨v, cb, hcb, hcostb, hpv, hrv, hsv, hfv⟩ :=
      wotsLink_steps h l tree lf chain i (node i) u (hpc.trans (if_pos hi)) hready hlf hch (hi.trans hlim)
    have hnode : stepNode (i + 1) (h (reqWotsStep l.val lf chain i tree (node i))) = node (i + 1) := by
      calc
        _ = Spec.wotsChainF h l lf chain tree (node i) i 1 := rfl
        _ = node (i + 1) := by
          simpa only [Nat.zero_add] using Spec.wotsChainF_add h l lf chain tree start 0 i 1
    have hrv' : WotsLinkReady l tree lf chain (i + 1) (node (i + 1)) v := hnode ▸ hrv
    have hctl' : WotsLinkControl target limit capture sig chain v :=
      ⟨(hsv .x20 (by decide)).trans hcontrol.targetReg, (hsv .x13 (by decide)).trans hcontrol.limitReg,
        (hfv _ ((show 0x2320 + 8 * chain < 0x23d0 by clear hdst htop; omega).trans (by decide))
          (by clear hdst htop; omega)).trans hcontrol.digitMem,
        (hfv 0x24a8 (by decide) (by decide)).trans hcontrol.sigBase⟩
    refine ⟨v, _, hca.trans hcb, hcosta.add hcostb, hpv, hrv', hctl',
      (ht.2.2.2.1.trans hstable).trans hsv, ?_, ?_,
      (ht.2.2.2.2.2.2.trans (widen hframe)).trans (hfv.weaken (fun _ hw => Or.inl hw))⟩
    · intro htgt hbefore
      have hm := carry i t u ht hmem hframe htgt (by clear hdst htop; omega)
      refine ⟨hfv.node hdst ?_ ?_ hm.low, (hfv _ htop (by clear hdst htop; omega)).trans hm.top,
        (hfv 0x24c8 (by decide) (by decide)).trans hm.posMem⟩
      · change ¬ linkScratch (sig + 16 * chain); clear hdst htop; omega
      · change ¬ linkScratch (sig + 16 * chain + 8); clear hdst htop; omega
    · intro hi'
      refine ⟨(hfv _ htop (by clear hdst htop; omega)).trans
        ((hframe _ htop (fun h => by have := h.2.1; clear hdst htop; omega)).trans
          (ht.2.2.2.2.2.1 (by clear hdst htop; omega)).1),
        fun htgt => (hfv 0x24c8 (by decide) (by decide)).trans
          ((hframe 0x24c8 (by decide) (fun h => by have := h.2.1; clear hdst htop; omega)).trans
            ((ht.2.2.2.2.2.1 (by clear hdst htop; omega)).2 htgt))⟩
  have hinit : inv 0 s :=
    ⟨hp, hs, hctl, fun _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ => ⟨rfl, hpos⟩, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h inv 55 184 1 1 advance s hinit
  obtain ⟨u, ca, ha, hcost, hpc, hready, hcontrol, hstable, hmem, hframe⟩ :=
    wotsLinkOfCaptured h t l tree lf chain limit target limit capture sig pos (node limit)
      hdone.1 hdone.2.1 hdone.2.2.1 (fun h1 h2 => (hdone.2.2.2.2.2.1 (by clear hdst htop; omega)).2 h1) hposLt
      hlf htarget hch le_rfl hcap hlim halign hbound
  refine ⟨u, c.add ca, ht.trans ha, ?_, hpc.trans (if_neg (Nat.lt_irrefl _)), hready, hcontrol,
    hdone.2.2.2.1.trans hstable, fun htgt => carry limit t u hdone hmem hframe htgt hcap,
      hdone.2.2.2.2.2.2.trans (widen hframe)⟩
  simpa only [Nat.one_mul, Nat.add_zero] using hc.add hcost

/-! ### WOTS Chain Row (`0x1d10..0x1eac`) -/

shrincs_block wotsChainBranch := symRunAux {} (signSlice 0x1d10 1) 0x1d10 1 SymState.init

structure WotsRowReady (l : Fin 4) (tree : Word) (lf chain target : Nat) (s : MachineState) : Prop where
  pc : s.pc = 0x1d10
  regs : WotsPrfRegs l tree lf chain s
  targetReg : s.getReg .x20 = BitVec.ofNat 64 target
  count : s.getReg .x19 = BitVec.ofNat 64 (htN l)
  width : s.getReg .x22 = BitVec.ofNat 64 (htW l)
  chains : s.getReg .x23 = BitVec.ofNat 64 (htL l)

private theorem wotsChainBranch_pc (s : MachineState) (l : Fin 4) (i : Nat)
    (hi : s.getReg .x21 = BitVec.ofNat 64 i) (hl : s.getReg .x23 = BitVec.ofNat 64 (htL l))
    (hsmall : i ≤ htL l) :
    (wotsChainBranch.res.toState s).pc = if i < htL l then 0x1d14 else 0x1eac := by
  change (if !BitVec.ult (s.getReg .x21) (s.getReg .x23) then (0x1eac : Word) else 0x1d14) = _
  have hb : htL l < 2 ^ 64 := (htL_le_22 l).trans_lt (by decide)
  rw [hi, hl]
  simp only [BitVec.ult, word_toNat_of_lt _ (hsmall.trans_lt hb), word_toNat_of_lt _ hb]
  split <;> simp_all

private def wotsRowLocalWrites (l : Fin 4) (sig lf target chain a : Nat) : Prop :=
  wotsPrfScratch a ∨ (lf = target ∧ wotsSignatureWrites l sig chain a) ∨ wotsEndpointWrites chain a

private theorem wotsRowStep (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf chain target sig digit pos : Nat) (seed : Node)
    (hs : WotsRowReady l tree lf chain target s) (hci : chain < htL l) (hlf : lf < 4096) (htarget : target < 4096)
    (hk : MemNode s 0 seed) (hd : MemWord s (0x2320 + 8 * chain) (BitVec.ofNat 64 digit))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (hodd : chain % 2 = 1 → MemNode s 0x24d0 (node129To128 (Spec.wotsSkF h seed l tree lf chain)))
    (hpos : lf = target → MemWord s 0x24c8 (BitVec.ofNat 64 pos)) (hposLt : pos < 64)
    (hcap : digit ≤ htW l - 1) (ha : sig % 8 = 0) (hn : sig + 16 * htL l ≤ 0xbe0) :
    let node := Spec.wotsChainF h l lf chain tree (Spec.wotsSkF h seed l tree lf chain) 0
    let wide := decide (digit % 2 = 1)
    let qn := (if chain % 2 = 0 then 1 else 0) + (htW l - 1)
    ∃ t c, Segment h s t c ∧ c.Fits (71 + 55 * (htW l - 1)) (200 + 184 * (htW l - 1)) qn qn ∧
      WotsRowReady l tree lf (chain + 1) target t ∧
      MemNode t (0x3800 + 16 * chain) (node129To128 (node (htW l - 1))) ∧
      (chain % 2 = 0 → MemNode t 0x24d0 (node129To128 (Spec.wotsSkF h seed l tree lf (chain + 1)))) ∧
      (lf = target → WotsCaptured t l sig chain (wotsTopWord s l) pos wide (node digit)) ∧
      Frame s t (wotsRowLocalWrites l sig lf target chain) := by
  let b := wotsChainBranch.res.toState s
  have hp : b.pc = 0x1d14 :=
    (wotsChainBranch_pc s l chain hs.regs.chainReg hs.chains hci.le).trans (if_pos hci)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ :=
    Segment.ordinary h (signBlockSteps wotsChainBranch (s := s)
      (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hch := hci.trans_le (htL_le_22 l)
  obtain ⟨v, cp, hv, hcp, hpv, hvReady, hvLim, hvW, hvChains, hvN, hvTgt, hvOdd, hvFrame⟩ :=
    wotsPrfInit h l tree lf chain seed b hp
      ⟨hs.regs.layer, hs.regs.treeReg, hs.regs.leafReg, hs.regs.chainReg, hs.regs.inputBase, hs.regs.outputBase⟩
      hlf hch ⟨hk.1, hk.2⟩ hs.width hodd
  have hdBound : 0x2320 + 8 * chain < 0x23d0 := by omega
  have hdv : MemWord v (0x2320 + 8 * chain) (BitVec.ofNat 64 digit) :=
    (hvFrame _ (hdBound.trans (by decide)) (by unfold wotsPrfScratch; omega)).trans hd
  have hsgv : MemWord v 0x24a8 (BitVec.ofNat 64 sig) :=
    (hvFrame _ (by decide) (by decide)).trans hsg
  have hposV : lf = target → MemWord v 0x24c8 (BitVec.ofNat 64 pos) :=
    fun hsel => (hvFrame 0x24c8 (by decide) (by decide)).trans (hpos hsel)
  have hlimit : htW l - 1 < 74 := by fin_cases l <;> decide
  have hslot : sig + 16 * chain + 16 ≤ 0xbe0 := by omega
  obtain ⟨w, cw, hw, hcw, hpw, hwReady, hwCtl, hwStable, hwCap, hwFrame⟩ :=
    wotsChainLoop h v l tree lf chain target (htW l - 1) digit sig pos _ hpv hvReady
      ⟨hvTgt.trans hs.targetReg, hvLim, hdv, hsgv⟩ hposV hposLt hlf htarget hch hcap hlimit ha hslot
  let t := wotsEndpoint.res.toState w
  let node := Spec.wotsChainF h l lf chain tree (Spec.wotsSkF h seed l tree lf chain) 0
  obtain ⟨ht, hpt, htChain, htNode, htFrame⟩ :=
    wotsEndpoint_steps w chain (node (htW l - 1)) hpw hwReady.chainReg hch hwReady.currentLo hwReady.currentHi
  have hf₁ : Frame s v (wotsRowLocalWrites l sig lf target chain) := hvFrame.weaken (fun _ hw => Or.inl hw)
  have hf₂ : Frame v w (wotsRowLocalWrites l sig lf target chain) := hwFrame.weaken (fun a hw =>
    hw.elim (fun h => Or.inl (Or.inl (h.elim (fun h => ⟨h.1, h.2.trans (by decide)⟩)
      (fun h => ⟨(by decide : 0x2000 ≤ 0x2200).trans h.1, h.2⟩)))) (fun h => Or.inr (Or.inl h)))
  have hf₃ : Frame w t (wotsRowLocalWrites l sig lf target chain) := htFrame.weaken (fun _ hw => Or.inr (Or.inr hw))
  have hframe := (hf₁.trans hf₂).trans hf₃
  have hli := l.isLt
  refine ⟨t, _, ((hb.trans hv).trans hw).trans (Segment.ordinary h ht), ?_,
    ⟨hpt, ⟨hwReady.layer, hwReady.treeReg, hwReady.leafReg, htChain, hwReady.inputBase, hwReady.outputBase⟩,
      hwCtl.targetReg, (hwStable .x19 (by decide)).trans (hvN.trans hs.count),
      (hwStable .x22 (by decide)).trans (hvW.trans hs.width),
      (hwStable .x23 (by decide)).trans (hvChains.trans hs.chains)⟩, htNode, ?_, ?_, hframe⟩
  · have a : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have d : (⟨8, 8, 0, 0⟩ : Cost).Fits 8 8 0 0 := by decide
    have he := ((a.add hcp).add hcw).add d
    have hes : 1 + 36 + (55 * (htW l - 1) + 26) + 8 = 71 + 55 * (htW l - 1) := by omega
    have hec : 1 + 165 + (184 * (htW l - 1) + 26) + 8 = 200 + 184 * (htW l - 1) := by omega
    rw [hes, hec] at he
    simpa only [Nat.zero_add, Nat.add_zero] using he
  · intro hev
    exact htFrame.node (by decide) (by unfold wotsEndpointWrites; omega) (by unfold wotsEndpointWrites; omega)
      (hwFrame.node (by decide) (by unfold linkScratch wotsSignatureWrites; omega)
        (by unfold linkScratch wotsSignatureWrites; omega) (hvOdd hev))
  · intro hsel
    have hs' := hwCap hsel
    have haddr : sig + 16 * chain + 8 < 2 ^ 64 := (show sig + 16 * chain + 8 < 0xbe0 by omega).trans (by decide)
    have htop : 0x2410 + 8 * l.val < 0x2430 := by omega
    have he : wotsTopWord v l = wotsTopWord s l :=
      hvFrame _ (htop.trans (by decide)) (by unfold wotsPrfScratch; omega)
    rw [he] at hs'
    exact ⟨htFrame.node haddr (by unfold wotsEndpointWrites; omega) (by unfold wotsEndpointWrites; omega) hs'.low,
      (htFrame _ (htop.trans (by decide)) (by unfold wotsEndpointWrites; omega)).trans hs'.top,
      (htFrame 0x24c8 (by decide) (by unfold wotsEndpointWrites; omega)).trans hs'.posMem⟩

private def wotsRowWrites (l : Fin 4) (lf target sig a : Nat) : Prop :=
  wotsPrfScratch a ∨
    (lf = target ∧ ((sig ≤ a ∧ a < sig + 16 * htL l) ∨ a = 0x2410 + 8 * l.val ∨ a = 0x24c8)) ∨
    (0x3800 ≤ a ∧ a < 0x3960)

private theorem packWideFold_snd_le {n : Nat} (isWide : Fin n → Bool) (bits : Fin n → BitVec 1) :
    ∀ k (hk : k ≤ n) (st : Word × Nat), (packWideFold isWide bits k hk st).2 ≤ st.2 + k := by
  intro k
  induction k with
  | zero => intro _ st; exact Nat.le_refl _
  | succ k ih =>
    intro hk st
    unfold packWideFold
    have h1 := ih (by omega) st
    unfold nextWidePos
    dsimp only
    split_ifs <;> omega

/-- Build all chain endpoints of one leaf using two-seed PRF and save the selected signature nodes and dense wide bits. -/
theorem wotsRows (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : WotsRowReady l tree lf 0 target s) (hlf : lf < 4096) (htarget : target < 4096)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (ha : sig % 8 = 0) (hsigMin : 16 ≤ sig) (hn : sig + 16 * htL l ≤ 0xbe0)
    (htop : lf = target → wotsTopWord s l = 0 ∧ MemWord s 0x24c8 0) :
    let node := fun i => Spec.wotsChainF h l lf i tree (Spec.wotsSkF h seed l tree lf i) 0
    let ends := fun i : Fin (htL l) => node i.val (htW l - 1)
    let saved := fun i : Fin (htL l) => node i.val (digit i.val)
    let isWide : Fin (htL l) → Bool := fun i => decide (digit i.val % 2 = 1)
    let bits : Fin (htL l) → BitVec 1 := fun i => (saved i).2.2
    let calls := (htL l + 1) / 2 + htL l * (htW l - 1)
    ∃ t c, Segment h s t c ∧ c.Fits ((71 + 55 * (htW l - 1)) * htL l + 1)
        ((200 + 184 * (htW l - 1)) * htL l + 1) calls calls ∧
      t.pc = 0x1eac ∧ WotsRowReady l tree lf (htL l) target (t.setPC 0x1d10) ∧
      (∀ j : Fin (htL l), MemNode t (0x3800 + 16 * j.val) (node129To128 (ends j))) ∧
      (lf = target → (∀ j : Fin (htL l), MemNode t (sig + 16 * j.val) (node129To128 (saved j))) ∧
        wotsTopWord t l = (packWideFold isWide bits (htL l) le_rfl (0, 0)).1) ∧
      Frame s t (wotsRowWrites l lf target sig) := by
  let node := fun i => Spec.wotsChainF h l lf i tree (Spec.wotsSkF h seed l tree lf i) 0
  let ends := fun i => node i (htW l - 1)
  let saved := fun i => node i (digit i)
  let isWide : Fin (htL l) → Bool := fun i => decide (digit i.val % 2 = 1)
  let bits : Fin (htL l) → BitVec 1 := fun i => (saved i.val).2.2
  have hsmall := l.isLt
  have hl22 := htL_le_22 l
  have loop : ∀ (p : Nat) (hp : p ≤ htL l),
      ∃ u c, Segment h s u c ∧
        c.Fits ((71 + 55 * (htW l - 1)) * p) ((200 + 184 * (htW l - 1)) * p)
          ((p + 1) / 2 + p * (htW l - 1)) ((p + 1) / 2 + p * (htW l - 1)) ∧
        WotsRowReady l tree lf p target u ∧
        (∀ i < p, MemNode u (0x3800 + 16 * i) (node129To128 (ends i))) ∧
        (p % 2 = 1 → MemNode u 0x24d0 (node129To128 (Spec.wotsSkF h seed l tree lf p))) ∧
        (lf = target →
          (∀ i < p, MemNode u (sig + 16 * i) (node129To128 (saved i))) ∧
          wotsTopWord u l = (packWideFold isWide bits p hp (0, 0)).1 ∧
          MemWord u 0x24c8 (BitVec.ofNat 64 (packWideFold isWide bits p hp (0, 0)).2)) ∧
        Frame s u (wotsRowWrites l lf target sig) := by
    intro p
    induction p with
    | zero =>
      intro _
      refine ⟨s, ⟨0, 0, 0, 0⟩, Segment.refl h s, ⟨Nat.zero_le _, Nat.zero_le _, by simp, by simp⟩,
        hs, fun i hi => (Nat.not_lt_zero i hi).elim,
        fun h1 => by omega, fun hsel => ⟨fun i hi => (Nat.not_lt_zero i hi).elim, (htop hsel).1, (htop hsel).2⟩,
        Frame.refl _ _⟩
    | succ p ih =>
      intro hp
      have hpLt : p < htL l := by omega
      obtain ⟨u, cu, hu, hcu, huReady, huEnds, huOdd, huSaved, huFrame⟩ := ih (by omega)
      have hd' : MemWord u (0x2320 + 8 * p) (BitVec.ofNat 64 (digit p)) :=
        (huFrame (0x2320 + 8 * p) ((show 0x2320 + 8 * p < 0x23d0 by omega).trans (by decide))
          (by unfold wotsRowWrites wotsPrfScratch; omega)).trans (hd p hpLt)
      have hsg' : MemWord u 0x24a8 (BitVec.ofNat 64 sig) :=
        (huFrame 0x24a8 (by decide) (by unfold wotsRowWrites wotsPrfScratch; omega)).trans hsg
      have hk' := huFrame.node (by decide) (by unfold wotsRowWrites wotsPrfScratch; omega)
        (by unfold wotsRowWrites wotsPrfScratch; omega) hk
      let st := packWideFold isWide bits p (by omega) (0, 0)
      have hposLt : st.2 < 64 := by
        have hle := packWideFold_snd_le isWide bits p (by omega) (0, 0)
        dsimp only [st] at *; omega
      obtain ⟨v, cv, hv, hcv, hvReady, hvNode, hvOdd, hvCap, hvFrame⟩ :=
        wotsRowStep h u l tree lf p target sig (digit p) st.2 seed huReady hpLt hlf htarget
          hk' hd' hsg' huOdd (fun hsel => (huSaved hsel).2.2) hposLt (hcap p hpLt) ha hn
      refine ⟨v, _, hu.trans hv, ?_, hvReady, ?_, ?_, ?_, huFrame.trans (hvFrame.weaken ?_)⟩
      · obtain ⟨h0, h1, h2, h3⟩ := hcu.add hcv
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [Cost.add] at *; rw [Nat.mul_succ]; omega
        · dsimp only [Cost.add] at *; rw [Nat.mul_succ]; omega
        · dsimp only [Cost.add] at h2 ⊢; rw [h2, Nat.succ_mul]; split_ifs <;> omega
        · dsimp only [Cost.add] at h3 ⊢; rw [h3, Nat.succ_mul]; split_ifs <;> omega
      · intro j hj
        by_cases he : j = p
        · simpa only [he, ends] using hvNode
        · have hb : 0x3800 + 16 * j + 8 < 0x3960 := by omega
          exact hvFrame.node (hb.trans (by decide))
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
            (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
            (huEnds j (by omega))
      · intro hodd1
        exact hvOdd (by omega)
      · intro hsel
        have hcap' := hvCap hsel
        have hprev := (huSaved hsel).2.1
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          by_cases he : j = p
          · simpa only [he, saved] using hcap'.low
          · have hb : sig + 16 * j + 8 < 0xbe0 := by omega
            exact hvFrame.node (hb.trans (by decide))
              (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
              (by unfold wotsRowLocalWrites wotsPrfScratch wotsSignatureWrites wotsEndpointWrites; omega)
              ((huSaved hsel).1 j (by omega))
        · have htop' := hcap'.top
          change wotsTopWord v l = writeWideBit (wotsTopWord u l) st.2 (decide (digit p % 2 = 1)) (saved p) at htop'
          rw [htop', hprev]
          change writeWideBit st.1 st.2 (decide (digit p % 2 = 1)) (saved p) =
            writeWideBit st.1 st.2 (isWide ⟨p, hp⟩) (0, 0, bits ⟨p, hp⟩)
          unfold writeWideBit
          rfl
        · exact hcap'.posMem
      · intro a hwa
        unfold wotsRowLocalWrites wotsSignatureWrites wotsEndpointWrites at hwa
        rcases hwa with hw | ⟨he, hw | hw | hw | hw⟩ | hw | hw
        · exact Or.inl hw
        · exact Or.inr (Or.inl ⟨he, Or.inl ⟨by omega, by omega⟩⟩)
        · exact Or.inr (Or.inl ⟨he, Or.inl ⟨by omega, by omega⟩⟩)
        · exact Or.inr (Or.inl ⟨he, Or.inr (Or.inl hw)⟩)
        · exact Or.inr (Or.inl ⟨he, Or.inr (Or.inr hw)⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  obtain ⟨u, c, hu, hc, hdoneReady, hdoneEnds, _, hdoneSaved, hdoneFrame⟩ := loop (htL l) le_rfl
  let t := wotsChainBranch.res.toState u
  have hpc : t.pc = 0x1eac :=
    (wotsChainBranch_pc u l _ hdoneReady.regs.chainReg hdoneReady.chains le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have ht : Segment h u t ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps wotsChainBranch (s := u)
    (signSlice_code (by decide) (by decide) (by decide)) (hdoneReady.pc ▸ SymState.init_toState u) trivial)
  refine ⟨t, _, hu.trans ht, ?_, hpc,
    ⟨rfl, ⟨hdoneReady.regs.layer, hdoneReady.regs.treeReg, hdoneReady.regs.leafReg, hdoneReady.regs.chainReg,
      hdoneReady.regs.inputBase, hdoneReady.regs.outputBase⟩,
      hdoneReady.targetReg, hdoneReady.count, hdoneReady.width, hdoneReady.chains⟩,
    fun j => ⟨(hdoneEnds j.val j.isLt).1, (hdoneEnds j.val j.isLt).2⟩, ?_, hdoneFrame⟩
  · simpa only [Nat.add_zero] using hc.add (by decide : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0)
  · intro he
    exact ⟨fun j => ⟨((hdoneSaved he).1 j.val j.isLt).1, ((hdoneSaved he).1 j.val j.isLt).2⟩,
      (hdoneSaved he).2.1⟩

/-! ### XMSS Leaf Loop (`0x1d08..0x1f60`) -/

shrincs_block xmssLeafBranch := symRunAux {} (signSlice 0x1d08 1) 0x1d08 1 SymState.init
shrincs_block xmssLeafPrepare := pathRun {} Images.signImage 0x1d10 2 0x1d0c SymState.init
shrincs_block xmssLeafStore := pathRun {} Images.signImage 0x1d08 10 0x1f24 hashBases
shrincs_block xmssMergeStart := pathRun {} Images.signImage 0x1f60 7 0x1f48 SymState.init

private theorem htLeafCount_le (l : Fin 4) : htN l ≤ 1024 := by fin_cases l <;> decide

private theorem xmssLeafBranch_pc (s : MachineState) (l : Fin 4) (lf : Nat)
    (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (hc : s.getReg .x19 = BitVec.ofNat 64 (htN l))
    (hb : lf ≤ htN l) :
    (xmssLeafBranch.res.toState s).pc = if lf < htN l then 0x1d0c else 0x1f48 := by
  change (if !BitVec.ult (s.getReg .x18) (s.getReg .x19) then (0x1f48 : Word) else 0x1d0c) = _
  rw [hl, hc]
  have h := (htLeafCount_le l).trans_lt (by decide : 1024 < 2 ^ 64)
  simp only [BitVec.ult, word_toNat_of_lt _ (hb.trans_lt h), word_toNat_of_lt _ h]
  split <;> simp_all

private theorem xmssLeafStore_steps (s : MachineState) (lf : Nat) (node : Node)
    (hp : s.pc = 0x1f24) (hl : s.getReg .x18 = BitVec.ofNat 64 lf) (hb : lf < 1024)
    (hn : MemNode s 0x2200 node)
    (hi : s.getReg .x31 = 0x2000) (ho : s.getReg .x3 = 0x2200) :
    let dst := 0x5000 + 16 * lf
    let t := xmssLeafStore.res.toState s
    Steps Images.signImage s 9 9 t ∧ t.pc = 0x1d08 ∧ t.getReg .x18 = BitVec.ofNat 64 (lf + 1) ∧
      MemNode t dst node ∧ Frame s t (fun a => a = dst ∨ a = dst + 8) := by
  let dst := 0x5000 + 16 * lf
  let t := xmssLeafStore.res.toState s
  have ha (off : Nat) : (s.getReg .x18 <<< 4) + BitVec.ofNat 64 (0x5000 + off) =
      BitVec.ofNat 64 (dst + off) := by
    rw [hl, word_shiftNat, word_addNat]; congr 1; dsimp [dst]; omega
  have h0 : (s.getReg .x18 <<< 4) + 0x5000 = BitVec.ofNat 64 dst := ha 0
  have h8 : (s.getReg .x18 <<< 4) + 0x5008 = BitVec.ofNat 64 (dst + 8) := ha 8
  have hlim : dst + 16 ≤ 0x9000 := by unfold dst; omega
  have hobl : xmssLeafStore.res.obligs s := by
    change accessValid ((s.getReg .x18 <<< 4) + 0x5008) 8 = true ∧
      accessValid ((s.getReg .x18 <<< 4) + 0x5000) 8 = true
    rw [h8, h0]
    have hmod : dst % 8 = 0 := by unfold dst; omega
    exact ⟨word_access (hlim.trans (by decide)) (by omega),
      word_access ((show dst + 8 ≤ 0x9000 by omega).trans (by decide)) hmod⟩
  have hincr : t.getReg .x18 = BitVec.ofNat 64 (lf + 1) := by
    change s.getReg .x18 + 1 = _; rw [hl]; exact word_addNat lf 1
  refine ⟨hashBasesSteps xmssLeafStore hp hi ho hobl, rfl, hincr, ?_⟩
  apply nodeStore (show dst + 8 < 2 ^ 64 from (show dst + 8 < 0x9000 by omega).trans (by decide))
  intro a
  change (if a = (s.getReg .x18 <<< 4) + 0x5008 then s.getMem 0x2208
    else if a = (s.getReg .x18 <<< 4) + 0x5000 then s.getMem 0x2200 else s.getMem a) = _
  rw [h8, h0, show s.getMem 0x2200 = _ from hn.1, show s.getMem 0x2208 = _ from hn.2]

private def xmssLeafCost (l : Fin 4) : Cost :=
  let calls := (htL l + 1) / 2 + htL l * (htW l - 1)
  ⟨(71 + 55 * (htW l - 1)) * htL l + 613, (200 + 184 * (htW l - 1)) * htL l + 1392,
    calls + 6, calls + 1⟩

private def xmssLeafWrites (l : Fin 4) (sig lf target a : Nat) : Prop :=
  wotsRowWrites l lf target sig a ∨ wotsCompressWrites a ∨
    a = 0x5000 + 16 * lf ∨ a = 0x5000 + 16 * lf + 8

private def wotsSavedNode (h : Hash) (l : Fin 4) (tree : Word) (seed : Node)
    (leaf : Nat) (digit : Nat → Nat) (i : Fin (htL l)) : Node129 :=
  Spec.wotsChainF h l leaf i.val tree (Spec.wotsSkF h seed l tree leaf i.val) 0 (digit i.val)

structure XmssSaved (l : Fin 4) (sig : Nat) (isWide : Fin (htL l) → Bool)
    (nodes : Fin (htL l) → Node129) (s : MachineState) : Prop where
  low : ∀ i : Fin (htL l), MemNode s (sig + 16 * i.val) (node129To128 (nodes i))
  top : wotsTopWord s l = (packWideFold isWide (fun i => (nodes i).2.2) (htL l) le_rfl (0, 0)).1

private theorem wotsEndpoints_topMask_zero (h : Hash) (seed : Node) (l : Fin 4) (tree : Word) (lf : Nat) :
    wotsTopMask (fun j : Fin (htL l) =>
      Spec.wotsChainF h l lf j.val tree (Spec.wotsSkF h seed l tree lf j.val) 0 (htW l - 1)) = 0#64 := by
  have hev : (htW l - 1) % 2 = 0 := by fin_cases l <;> decide
  unfold wotsTopMask
  have hzero : (∑ j : Fin (htL l),
      (Spec.wotsChainF h l lf j.val tree (Spec.wotsSkF h seed l tree lf j.val) 0 (htW l - 1)).2.2.toNat * 2 ^ j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have h0 := Spec.wotsChainF_top_even h l lf j.val tree (Spec.wotsSkF h seed l tree lf j.val)
      (Spec.wotsSkF_top ..) (htW l - 1) hev
    rw [h0]; simp
  rw [hzero]

set_option maxRecDepth 8192 in
/-- Construct the current XMSS leaf and, for the target leaf, save its WOTS signature and dense wide bits. -/
theorem xmssLeaf_steps (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (lf target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree lf target s) (hli : lf < htN l) (htarget : target < htN l)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig)) (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0)
    (hinit : lf = target → wotsTopWord s l = 0 ∧ MemWord s 0x24c8 0) :
    ∃ t c, Segment h s t c ∧ c.Fits (xmssLeafCost l).steps (xmssLeafCost l).cycles
        (xmssLeafCost l).blocks (xmssLeafCost l).calls ∧ XmssLeavesReady l tree (lf + 1) target t ∧
      MemNode t (0x5000 + 16 * lf) (Spec.xmssNodeF h seed l tree 0 lf) ∧
      (lf = target → XmssSaved l sig (fun i => decide (digit i.val % 2 = 1))
        (wotsSavedNode h l tree seed target digit) t) ∧
      Frame s t (xmssLeafWrites l sig lf target) := by
  let b := xmssLeafBranch.res.toState s
  let u := xmssLeafPrepare.res.toState b
  have hp := (xmssLeafBranch_pc s l lf hs.index hs.count hli.le).trans (if_pos hli)
  have hb : Segment h s b ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := s)
    (signSlice_code (by decide) (by decide) (by decide)) (hs.pc ▸ SymState.init_toState s) trivial)
  have hu : Segment h b u ⟨1, 1, 0, 0⟩ := Segment.ordinary h (blockSteps xmssLeafPrepare hp trivial)
  have huel : WotsRowReady l tree lf 0 target u :=
    ⟨rfl, ⟨hs.layer, hs.treeReg, hs.index, rfl, hs.inputBase, hs.outputBase⟩, hs.targetReg, hs.count, hs.width, hs.chains⟩
  have hl := hli.trans_le (htLeafCount_le l)
  have ht := htarget.trans_le (htLeafCount_le l)
  have hsml : 0x2410 + 8 * l.val < 0x2430 := by have := l.isLt; omega
  obtain ⟨v, cv, huv, hcv, hpv, hv, hends, hsav, hfv⟩ :=
    wotsRows h u l tree lf target sig seed digit huel (hl.trans (by decide)) (ht.trans (by decide))
      hk hd hsg hcap halign hmin hbound hinit
  let ends := fun j : Fin (htL l) => Spec.wotsChainF h l lf j.val tree
    (Spec.wotsSkF h seed l tree lf j.val) 0 (htW l - 1)
  let q := reqWotsCompress (htL l) (htL_le_22 l) l.val lf tree ends
  let w := writeHash ((compressResult l).toState v) (h q)
  obtain ⟨cw, hvw, hcw, hpw, hnode, hregs, hfw⟩ :=
    wotsCompress_steps h l lf tree v hpv hv.regs.layer hv.regs.leafReg hv.regs.treeReg (hl.trans (by decide))
      hv.regs.inputBase hv.regs.outputBase hv.chains ends hends (wotsEndpoints_topMask_zero h seed l tree lf)
  let t := xmssLeafStore.res.toState w
  have hidx : w.getReg .x18 = BitVec.ofNat 64 lf := (hregs .x18 (by decide)).trans hv.regs.leafReg
  have hwi : w.getReg .x31 = 0x2000 := (hregs .x31 (by decide)).trans hv.regs.inputBase
  have hwo : w.getReg .x3 = 0x2200 := (hregs .x3 (by decide)).trans hv.regs.outputBase
  obtain ⟨hwt, hpt, hti, htn, hft⟩ := xmssLeafStore_steps w lf (loNode (h q)) hpw hidx hl hnode hwi hwo
  have hwidth : w.getReg .x22 = v.getReg .x22 := by fin_cases l <;> rfl
  have hchains : w.getReg .x23 = v.getReg .x23 := by
    have hh : w.getReg .x23 = BitVec.ofNat 64 (htL l) := by fin_cases l <;> rfl
    exact hh.trans hv.chains.symm
  have hf₂ : Frame s v (xmssLeafWrites l sig lf target) := hfv.weaken (fun _ hw => Or.inl hw)
  have hf₃ : Frame v t (xmssLeafWrites l sig lf target) :=
    (hfw.weaken (fun _ hw => Or.inr (Or.inl hw))).trans (hft.weaken (fun _ hw => Or.inr (Or.inr hw)))
  refine ⟨t, _, (((hb.trans hu).trans huv).trans hvw).trans (Segment.ordinary h hwt), ?_,
    ⟨hpt, (hregs .x8 (by decide)).trans hv.regs.layer, (hregs .x9 (by decide)).trans hv.regs.treeReg, hti,
      (hregs .x19 (by decide)).trans hv.count, (hregs .x20 (by decide)).trans hv.targetReg,
      hwidth.trans hv.width, hchains.trans hv.chains, (show t.getReg .x31 = 0x2000 from rfl),
      (show t.getReg .x3 = 0x2200 from rfl)⟩, htn, ?_, hf₂.trans hf₃⟩
  · have hbC : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have huC : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
    have hwtC : (⟨9, 9, 0, 0⟩ : Cost).Fits 9 9 0 0 := by decide
    obtain ⟨h₀, h₁, h₂, h₃⟩ := ((((hbC.add huC).add hcv).add hcw).add hwtC)
    exact ⟨by dsimp only [Cost.add, xmssLeafCost] at *; omega, by dsimp only [Cost.add, xmssLeafCost] at *; omega,
      by dsimp only [Cost.add, xmssLeafCost] at *; omega, by dsimp only [Cost.add, xmssLeafCost] at *; omega⟩
  · intro he
    subst target
    obtain ⟨hlo, htop⟩ := hsav rfl
    refine ⟨?_, ?_⟩
    · intro j
      have hj := j.isLt
      have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
      exact hft.node (hb.trans (by decide)) (by omega) (by omega)
        (hfw.node (hb.trans (by decide)) (by unfold wotsCompressWrites; omega)
          (by unfold wotsCompressWrites; omega) (hlo j))
    · exact (hft _ (hsml.trans (by decide)) (by omega)).trans
        ((hfw _ (hsml.trans (by decide)) (by unfold wotsCompressWrites; omega)).trans htop)

private def xmssRowsWrites (l : Fin 4) (sig a : Nat) : Prop :=
  (0x2000 ≤ a ∧ a < 0x2220) ∨ (0x3800 ≤ a ∧ a < 0x3960) ∨
    (0x5000 ≤ a ∧ a < 0x9000) ∨ (sig ≤ a ∧ a < sig + 16 * htL l) ∨
    a = 0x24c8 ∨ a = 0x24d0 ∨ a = 0x24d8 ∨ a = 0x2410 + 8 * l.val

/-- Construct the full XMSS leaf row and prepare its first merge level. -/
theorem xmssLeaves (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target sig : Nat) (seed : Node) (digit : Nat → Nat)
    (hs : XmssLeavesReady l tree 0 target s) (htarget : target < htN l)
    (hk : MemNode s 0 seed) (hd : ∀ i < htL l, MemWord s (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)))
    (hsg : MemWord s 0x24a8 (BitVec.ofNat 64 sig))
    (hcnt : MemWord s 0x2498 (BitVec.ofNat 64 (htL l))) (hcap : ∀ i < htL l, digit i ≤ htW l - 1)
    (halign : sig % 8 = 0) (hmin : 16 ≤ sig) (hbound : sig + 16 * htL l ≤ 0xbe0)
    (hinit : wotsTopWord s l = 0) (hpos0 : MemWord s 0x24c8 0) :
    let n := htN l
    let cost := xmssLeafCost l
    ∃ t c, Segment h s t c ∧ c.Fits (cost.steps * n + 7) (cost.cycles * n + 7)
        (cost.blocks * n) (cost.calls * n) ∧ t.pc = 0x1f60 ∧
      XmssLevelState l tree 1 n target (sig + 16 * htL l) t ∧
      NodeRow t 0x5000 n (Spec.xmssNodeF h seed l tree 0) ∧
      XmssSaved l sig (fun i => decide (digit i.val % 2 = 1)) (wotsSavedNode h l tree seed target digit) t ∧
      Frame s t (xmssRowsWrites l sig) := by
  let n := htN l
  let cost := xmssLeafCost l
  let ready := fun lf t => XmssLeavesReady l tree lf target t ∧
    NodeRow t 0x5000 lf (Spec.xmssNodeF h seed l tree 0) ∧
    (target < lf → XmssSaved l sig (fun i => decide (digit i.val % 2 = 1)) (wotsSavedNode h l tree seed target digit) t) ∧
    (lf ≤ target → wotsTopWord t l = 0 ∧ MemWord t 0x24c8 0) ∧ Frame s t (xmssRowsWrites l sig)
  have hn := htLeafCount_le l
  have hL := htL_le_22 l
  have hli := l.isLt
  have htop : 0x2410 + 8 * l.val < 0x2430 := by omega
  have advance (i : Nat) (t : MachineState) (hi : i < n) (ht : ready i t) :
      ∃ u c, Segment h t u c ∧ c.Fits cost.steps cost.cycles cost.blocks cost.calls ∧ ready (i + 1) u := by
    have hk' := ht.2.2.2.2.node (by decide)
      (by unfold xmssRowsWrites; omega) (by unfold xmssRowsWrites; omega) hk
    have hd' (j : Nat) (hj : j < htL l) : MemWord t (0x2320 + 8 * j) (BitVec.ofNat 64 (digit j)) := by
      have hb : 0x2320 + 8 * j < 0x23d0 := by omega
      exact (ht.2.2.2.2 _ (hb.trans (by decide)) (by unfold xmssRowsWrites; omega)).trans (hd j hj)
    have hsg' := (ht.2.2.2.2 0x24a8 (by decide) (by unfold xmssRowsWrites; omega)).trans hsg
    obtain ⟨u, c, hu, hc, hready, hnode, hsave, hf⟩ :=
      xmssLeaf_steps h t l tree i target sig seed digit ht.1 hi htarget hk' hd' hsg' hcap halign hmin hbound
        (fun h => ht.2.2.2.1 (h ▸ le_rfl))
    have hi' := hi.trans_le hn
    refine ⟨u, c, hu, hc, hready, ?_, ?_, ?_, ht.2.2.2.2.trans (hf.weaken ?_)⟩
    · intro k hk
      by_cases he : k = i
      · simpa only [he] using hnode
      · have hb : 0x5000 + 16 * k + 8 < 0x9000 := by omega
        exact hf.node (hb.trans (by decide))
          (by unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)
          (by unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega) (ht.2.1 k (by omega))
    · intro hbefore
      by_cases he : i = target
      · exact hsave he
      · have hh := ht.2.2.1 (by omega)
        refine ⟨?_, ?_⟩
        · intro j
          have hj := j.isLt
          have hb : sig + 16 * j.val + 8 < 0xbe0 := by omega
          apply hf.node (hb.trans (by decide)) _ _ (hh.low j)
          all_goals unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega
        · exact (hf _ (htop.trans (by decide)) (by
            unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)).trans hh.top
    · intro hbefore
      exact ⟨(hf _ (htop.trans (by decide)) (by
          unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)).trans (ht.2.2.2.1 (by omega)).1,
        (hf 0x24c8 (by decide) (by
          unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites; omega)).trans (ht.2.2.2.1 (by omega)).2⟩
    · intro a ha
      unfold xmssLeafWrites wotsRowWrites wotsPrfScratch wotsCompressWrites at ha
      unfold xmssRowsWrites
      omega
  have hst : ready 0 s :=
    ⟨hs, fun i h => (Nat.not_lt_zero i h).elim, fun h => (Nat.not_lt_zero _ h).elim,
      fun _ => ⟨hinit, hpos0⟩, Frame.refl _ _⟩
  obtain ⟨t, c, ht, hc, hdone⟩ := countedLoop h ready cost.steps cost.cycles cost.blocks cost.calls advance s hst
  let u := xmssLeafBranch.res.toState t
  have hpu := (xmssLeafBranch_pc t l n hdone.1.index hdone.1.count le_rfl).trans (if_neg (Nat.lt_irrefl _))
  have hu : Segment h t u ⟨1, 1, 0, 0⟩ := Segment.ordinary h (signBlockSteps xmssLeafBranch (s := t)
    (signSlice_code (by decide) (by decide) (by decide)) (hdone.1.pc ▸ SymState.init_toState t) trivial)
  let v := xmssMergeStart.res.toState u
  have hv : Segment h u v ⟨6, 6, 0, 0⟩ := Segment.ordinary h (blockSteps xmssMergeStart hpu trivial)
  have hd' : v.getReg .x21 = BitVec.ofNat 64 (sig + 16 * htL l) := by
    change t.getMem 0x24a8#64 + (t.getMem 0x2498#64 <<< 4) = _
    have hs' := (hdone.2.2.2.2 0x24a8 (by decide) (by unfold xmssRowsWrites; omega)).trans hsg
    have hc' := (hdone.2.2.2.2 0x2498 (by decide) (by unfold xmssRowsWrites; omega)).trans hcnt
    rw [hs', hc', word_shiftNat, word_addNat]
    congr 1; omega
  have hsav := hdone.2.2.1 htarget
  refine ⟨v, _, (ht.trans hu).trans hv, ?_, rfl,
    ⟨hdone.1.layer, hdone.1.treeReg, rfl, hdone.1.count, hdone.1.inputBase, hdone.1.outputBase,
      hdone.1.targetReg, hd'⟩, fun i hi => ⟨(hdone.2.1 i hi).1, (hdone.2.1 i hi).2⟩,
    ⟨fun i => ⟨(hsav.low i).1, (hsav.low i).2⟩, hsav.top⟩, hdone.2.2.2.2⟩
  have hb : (⟨1, 1, 0, 0⟩ : Cost).Fits 1 1 0 0 := by decide
  have hh : (⟨6, 6, 0, 0⟩ : Cost).Fits 6 6 0 0 := by decide
  simpa only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] using (hc.add hb).add hh

/-! ### Complete Hypertree Layer (`htLayer_steps`, `htDone_steps`) -/

abbrev htSignatureBase (l : Fin 4) : Nat := 128 + htSigOff l

private theorem htSignature_bounds (l : Fin 4) :
    htSignatureBase l % 8 = 0 ∧ 16 ≤ htSignatureBase l ∧
    htSignatureBase l + 16 * (htL l + htH l) ≤ 0xbe0 := by fin_cases l <;> decide

structure HtLayerStored (l : Fin 4) (sig : Spec.HtLayerSig l) (s : MachineState) : Prop where
  wots : ∀ j : Fin (htL l), MemNode s (htSignatureBase l + 16 * j.val) (sig.wots j)
  auth : ∀ j : Fin (htH l), MemNode s (htSignatureBase l + 16 * htL l + 16 * j.val) (sig.auth j)
  top : MemWord s (0x2410 + 8 * l.val) (sig.hi.setWidth 64)
  counter : MemWord s (0x23e0 + 8 * l.val) (sig.ctr.setWidth 64)

def htDetBlocks (l : Fin 4) : Nat := ![589823, 964607, 684543, 394697] l
def htDetCalls (l : Fin 4) : Nat := ![587263, 959487, 681983, 392602] l

private theorem htBodyCost (l : Fin 4) :
    (xmssLeafCost l).steps * htN l + 7 + (33 * htH l + 39 * (htN l - 1) + 2) + 21 ≤ 70000000 ∧
    (xmssLeafCost l).cycles * htN l + 7 + (33 * htH l + 168 * (htN l - 1) + 2) + 21 ≤ 250000000 ∧
    (xmssLeafCost l).blocks * htN l + (htN l - 1) = htDetBlocks l ∧
    (xmssLeafCost l).calls * htN l + (htN l - 1) = htDetCalls l := by
  fin_cases l <;> decide

def layerBodyWrites (l : Fin 4) (a : Nat) : Prop :=
  (htSignatureBase l ≤ a ∧ a < htSignatureBase l + 16 * (htL l + htH l)) ∨
    (0x2000 ≤ a ∧ a < 0x23d0) ∨ a = 0x23e0 + 8 * l.val ∨ a = 0x2410 + 8 * l.val ∨
    a = 0x2480 ∨ a = 0x24c8 ∨ a = 0x24d0 ∨ a = 0x24d8 ∨ (0x3800 ≤ a ∧ a < 0x3960) ∨ (0x5000 ≤ a ∧ a < 0x9000)

private theorem htCtr_ofNat (l : Fin 4) (ctr : Nat) (hc : ctr ≤ htGm l) :
    (BitVec.ofNat (htCtrBits l) ctr).setWidth 64 = BitVec.ofNat 64 ctr := by
  have hb : ctr < 2 ^ htCtrBits l := hc.trans_lt (by fin_cases l <;> decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, BitVec.toNat_ofNat]

/-- Finish one accepted hypertree layer and advance the machine to its next layer. -/
theorem xmssBuild (h : Hash) (s : MachineState) (l : Fin 4) (tree : Word)
    (target ctr : Nat) (child seed : Node) (hs : WotsFound h l tree target ctr child s)
    (htarget : target < htN l) (hk : MemNode s 0 seed) (htop : wotsTopWord s l = 0) :
    let ans := h (reqWotsDigest l.val target ctr tree child)
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    let w129 : Fin (htL l) → Node129 := fun j =>
      Spec.wotsChainF h l target j.val tree (Spec.wotsSkF h seed l tree target j.val) 0 (extractDigit l lo hi j)
    let sig : Spec.HtLayerSig l :=
      ⟨fun j => node129To128 (w129 j), Spec.xmssAuthF h seed l tree target,
       Spec.packWideBits (htMaxOdd l) (Spec.wotsSlotWide l lo hi) (fun j => (w129 j).2.2),
       BitVec.ofNat (htCtrBits l) ctr⟩
    ∃ t c, Segment h s t c ∧ c.Fits 70000000 250000000 (htDetBlocks l) (htDetCalls l) ∧
      t.pc = 0x1a64 ∧ MemWord t 0x2480 (BitVec.ofNat 64 (l.val + 1)) ∧
      MemNode t 0x2240 (Spec.xmssRootF h seed l tree) ∧ t.getReg .x31 = 0x2000 ∧ t.getReg .x3 = 0x2200 ∧
      HtLayerStored l sig t ∧ Frame s t (layerBodyWrites l) := by
  let ans := h (reqWotsDigest l.val target ctr tree child)
  let lo := wotsLoMask (ans.extractLsb' 0 64)
  let hi := ans.extractLsb' 64 64
  let digit := fun i => if hi' : i < htL l then extractDigit l lo hi ⟨i, hi'⟩ else 0
  let sig := htSignatureBase l
  let auth := sig + 16 * htL l
  let u := (xmssInitResult l).toState s
  obtain ⟨hu, hr, hctr, hpos0, hfu⟩ := xmssInit_steps h s l tree target ctr child hs
  have hb := htSignature_bounds l
  have hL := htL_le_22 l
  have hpos := l.isLt
  have htopN : 0x2410 + 8 * l.val < 0x2430 := by omega
  have hctrN : 0x23e0 + 8 * l.val < 0x2400 := by omega
  have hsg : MemWord u 0x24a8 (BitVec.ofNat 64 sig) := (hfu 0x24a8 (by decide) (by omega)).trans hs.params.sigPtr
  have hchain : MemWord u 0x2498 (BitVec.ofNat 64 (htL l)) := (hfu 0x2498 (by decide) (by omega)).trans hs.params.chains
  have hk' : MemNode u 0 seed := hfu.node (by decide) (by omega) (by omega) hk
  have htop' : wotsTopWord u l = 0 := (hfu _ (htopN.trans (by decide)) (by omega)).trans htop
  have hdigits (i : Nat) (hi' : i < htL l) : MemWord u (0x2320 + 8 * i) (BitVec.ofNat 64 (digit i)) := by
    rw [show digit i = _ from dif_pos hi']
    have haddr : 0x2320 + 8 * i < 0x23d0 := by omega
    exact (hfu _ (haddr.trans (by decide)) (by omega)).trans (hs.digits ⟨i, hi'⟩)
  have hcap (i : Nat) (hi' : i < htL l) : digit i ≤ htW l - 1 := by
    have hlt := extractDigit_lt_w l lo hi ⟨i, hi'⟩
    rw [show digit i = _ from dif_pos hi']; omega
  have hspan : auth + 16 * htH l ≤ 0xbe0 := by dsimp [auth, sig]; omega
  have hspan' : sig + 16 * htL l ≤ 0xbe0 := by dsimp [auth] at hspan; omega
  obtain ⟨v, cv, huv, hcv, hpv, hv, hrows, hsave, hfv⟩ :=
    xmssLeaves h u l tree target sig seed digit hr htarget hk' hdigits hsg hchain hcap
      hb.1 hb.2.1 hspan' htop' hpos0
  obtain ⟨w, cw, hvw, hcw, hpw, hwl, hwi, hwo, hroot, hauth, hfw⟩ :=
    xmssLevels h seed l tree auth target htarget hspan (by dsimp [auth]; omega)
      (htH l) 0 v (Nat.zero_add _) hpv (by simpa only [Spec.xmssLevelCount, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero, auth] using hv) hrows
  let t := xmssFinish.res.toState w
  obtain ⟨hwt, hpt, htRoot, htLayer, hft⟩ := xmssFinish_steps hpw hwl hroot
  have hf₁ : Frame s u (layerBodyWrites l) := hfu.weaken (fun a h => by unfold layerBodyWrites; omega)
  have hf₂ : Frame u v (layerBodyWrites l) := hfv.weaken (fun a h => by
    unfold xmssRowsWrites at h; unfold layerBodyWrites; dsimp [sig] at h; omega)
  have hf₃ : Frame v t (layerBodyWrites l) :=
    (hfw.weaken (fun a h => by
      unfold layerBodyWrites; unfold wotsScratch at h; dsimp [auth, sig] at h; omega)).trans
    (hft.weaken (fun a h => by unfold layerBodyWrites; omega))
  refine ⟨t, _, (((Segment.ordinary h hu).trans huv).trans hvw).trans (Segment.ordinary h hwt), ?_,
    hpt, htLayer, htRoot, hwi, hwo, ?_, (hf₁.trans hf₂).trans hf₃⟩
  · have hc := htBodyCost l
    have ha := hcv.1
    have hb := hcv.2.1
    have hw := hcw.1
    have hw' := hcw.2.1
    change cw.steps ≤ 33 * htH l + 39 * (htN l - 1) + 2 at hw
    change cw.cycles ≤ 33 * htH l + 168 * (htN l - 1) + 2 at hw'
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 12 + cv.steps + cw.steps + 9 ≤ _; omega
    · change 12 + cv.cycles + cw.cycles + 9 ≤ _; omega
    · change 0 + cv.blocks + cw.blocks + 0 = _
      rw [hcv.2.2.1, hcw.2.2.1]
      simpa only [Nat.zero_add, Nat.add_zero, Spec.xmssLevelCount] using hc.2.2.1
    · change 0 + cv.calls + cw.calls + 0 = _
      rw [hcv.2.2.2, hcw.2.2.2]
      simpa only [Nat.zero_add, Nat.add_zero, Spec.xmssLevelCount] using hc.2.2.2
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hi' := i.isLt
      have hlast : sig + 16 * i.val + 8 < 0xbe0 := by dsimp [auth] at hspan; omega
      have hs' := hft.node (hlast.trans (by decide)) (by omega) (by omega)
        (hfw.node (hlast.trans (by decide)) (by unfold wotsScratch; dsimp [auth]; omega)
          (by unfold wotsScratch; dsimp [auth]; omega) (hsave.low i))
      simpa only [wotsSavedNode, digit, dif_pos hi', sig] using hs'
    · intro i
      have hi' := i.isLt
      have hb' : auth + 16 * i.val + 8 < 0xbe0 := by omega
      exact hft.node (hb'.trans (by decide)) (by omega) (by omega) (hauth i (by omega))
    · have hacc : wotsAccept l lo hi = true := by
        have hwa := hs.accepted
        unfold wotsAnswer at hwa
        exact (Bool.and_eq_true _ _ |>.mp hwa).2
      have hcapW : Spec.wideTotal (Spec.wotsSlotWide l lo hi) ≤ htMaxOdd l :=
        Spec.wideTotal_wotsSlotWide_le l lo hi hacc
      have hmax64 : htMaxOdd l ≤ 64 := by fin_cases l <;> decide
      have hisWide : (fun i : Fin (htL l) => decide (digit i.val % 2 = 1)) = Spec.wotsSlotWide l lo hi := by
        funext i; simp only [Spec.wotsSlotWide, wotsStepWide, digit, dif_pos i.isLt]
      have hbits : (fun i : Fin (htL l) => (wotsSavedNode h l tree seed target digit i).2.2) =
          fun i => (Spec.wotsChainF h l target i.val tree (Spec.wotsSkF h seed l tree target i.val) 0
            (extractDigit l lo hi i)).2.2 := by
        funext i; simp only [wotsSavedNode, digit, dif_pos i.isLt]
      have htopEq : wotsTopWord v l =
          (Spec.packWideBits (htMaxOdd l) (Spec.wotsSlotWide l lo hi)
            (fun i => (Spec.wotsChainF h l target i.val tree (Spec.wotsSkF h seed l tree target i.val) 0
              (extractDigit l lo hi i)).2.2)).setWidth 64 := by
        rw [hsave.top, hisWide, hbits, packWideFold_full _ _ hcapW hmax64 0 0]
        simp
      exact (hft _ (htopN.trans (by decide)) (by omega)).trans
        ((hfw _ (htopN.trans (by decide)) (by unfold wotsScratch; omega)).trans htopEq)
    · rw [htCtr_ofNat l ctr hs.withinLimit]
      exact (hft _ (hctrN.trans (by decide)) (by omega)).trans
        ((hfw _ (hctrN.trans (by decide)) (by unfold wotsScratch; omega)).trans
          ((hfv _ (hctrN.trans (by decide)) (by unfold xmssRowsWrites; omega)).trans hctr))

structure HtLayerInput (layer : Nat) (addr : Word) (seed child : Node) (s : MachineState) : Prop where
  pc : s.pc = 0x1a64
  layerMem : MemWord s 0x2480 (BitVec.ofNat 64 layer)
  addressMem : MemWord s 0x2478 addr
  inputBase : s.getReg .x31 = 0x2000
  outputBase : s.getReg .x3 = 0x2200
  seedMem : MemNode s 0 seed
  childMem : MemNode s 0x2240 child

def htTrials (h : Hash) (idx : Nat) (l : Fin 4) (child : Node) : Nat :=
  Spec.findCtrSteps (wotsTrialAccept h l (Spec.htTreeAddr idx l) (Spec.htLeafIdx idx l) child) (htGm l + 1) 0

def layerWrites (l : Fin 4) (a : Nat) : Prop :=
  layerBodyWrites l a ∨ (0x2478 ≤ a ∧ a < 0x24f0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Sign one hypertree layer, with an explicit continuation for a failed grind. -/
theorem htLayer_steps (h : Hash) (s : MachineState) (idx : Fin HT_TOTAL_TREES) (l : Fin 4)
    (seed child : Node) (hs : HtLayerInput l.val (BitVec.ofNat 64 (idx.val / 2 ^ Spec.layerShift l)) seed child s)
    (htop : wotsTopWord s l = 0) :
    let tries := htTrials h idx.val l child
    ∃ t c, Segment h s t c ∧ Frame s t (layerWrites l) ∧
      match Spec.v3SignHtLayerF h seed idx.val l child with
      | none => t.pc = 0x1ccc ∧ c.Fits (75 + 302 * tries) (95 + 571 * tries) tries tries
      | some (ls, root) => HtLayerInput (l.val + 1) (Spec.htTreeAddr idx.val l) seed root t ∧
        HtLayerStored l ls t ∧ c.Fits (75 + 302 * tries + 70000000) (95 + 571 * tries + 250000000)
          (tries + htDetBlocks l) (tries + htDetCalls l) := by
  let lf := Spec.htLeafIdx idx.val l
  let ta := Spec.htTreeAddr idx.val l
  have hlf : lf < htN l := Spec.htLeafIdx_lt_htN idx l
  have hl := (hlf.trans_le (htLeafCount_le l)).trans (by decide : 1024 < 4096)
  obtain ⟨u, ca, hsu, hc, hstart, hfu⟩ := htStart_steps l idx child s hs.pc hs.layerMem hs.addressMem hs.inputBase hs.outputBase hs.childMem
  have hsu' : Segment h s u ca := by
    have hb := hc.2.2.1
    have hq := hc.2.2.2
    cases ca; subst_vars; exact Segment.ordinary h hsu
  obtain ⟨v, cb, huv, hcv, hfv, hend⟩ := wotsGrind h l ta lf child u hl hstart
  have hfv' : Frame s v (layerWrites l) := (hfu.weaken (fun _ hw => Or.inr hw)).trans
    (hfv.weaken (fun a ha => by
      unfold layerBodyWrites
      exact Or.inl (Or.inr (Or.inl (by rcases ha with ha | ha <;> omega)))))
  have hcv' := hc.add hcv
  have hseed : MemNode v 0 seed := hfv'.node (by decide)
    (by unfold layerWrites layerBodyWrites; have h := (htSignature_bounds l).2.1; omega)
    (by unfold layerWrites layerBodyWrites; have h := (htSignature_bounds l).2.1; omega) hs.seedMem
  have hsmall := l.isLt
  have htop' : wotsTopWord v l = 0 := by
    have ha := (show 0x2410 + 8 * l.val < 0x2430 by omega).trans (by decide : 0x2430 < 2 ^ 64)
    exact (hfv _ ha (by omega)).trans ((hfu _ ha (by omega)).trans htop)
  have htreeMem : MemWord v 0x2478 ta := (hfv 0x2478 (by decide) (by decide)).trans hstart.treeMem
  cases hcase : Spec.findWotsCtrF h l lf ta child with
  | none =>
    have hp : v.pc = 0x1ccc := by simpa only [hcase] using hend
    have hspec : Spec.v3SignHtLayerF h seed idx.val l child = none := by
      unfold Spec.v3SignHtLayerF
      change (Spec.findWotsCtrF h l lf ta child >>= _) = none
      rw [hcase]; rfl
    refine ⟨v, _, hsu'.trans huv, hfv', ?_⟩
    rw [hspec]
    exact ⟨hp, by simpa only [htTrials, Nat.zero_add] using hcv'⟩
  | some ctr =>
    have hfound : WotsFound h l ta lf ctr child v := by simpa only [hcase] using hend
    obtain ⟨t, cc, hvt, hct, htpc, htlay, htroot, hti, hto, hstored, hft⟩ :=
      xmssBuild h v l ta lf ctr child seed hfound hlf hseed htop'
    let ans := h (reqWotsDigest l.val lf ctr ta child)
    let lo := wotsLoMask (ans.extractLsb' 0 64)
    let hi := ans.extractLsb' 64 64
    let w129 : Fin (htL l) → Node129 := fun j =>
      Spec.wotsChainF h l lf j.val ta (Spec.wotsSkF h seed l ta lf j.val) 0 (extractDigit l lo hi j)
    let ls : Spec.HtLayerSig l := {
      wots := fun j => node129To128 (w129 j)
      auth := Spec.xmssAuthF h seed l ta lf
      hi := Spec.packWideBits (htMaxOdd l) (Spec.wotsSlotWide l lo hi) (fun j => (w129 j).2.2)
      ctr := BitVec.ofNat (htCtrBits l) ctr }
    have hspec : Spec.v3SignHtLayerF h seed idx.val l child = some (ls, Spec.xmssRootF h seed l ta) := by
      unfold Spec.v3SignHtLayerF
      change (Spec.findWotsCtrF h l lf ta child >>= _) = _
      rw [hcase]; rfl
    have theta : MemWord t 0x2478 ta := (hft 0x2478 (by decide) (by
      have hb := (htSignature_bounds l).2.2
      have hi' := l.isLt
      unfold layerBodyWrites; omega)).trans htreeMem
    have hk : MemNode t 0 seed := hft.node (by decide)
      (by unfold layerBodyWrites; have h := (htSignature_bounds l).2.1; omega)
      (by unfold layerBodyWrites; have h := (htSignature_bounds l).2.1; omega) hseed
    refine ⟨t, _, (hsu'.trans huv).trans hvt, hfv'.trans (hft.weaken (fun _ hw => Or.inl hw)), ?_⟩
    rw [hspec]
    exact ⟨⟨htpc, htlay, theta, hti, hto, hk, htroot⟩, hstored,
      by simpa only [htTrials, Nat.zero_add] using hcv'.add hct⟩

shrincs_block htDone := pathRun {} Images.signImage 0x20a0 5 0x1a64
  { SymState.init with mem := [(⟨none, 0x2480⟩, .c 4)] }

/-- Exit the hypertree loop after its fourth layer (`0x1a64 → 0x20a0`). -/
theorem htDone_steps (h : Hash) (s : MachineState) (hp : s.pc = 0x1a64)
    (hl : MemWord s 0x2480 4) :
    let t := htDone.res.toState s
    Segment h s t ⟨4, 4, 0, 0⟩ ∧ t.pc = 0x20a0 ∧ Frame s t (fun _ => False) := by
  have he : ({ SymState.init with mem := [(⟨none, 0x2480⟩, .c 4)] } : SymState).toState s 0x1a64 = s := by
    rw [← hp]
    apply MachineState.ext' <;> try rfl
    · funext r; cases r <;> rfl
    · funext a
      change (if a = 0x2480 then 4 else s.getMem a) = s.getMem a
      split
      · rename_i h'; rw [h']; exact hl.symm
      · rfl
  have hrun := (pathRun_sound {} Images.signImage 0x20a0 s _ _ _ _ htDone
    ((Oblig.all_iff s _).mp trivial)).1
  rw [he] at hrun
  refine ⟨Segment.ordinary h hrun, rfl, ?_⟩
  intro j hj _
  change (if BitVec.ofNat 64 j = 0x2480 then 4 else s.getMem (BitVec.ofNat 64 j)) = _
  split
  · rename_i h'; rw [h']; exact hl.symm
  · rfl

end ShrincsGolfCandidate.V3.SignHtRefinement
