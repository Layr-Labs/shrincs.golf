import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyHMsgGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

private def gate0 := verify_block_1ac0
private def gate3 := verify_block_1ae8.take 5
private def failure := verify_block_1b00.take 1

shrincs_block gate0Block := symRun {} gate0 0x1000#64 7
shrincs_block verifyGate2Block := symRun {} verify_block_1ad8 0x1000#64 5
shrincs_block signGate2Block := symRun {} sign_block_17e8 0x1000#64 5
shrincs_block gate3Block := symRun {} gate3 0x1000#64 6
shrincs_block failureBlock := symRun {} failure 0x1000#64 2

private theorem gateWord0 (w : Word) :
    BitVec.ult 0xffffd87fffffffff#64 w =
      !decide (w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG) := by
  have he : 0xffffd87fffffffff < w.toNat ↔
      ¬ w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG := by
    simp only [BGS_GATE_LIM, BGS_T_MSG]
    omega
  change decide (0xffffd87fffffffff < w.toNat) = _
  by_cases h : w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG
  · have hn : ¬ 0xffffd87fffffffff < w.toNat := fun h' => he.mp h' h
    rw [decide_eq_false hn, decide_eq_true h]
    rfl
  · rw [decide_eq_true (he.mpr h), decide_eq_false h]
    rfl

private theorem gateWord2 (w : Word) :
    BitVec.ult (BitVec.ofNat 64 (BGS_LIM2 - 1)) w =
      !decide (w.toNat < BGS_LIM2) := by
  have he : (BitVec.ofNat 64 (BGS_LIM2 - 1)).toNat < w.toNat ↔ ¬ w.toNat < BGS_LIM2 := by
    simp only [bgs_lim2_eq, BitVec.toNat_ofNat]
    omega
  unfold BitVec.ult
  by_cases h : w.toNat < BGS_LIM2
  · have hn : ¬ (BitVec.ofNat 64 (BGS_LIM2 - 1)).toNat < w.toNat := fun h' => he.mp h' h
    rw [decide_eq_false hn, decide_eq_true h]
    rfl
  · rw [decide_eq_true (he.mpr h), decide_eq_false h]
    rfl

private def limitWord : Bytes 8 := BitVec.ofNat 64 (BGS_LIM2 - 1)

private theorem dataWord (image : Image) (s : MachineState) (hr : RodataAt image s)
    (hal : dataBase image % 8 = 0) (hbound : dataBase image + 8 < 2 ^ 64)
    (hlen : 8 ≤ image.data.length)
    (hbytes : ∀ i : Fin 8, image.data.getD i.val 0#8 = limitWord.extractLsb' (8 * i.val) 8) :
    s.getMem (BitVec.ofNat 64 (dataBase image)) = limitWord := by
  let addr := BitVec.ofNat 64 (dataBase image)
  have hNat : addr.toNat = dataBase image := bv_ofNat_toNat_of_lt (by omega)
  have hb (i : Nat) (hi : i < 8) :
      s.getByte (addr + BitVec.ofNat 64 i) = limitWord.extractLsb' (8 * i) 8 := by
    rw [show addr + BitVec.ofNat 64 i = BitVec.ofNat 64 (dataBase image + i) from
      bv_ofNat_add _ _, hr i (by omega)]
    exact hbytes ⟨i, hi⟩
  have hw := getMem_of_getByte s addr limitWord (by rwa [hNat]) (by rwa [hNat]) hb 0 (by decide)
  simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
    show ∀ v : Word, v.extractLsb' 0 64 = v by intro v; apply BitVec.eq_of_toNat_eq; simp] using hw

private theorem verifyDataWord (s : MachineState) (hr : RodataAt verifyImage s) :
    s.getMem verifyDataBase = limitWord := by
  have hl : 8 ≤ verifyImage.data.length := by
    simp only [verifyImage, verifyRodataBytes_length]
    decide
  have hb (i : Fin 8) : verifyImage.data.getD i.val 0#8 = limitWord.extractLsb' (8 * i.val) 8 := by
    simp only [verifyImage, List.getD, verifyRodataBytes, List.getElem?_map]
    have hi : i.val < 135271 := by have := i.isLt; omega
    rw [List.getElem?_eq_getElem (by simpa only [List.length_range] using hi), List.getElem_range]
    fin_cases i <;> rfl
  simpa only [dataBase_verify] using dataWord _ s hr (by rw [dataBase_verify])
    (by rw [dataBase_verify]; decide) hl hb

private theorem signDataWord (s : MachineState) (hr : RodataAt signImage s) :
    s.getMem signDataBase = limitWord := by
  simpa only [dataBase_sign] using dataWord _ s hr (by rw [dataBase_sign])
    (by rw [dataBase_sign]; decide) (by decide) (by intro i; fin_cases i <;> decide)

abbrev GateState (s t : MachineState) : Prop :=
  RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a

private theorem first {image : Image} {entry : Word} (hc : CodeAt image entry gate0)
    (s : MachineState) (hp : s.pc = entry) (w : Word) (hw : s.getMem 0x1180#64 = w) :
    ∃ t, Steps image s 6 6 t ∧ GateState s t ∧ t.getReg .x10 = 0x1000#64 ∧
      t.pc = if w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG
        then entry + 24#64 else entry + 64#64 := by
  let t := gate0Block.res.st.toState s (gate0Block.res.pc.eval s + (entry - 0x1000#64))
  have ho : gate0Block.res.obligs s := by
    simp [Result.obligs, gate0Block.res, Oblig.all]
  refine ⟨t, symRun_reloc gate0Block (by decide) hc s hp ho,
    ⟨SymState.regsPreserved (st := gate0Block.res.st) rfl s _,
      SymState.memEq_of_nil (st := gate0Block.res.st) rfl s _⟩, rfl, ?_⟩
  change (if BitVec.ult 0xffffd87fffffffff#64 (s.getMem 0x1180#64) then 0x1040#64 else 0x1018#64) +
      (entry - 0x1000#64) = _
  rw [hw]
  rw [gateWord0 w]
  by_cases h : w.toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG
  · rw [decide_eq_true h, if_pos h]
    exact bv_reloc_pc0 entry 24#64
  · rw [decide_eq_false h, if_neg h]
    exact bv_reloc_pc0 entry 64#64

private theorem third {image : Image} {entry : Word} (hc : CodeAt image entry gate3)
    (s : MachineState) (hp : s.pc = entry) (hbase : s.getReg .x10 = 0x1000#64)
    (w : Word) (hw : s.getMem 0x1198#64 = w) :
    ∃ t, Steps image s 5 5 t ∧ GateState s t ∧ t.pc = entry + 20#64 ∧
      t.getReg .x10 = (if w.toNat < BGS_LIM3 then 1#64 else 0#64) := by
  let t := gate3Block.res.st.toState s (gate3Block.res.pc.eval s + (entry - 0x1000#64))
  have ho : gate3Block.res.obligs s := by
    simp [Result.obligs, gate3Block.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hbase]
    decide
  refine ⟨t, symRun_reloc gate3Block (by decide) hc s hp ho,
    ⟨SymState.regsPreserved (st := gate3Block.res.st) rfl s _,
      SymState.memEq_of_nil (st := gate3Block.res.st) rfl s _⟩, ?_, ?_⟩
  · change (0x1000#64 + 20#64) + (entry - 0x1000#64) = _
    exact bv_reloc_pc0 entry 20#64
  · change (if BitVec.ult (s.getMem (s.getReg .x10 + 0x198#64)) 0xfffc18ca42b00000#64 then 1 else 0) = _
    rw [hbase, show (0x1000#64 : Word) + 0x198#64 = 0x1198#64 from rfl, hw]
    simp only [BitVec.ult, bgs_lim3_eq, decide_eq_true_eq]
    rfl

private theorem reject {image : Image} {entry : Word} {code : List (BitVec 32)}
    (hc : CodeAt image entry code) (hf : code.take 1 = failure)
    (hret : code[1]? = some 0x00008067#32) (hlen : 1 ≤ code.length)
    (s : MachineState) (hp : s.pc = entry) :
    ∃ t, Steps image s 2 2 t ∧ GateState s t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 0#64 := by
  have hcode : CodeAt image entry failure := by
    simpa only [List.drop_zero, hf, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      CodeAt.sub hc 0 1 hlen
  let u := failureBlock.res.st.toState s (failureBlock.res.pc.eval s + (entry - 0x1000#64))
  have ho : failureBlock.res.obligs s := by simp [Result.obligs, failureBlock.res, Oblig.all]
  have hs := symRun_reloc failureBlock (by decide) hcode s hp ho
  have hu : u.pc = entry + 4#64 := by
    change (0x1000#64 + 4#64) + (entry - 0x1000#64) = _
    exact bv_reloc_pc0 entry 4#64
  have hr := Steps.of_ret hc 1 hret u hu
  refine ⟨_, hs.trans hr, ⟨?_, ?_⟩, rfl, rfl⟩
  · exact SymState.regsPreserved (st := failureBlock.res.st) rfl s _
  · exact SymState.memEq_of_nil (st := failureBlock.res.st) rfl s _

private theorem second_pc (entry : Word) (w : Word) :
    (if BitVec.ult limitWord w then 0x1028#64 else 0x1010#64) + (entry - 0x1000#64) =
      if w.toNat < BGS_LIM2 then entry + 16#64 else entry + 40#64 := by
  rw [limitWord, gateWord2]
  by_cases h : w.toNat < BGS_LIM2
  · rw [decide_eq_true h, if_pos h]
    exact bv_reloc_pc0 entry 16#64
  · rw [decide_eq_false h, if_neg h]
    exact bv_reloc_pc0 entry 40#64

private theorem verifySecond (s : MachineState) (hp : s.pc = 0x1ad8#64)
    (hbase : s.getReg .x10 = 0x1000#64) (w : Word)
    (hw : s.getMem 0x1190#64 = w) (hc : s.getMem verifyDataBase = limitWord) :
    ∃ t, Steps verifyImage s 4 4 t ∧ GateState s t ∧ t.getReg .x10 = 0x1000#64 ∧
      t.pc = if w.toNat < BGS_LIM2 then 0x1ae8#64 else 0x1b00#64 := by
  let t := verifyGate2Block.res.st.toState s
    (verifyGate2Block.res.pc.eval s + (0x1ad8#64 - 0x1000#64))
  have ho : verifyGate2Block.res.obligs s := by
    simp [Result.obligs, verifyGate2Block.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hbase]
    decide
  refine ⟨t, symRun_reloc verifyGate2Block (by decide) codeAt_verify_block_1ad8 s hp ho,
    ⟨SymState.regsPreserved (st := verifyGate2Block.res.st) rfl s _,
      SymState.memEq_of_nil (st := verifyGate2Block.res.st) rfl s _⟩, hbase, ?_⟩
  change (if BitVec.ult (s.getMem verifyDataBase) (s.getMem (s.getReg .x10 + 0x190#64))
      then 0x1028#64 else 0x1010#64) + (0x1ad8#64 - 0x1000#64) = _
  rw [hc, hbase, show (0x1000#64 : Word) + 0x190#64 = 0x1190#64 from rfl, hw]
  exact second_pc _ _

private theorem signSecond (s : MachineState) (hp : s.pc = 0x17e8#64)
    (hbase : s.getReg .x10 = 0x1000#64) (w : Word)
    (hw : s.getMem 0x1190#64 = w) (hc : s.getMem signDataBase = limitWord) :
    ∃ t, Steps signImage s 4 4 t ∧ GateState s t ∧ t.getReg .x10 = 0x1000#64 ∧
      t.pc = if w.toNat < BGS_LIM2 then 0x17f8#64 else 0x1810#64 := by
  let t := signGate2Block.res.st.toState s
    (signGate2Block.res.pc.eval s + (0x17e8#64 - 0x1000#64))
  have ho : signGate2Block.res.obligs s := by
    simp [Result.obligs, signGate2Block.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hbase]
    decide
  refine ⟨t, symRun_reloc signGate2Block (by decide) codeAt_sign_block_17e8 s hp ho,
    ⟨SymState.regsPreserved (st := signGate2Block.res.st) rfl s _,
      SymState.memEq_of_nil (st := signGate2Block.res.st) rfl s _⟩, hbase, ?_⟩
  change (if BitVec.ult (s.getMem signDataBase) (s.getMem (s.getReg .x10 + 0x190#64))
      then 0x1028#64 else 0x1010#64) + (0x17e8#64 - 0x1000#64) = _
  rw [hc, hbase, show (0x1000#64 : Word) + 0x190#64 = 0x1190#64 from rfl, hw]
  exact second_pc _ _

private theorem GateState.trans {s t u : MachineState} (hst : GateState s t) (htu : GateState t u) :
    GateState s u :=
  ⟨fun r hr => (htu.1 r hr).trans (hst.1 r hr), fun a => (htu.2 a).trans (hst.2 a)⟩

private theorem finish {image : Image} {entry : Word} {code : List (BitVec 32)}
    (hc : CodeAt image entry code) (hr : code[5]? = some 0x00008067#32)
    (hlen : 5 ≤ code.length) (htake : code.take 5 = gate3) (s : MachineState)
    (hp : s.pc = entry) (hbase : s.getReg .x10 = 0x1000#64)
    (w : Word) (hw : s.getMem 0x1198#64 = w) :
    ∃ t, Steps image s 6 6 t ∧ GateState s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if w.toNat < BGS_LIM3 then 1#64 else 0#64) := by
  have hc' : CodeAt image entry gate3 := by
    simpa only [List.drop_zero, htake, Nat.mul_zero,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using CodeAt.sub hc 0 5 hlen
  obtain ⟨u, hsteps, hstate, hpc, ha⟩ := third hc' s hp hbase w hw
  have hret := Steps.of_ret hc 5 hr u hpc
  refine ⟨_, hsteps.trans hret, hstate, ?_, ha⟩
  change u.getReg .x1 &&& ~~~1#64 = s.getReg .x1 &&& ~~~1#64
  rw [hstate.1 _ (by decide)]

private theorem run {image : Image} {entry : Word} {finalBlock rejectBlock : List (BitVec 32)}
    (c0 : CodeAt image entry gate0)
    (c3 : CodeAt image (entry + 40#64) finalBlock)
    (cF : CodeAt image (entry + 64#64) rejectBlock)
    (h3 : finalBlock.take 5 = gate3) (h31 : 5 ≤ finalBlock.length)
    (h32 : finalBlock[5]? = some 0x00008067#32)
    (hF : rejectBlock.take 1 = failure) (hF1 : 1 ≤ rejectBlock.length)
    (hF2 : rejectBlock[1]? = some 0x00008067#32)
    (s : MachineState) (a : BitVec 256) (hp : s.pc = entry)
    (second : ∀ u : MachineState, GateState s u → u.pc = entry + 24#64 →
      u.getReg .x10 = 0x1000#64 → ∀ w : Word, u.getMem 0x1190#64 = w →
      ∃ t, Steps image u 4 4 t ∧ GateState u t ∧ t.getReg .x10 = 0x1000#64 ∧
        t.pc = if w.toNat < BGS_LIM2 then entry + 40#64 else entry + 64#64)
    (ha0 : s.getMem 0x1180#64 = a.extractLsb' 0 64)
    (ha2 : s.getMem 0x1190#64 = a.extractLsb' 128 64)
    (ha3 : s.getMem 0x1198#64 = a.extractLsb' 192 64) :
    ∃ k t, k ≤ 16 ∧ Steps image s k k t ∧ GateState s t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = (if hmsgValid a then 1#64 else 0#64) := by
  obtain ⟨u, hsu, hsuState, huBase, huPc⟩ := first c0 s hp _ ha0
  by_cases g0 : (a.extractLsb' 0 64).toNat / 2 ^ 37 < BGS_GATE_LIM * BGS_T_MSG
  · rw [if_pos g0] at huPc
    obtain ⟨v, huv, huvState, hvBase, hvPc⟩ := second u hsuState huPc huBase _ ((hsuState.2 _).trans ha2)
    have hsvState := hsuState.trans huvState
    by_cases g2 : (a.extractLsb' 128 64).toNat < BGS_LIM2
    · rw [if_pos g2] at hvPc
      obtain ⟨t, hvt, hvtState, htPc, htA⟩ :=
        finish c3 h32 h31 h3 v hvPc hvBase _ ((hsvState.2 _).trans ha3)
      refine ⟨16, t, le_rfl, (hsu.trans huv).trans hvt, hsvState.trans hvtState, ?_, ?_⟩
      · rw [htPc, hsvState.1 _ (by decide)]
      · simpa only [hmsgValid, hmsgValidWords, decide_eq_true g0, decide_eq_true g2, Bool.true_and,
          decide_eq_true_eq] using htA
    · rw [if_neg g2] at hvPc
      obtain ⟨t, hvt, hvtState, htPc, htA⟩ := reject cF hF hF2 hF1 v hvPc
      refine ⟨12, t, by decide, (hsu.trans huv).trans hvt, hsvState.trans hvtState, ?_, ?_⟩
      · rw [htPc, hsvState.1 _ (by decide)]
      · simpa only [hmsgValid, hmsgValidWords, decide_eq_false g2, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, if_false] using htA
  · rw [if_neg g0] at huPc
    obtain ⟨t, hut, hutState, htPc, htA⟩ := reject cF hF hF2 hF1 u huPc
    refine ⟨8, t, by decide, hsu.trans hut, hsuState.trans hutState, ?_, ?_⟩
    · rw [htPc, hsuState.1 _ (by decide)]
    · simpa only [hmsgValid, hmsgValidWords, decide_eq_false g0, Bool.false_and,
        Bool.false_eq_true, if_false] using htA

/-- Execute the message gate against the three answer words and the image's bound table. -/
theorem verify (s : MachineState) (a : BitVec 256) (hp : s.pc = verify_pc_hmsg_valid)
    (hr : RodataAt verifyImage s)
    (ha0 : s.getMem 0x1180#64 = a.extractLsb' 0 64)
    (ha2 : s.getMem 0x1190#64 = a.extractLsb' 128 64)
    (ha3 : s.getMem 0x1198#64 = a.extractLsb' 192 64) :
    ∃ k t, k ≤ 16 ∧ Steps verifyImage s k k t ∧ GateState s t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = (if hmsgValid a then 1#64 else 0#64) :=
  run codeAt_verify_block_1ac0 codeAt_verify_block_1ae8 codeAt_verify_block_1b00
    rfl (by decide) rfl rfl (by decide) rfl s a hp
    (fun u hu hpc hb w hw => verifySecond u hpc hb w hw ((hu.2 _).trans (verifyDataWord s hr)))
    ha0 ha2 ha3

/-- Execute the message gate against the three answer words and the image's bound table. -/
theorem sign (s : MachineState) (a : BitVec 256) (hp : s.pc = sign_pc_hmsg_valid)
    (hr : RodataAt signImage s)
    (ha0 : s.getMem 0x1180#64 = a.extractLsb' 0 64)
    (ha2 : s.getMem 0x1190#64 = a.extractLsb' 128 64)
    (ha3 : s.getMem 0x1198#64 = a.extractLsb' 192 64) :
    ∃ k t, k ≤ 16 ∧ Steps signImage s k k t ∧ GateState s t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = (if hmsgValid a then 1#64 else 0#64) :=
  run codeAt_sign_block_17d0 codeAt_sign_block_17f8 codeAt_sign_block_1810
    rfl (by decide) rfl rfl (by decide) rfl s a hp
    (fun u hu hpc hb w hw => signSecond u hpc hb w hw ((hu.2 _).trans (signDataWord s hr)))
    ha0 ha2 ha3

end ShrincsGolfCandidate.F139_2846.Machine.VerifyHMsgGate
