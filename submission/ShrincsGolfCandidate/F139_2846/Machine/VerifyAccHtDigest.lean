import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers
import ShrincsGolfCandidate.F139_2846.Machine.WireSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtDigest

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (bv_and_mask_toNat)
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords (lo)

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private def setupCode := (verifyCode.drop 63).take 30

private theorem setupCodeAt : CodeAt verifyImage 0x10fc#64 setupCode :=
  verify_codeAt_slice 63 30 (by rw [verifyCode_length]; decide)

shrincs_block loopHead := symRun {} verify_block_10f4 0x10f4#64 3
private def setupState (l : Fin 4) : SymState :=
  { SymState.init with regs := RegFile.init.set .x9 (.c (lo l.val)) }

shrincs_block setup0 := symRunAux {} setupCode 0x10fc#64 31 (setupState 0)
shrincs_block setup1 := symRunAux {} setupCode 0x10fc#64 31 (setupState 1)
shrincs_block setup2 := symRunAux {} setupCode 0x10fc#64 31 (setupState 2)
shrincs_block setup3 := symRunAux {} setupCode 0x10fc#64 31 (setupState 3)

private def setupResult (l : Fin 4) : Result :=
  [setup0.res, setup1.res, setup2.res, setup3.res][l.val]

private theorem setupRun (l : Fin 4) :
    symRunAux {} setupCode 0x10fc#64 31 (setupState l) = some (setupResult l) := by
  fin_cases l
  exacts [setup0, setup1, setup2, setup3]

private theorem layerHeight (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    s.getMem (lo (0xfdef98 + 8 * l.val)) = lo (htH l) := by
  rw [data_word s h _ (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem layerShift (s : MachineState) (l : Fin 4) (h : RodataAt verifyImage s) :
    s.getByte (lo (0xfdf078 + l.val)) = BitVec.ofNat 8 (htShift l) := by
  have ha : alignToDword (lo (0xfdf078 + l.val)) = 0xfdf078#64 := by fin_cases l <;> decide
  unfold MachineState.getByte
  rw [ha, data_word s h 0xfdf078 (by decide) (by decide) (by decide)]
  fin_cases l <;> decide

private theorem shift_pos (pos n : Nat) (hp : pos < BGS_POS) (hn : n < 64) :
    lo pos >>> n = lo (pos / 2 ^ n) := by
  have h64 : pos < 2 ^ 64 := hp.trans (by decide)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, lo]
  rw [bv_ofNat_toNat_of_lt h64, bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt h64)]

private theorem leaf_pos (l : Fin 4) (pos : Nat) (hp : pos < BGS_POS) :
    (lo pos >>> htShift l) &&& lo (2 ^ htH l - 1) = lo (htLeafIdx pos l) := by
  have hshift : htShift l < 64 := by fin_cases l <;> decide
  have hh : htH l < 64 := by fin_cases l <;> decide
  rw [shift_pos pos _ hp hshift]
  apply BitVec.eq_of_toNat_eq
  rw [bv_and_mask_toNat _ _ hh, bv_ofNat_toNat_of_lt ((Nat.div_le_self ..).trans_lt (hp.trans (by decide)))]
  unfold htLeafIdx
  rw [bv_ofNat_toNat_of_lt ((Nat.mod_lt _ (by positivity)).trans
    (Nat.pow_lt_pow_right (by decide) hh))]

private theorem header (l : Fin 4) (lf ctr : Nat) (hlf : lf < 4096) (hctr : ctr < 2 ^ 24) :
    ((lo l.val <<< 8) ||| (lo (ctr % 2 ^ 32) <<< 24) ||| (lo lf <<< 12)) + 36#64 =
      w0WotsDigest l.val lf ctr := by
  have hl := l.isLt
  have hlword : lo l.val <<< 8 = lo (l.val * 2 ^ 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [hlword, Nat.mod_eq_of_lt (by omega : ctr < 2 ^ 32), BitVec.or_assoc,
    BitVec.or_comm (lo ctr <<< 24),
    ← BitVec.or_assoc,
    bv_or_shift_eq_add (by omega : l.val * 2 ^ 8 < 2 ^ 12) (by decide) (by omega),
    bv_or_shift_eq_add (by omega : l.val * 2 ^ 8 + lf * 2 ^ 12 < 2 ^ 24) (by decide) (by omega),
    ← show lo 36 = 36#64 from rfl, bv_ofNat_add]
  unfold w0WotsDigest
  rw [Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hctr]
  congr 1
  omega

abbrev prepClobbers : List Reg := [.x5, .x6, .x7, .x12, .x14, .x16, .x17, .x20, .x21, .x28, .x29]

/-- Load the layer parameters and signature counter, and derive the leaf
    index and tree address from the decoded position. -/
theorem prepare (s : MachineState) (l : Fin 4) (pos ctr : Nat)
    (hpc : s.pc = 0x10f4#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h9 : s.getReg .x9 = lo l.val) (h18 : s.getReg .x18 = 0x1180#64)
    (h27 : s.getReg .x27 = 0xffffffff#64) (hp : pos < BGS_POS)
    (hpos : s.getMem (VerifyStart.stack + 16#64) = lo pos)
    (hctr : s.getWord32 (WireSlots.counterAddr l) = BitVec.ofNat 32 ctr) (hctrLt : ctr < 2 ^ 24)
    (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 32 32 t ∧ t.pc = 0x1174#64 ∧ t.getReg .x5 = 0#64 ∧
      t.getReg .x6 = w0WotsDigest l.val (htLeafIdx pos l) ctr ∧
      t.getReg .x12 = 0x1180#64 ∧ t.getReg .x14 = lo (htH l) ∧
      t.getReg .x16 = lo (8 * l.val) ∧ t.getReg .x20 = lo (htLeafIdx pos l) ∧
      t.getReg .x21 = htTreeAddr pos l ∧ t.mem = s.mem ∧ RegsPreserved prepClobbers s t := by
  let u := loopHead.res.toState s
  have hsu := symRun_sound loopHead codeAt_verify_block_10f4 s hpc (by
    simp [loopHead.res, Result.obligs, Oblig.all])
  have huPc : u.pc = 0x10fc#64 := by
    change (if s.getReg .x9 == 4#64 then 0x13f0#64 else 0x10fc#64) = _
    rw [h9]
    fin_cases l <;> decide
  have hu9 : u.getReg .x9 = lo l.val := h9
  have huSp : u.getReg .x2 = VerifyStart.stack := hsp
  have hu18 : u.getReg .x18 = 0x1180#64 := h18
  have hm : u.mem = s.mem := rfl
  have huEq : (setupState l).toState u 0x10fc#64 = u := by
    refine MachineState.ext' ?_ rfl rfl huPc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hu9.symm
  let t := (setupResult l).toState u
  have hv : ∀ o ∈ (setupResult l).st.obl, o.holds u := by
    fin_cases l <;> simp [setupResult, setup0.res, setup1.res, setup2.res, setup3.res,
      Oblig.holds, Addr.eval, E.eval, huSp] <;> decide
  have hut := (symRunAux_sound {} verifyImage u setupCode 0x10fc#64 31 (setupState l)
    (setupResult l) (setupRun l) setupCodeAt hv).1
  rw [huEq] at hut
  have ht16 : t.getReg .x16 = lo (8 * l.val) := by fin_cases l <;> rfl
  have htHeight : t.getReg .x14 = lo (htH l) := by
    rw [show t.getReg .x14 = s.getMem (lo (0xfdef98 + 8 * l.val)) by fin_cases l <;> rfl]
    exact layerHeight s l hro
  have hShift : (u.getByte (lo (0xfdf078 + l.val))).zeroExtend 64 = lo (htShift l) := by
    change (s.getByte (lo (0xfdf078 + l.val))).zeroExtend 64 = _
    rw [layerShift s l hro]
    fin_cases l <;> rfl
  have hCtr : (u.getWord32 (WireSlots.counterAddr l)).zeroExtend 64 = lo (ctr % 2 ^ 32) := by
    change (s.getWord32 (WireSlots.counterAddr l)).zeroExtend 64 = _
    rw [hctr]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, lo]
  have huPos : u.getMem (u.getReg .x2 + 16#64) = lo pos := by
    rw [huSp]
    exact hpos
  have ht20 : t.getReg .x20 = lo (htLeafIdx pos l) := by
    rw [show t.getReg .x20 =
      BinOp.eval .srl (u.getMem (u.getReg .x2 + 16#64))
        ((u.getByte (lo (0xfdf078 + l.val))).zeroExtend 64) &&&
          ((BinOp.eval (.w .sll) 0xffffffffffffffff#64 (t.getReg .x14)) ^^^ 0xffffffffffffffff#64) by
      fin_cases l <;> rfl]
    rw [huPos, hShift, htHeight]
    have he : BinOp.eval .srl (lo pos) (lo (htShift l)) = lo pos >>> htShift l := by
      fin_cases l <;> rfl
    rw [he, show (BinOp.eval (.w .sll) 0xffffffffffffffff#64 (lo (htH l))) ^^^ 0xffffffffffffffff#64 =
      lo (2 ^ htH l - 1) by fin_cases l <;> decide]
    exact leaf_pos l pos hp
  have ht21 : t.getReg .x21 = htTreeAddr pos l := by
    rw [show t.getReg .x21 = BinOp.eval .srl (u.getMem (u.getReg .x2 + 16#64))
      ((t.getReg .x14 + (u.getByte (lo (0xfdf078 + l.val))).zeroExtend 64) &&&
        u.getReg .x27) by fin_cases l <;> rfl]
    rw [huPos, hShift, htHeight, show u.getReg .x27 = _ from h27]
    have he : BinOp.eval .srl (lo pos)
        ((lo (htH l) + lo (htShift l)) &&& 0xffffffff#64) =
          lo pos >>> (htShift l + htH l) := by fin_cases l <;> rfl
    rw [he, shift_pos pos _ hp (by fin_cases l <;> decide)]
    rfl
  have ht6 : t.getReg .x6 = w0WotsDigest l.val (htLeafIdx pos l) ctr := by
    rw [show t.getReg .x6 = ((lo l.val <<< 8) |||
      ((u.getWord32 (WireSlots.counterAddr l)).zeroExtend 64 <<< 24) |||
      (t.getReg .x20 <<< 12)) + 36#64 by fin_cases l <;> rfl]
    rw [hCtr, ht20]
    exact header l _ _ ((Nat.mod_lt _ (by positivity : 0 < 2 ^ htH l)).trans_le (by fin_cases l <;> decide)) hctrLt
  have hsteps : Steps verifyImage u 30 30 t :=
    hut.of_eq (by fin_cases l <;> rfl) (by fin_cases l <;> rfl)
  have hregs (r : Reg) (hr : r ∉ prepClobbers) : t.getReg r = u.getReg r := by
    have hc : RegsPreserved (.x9 :: prepClobbers) u t := by
      apply SymState.regsPreserved (st := (setupResult l).st)
      fin_cases l <;> rfl
    by_cases he : r = .x9
    · subst r
      rw [hu9]
      fin_cases l <;> rfl
    · exact hc r (by simp [he, hr])
  exact ⟨t, hsu.trans hsteps, by fin_cases l <;> rfl, by fin_cases l <;> rfl, ht6,
    by rw [show t.getReg .x12 = u.getReg .x18 by fin_cases l <;> rfl, hu18],
    htHeight, ht16, ht20, ht21, by fin_cases l <;> rfl,
    (SymState.regsPreserved (st := loopHead.res.st) (clob := prepClobbers) rfl s _).trans
      hregs (fun _ x => x) (fun _ x => x)⟩

private def code := (verifyCode.drop 93).take 13
private theorem codeAt : CodeAt verifyImage 0x1174#64 code :=
  verify_codeAt_slice 93 13 (by rw [verifyCode_length]; decide)

private def seed : SymState := { SymState.init with regs := RegFile.init.set .x18 (.c 0x1180#64) }

shrincs_block hash := symRunAux {} code 0x1174#64 14 seed

private theorem seed_eq (s : MachineState) (hpc : s.pc = 0x1174#64) (h18 : s.getReg .x18 = 0x1180#64) :
    seed.toState s 0x1174#64 = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact h18.symm

abbrev ranges : List (Nat × Nat) := [(0x1000, 0x1040), (0x1180, 0x11a0)]
abbrev clobbers : List Reg := [.x10, .x11, .x13, .x17, .x18]

/-- Issue the WOTS digest query with the four raw limbs from the preceding
    layer or the BGS return. -/
theorem query (s : MachineState) (l : Fin 4) (lf ctr : Nat) (tree : Word) (child : BitVec 256)
    (hpc : s.pc = 0x1174#64) (h5 : s.getReg .x5 = 0#64)
    (h9 : s.getReg .x9 = lo l.val) (h12 : s.getReg .x12 = 0x1180#64)
    (h18 : s.getReg .x18 = 0x1180#64)
    (h6 : s.getReg .x6 = w0WotsDigest l.val lf ctr) (h21 : s.getReg .x21 = tree)
    (h10 : s.getReg .x10 = child.extractLsb' 0 64) (h11 : s.getReg .x11 = child.extractLsb' 64 64)
    (h13 : s.getReg .x13 = child.extractLsb' 128 64) (h15 : s.getReg .x15 = child.extractLsb' 192 64) :
    SimRun verifyImage s (qQuery (reqWotsDigest l.val lf ctr tree child)) 13
      (fun t ans c => t.pc = 0x11a8#64 ∧ AnswerAt t ans ∧
        t.getReg .x13 = lo (16 * l.val) ∧ t.getReg .x18 = 0x1180#64 ∧
        RegsPreserved clobbers s t ∧ MemEqOutside ranges s t ∧ c = ⟨13, 142, 1, 1⟩) := by
  let u := hash.res.toState s
  have ho : ∀ o ∈ hash.res.st.obl, o.holds s := by simp [hash.res]
  obtain ⟨hsu, _, he⟩ := symRunAux_sound {} verifyImage s code 0x1174#64 14 seed hash.res hash codeAt ho
  rw [seed_eq s hpc h18] at hsu
  have hf := he rfl
  have hu0 : u.getReg .x10 = 0x1000#64 := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = 0x1180#64 := h12
  have hv := hashArgumentsValid_of u 0x1000#64 0x1180#64 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqWotsDigest l.val lf ctr tree child := by
    unfold reqWotsDigest
    apply hashInput_eq_qBlock1 u 0x1000#64 hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, hash.res, memEval, Addr.eval, E.eval, h6, h21, h10, h11, h13, h15]
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside s
    intro kv hk w hw
    have hr := hw (0x1000, 0x1040) (by simp)
    simp only [hash.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro he' <;>
      rw [he'] at hr <;> simp only [Addr.eval] at hr <;> exact (by decide : ¬ _) hr
  refine (SimRun.steps_then hsu (SimRun.of_hash hf h5 hv hq)).conseq le_rfl ?_
  rintro t a c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  change (writeHash u a).pc = _ ∧ _
  have hp : (writeHash u a).pc = 0x11a8#64 := rfl
  refine ⟨hp, ?_, ?_, rfl, ?_, hFrame.append (writeHash_memEqOutside u a _ hu2 (by decide)), rfl⟩
  · have hw := writeHash_getMem_words u a
    rw [hu2, show 0x1180#64 + 8#64 = 0x1188#64 by rfl, show 0x1180#64 + 16#64 = 0x1190#64 by rfl,
      show 0x1180#64 + 24#64 = 0x1198#64 by rfl] at hw
    exact hw
  · rw [writeHash_getReg]
    change s.getReg .x9 <<< 4 = _
    rw [h9]
    fin_cases l <;> rfl
  · intro j hj
    rw [writeHash_getReg]
    exact SymState.regsPreserved (st := hash.res.st) rfl s _ j hj

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtDigest
