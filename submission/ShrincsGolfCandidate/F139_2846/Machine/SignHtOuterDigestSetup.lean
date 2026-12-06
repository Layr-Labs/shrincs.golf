import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterAuth
import ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterSearch

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Requests Digits DigitsCarry Simplex Spec
open Rv Base Images AutoLayout SignGlue
open SignStart (stack)
open SignDigestLoop (LoopState)
open CommonSub

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev digestLimit (l : Fin 4) (used : Nat) := (Kq + 1 - used) * step l

private theorem signed32 (w : BitVec 32) (hw : w.toNat < 2 ^ 31) :
    (w.signExtend 64).toNat = w.toNat := by
  have hm : w.msb = false := by
    rw [BitVec.msb_eq_decide]
    exact decide_eq_false_iff_not.mpr (by omega)
  simp only [BitVec.toNat_signExtend, BitVec.toNat_setWidth, hm, Bool.false_eq_true, if_false,
    Nat.add_zero]
  have := w.isLt
  omega

theorem word_sign_extend (n : Nat) (hn : n < 2 ^ 31) :
    ((word n).truncate 32).signExtend 64 = word n := by
  have h : ((word n).truncate 32).toNat = n := by
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      bv_ofNat_toNat_of_lt (by omega : n < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [signed32 _ (by rw [h]; exact hn), h, bv_ofNat_toNat_of_lt (by omega)]

private theorem limit_mul (l : Fin 4) (used : Nat) (hu : used ≤ Kq) :
    BinOp.eval (.w .mul) (266#64 - word used) (word (step l)) = word (digestLimit l used) := by
  have hb : digestLimit l used ≤ 7_067_620 := limit_bound l used
  change used ≤ 265 at hu
  have hused : 266#64 - word used = word (266 - used) :=
    bv_ofNat_sub (by omega) (by decide)
  rw [hused]
  have hs : step l < 2 ^ 32 := by fin_cases l <;> decide
  have hm : ((word (266 - used)).truncate 32 * (word (step l)).truncate 32).toNat =
      digestLimit l used := by
    rw [BitVec.toNat_mul]
    have hL : ((word (266 - used)).truncate 32).toNat = 266 - used := by
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
        bv_ofNat_toNat_of_lt (by omega : 266 - used < 2 ^ 64)]
      exact Nat.mod_eq_of_lt (by omega)
    have hR : ((word (step l)).truncate 32).toNat = step l := by
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, bv_ofNat_toNat_of_lt (by omega : step l < 2 ^ 64)]
      exact Nat.mod_eq_of_lt hs
    rw [hL, hR]
    exact Nat.mod_eq_of_lt (by change digestLimit l used < 2 ^ 32; omega)
  apply BitVec.eq_of_toNat_eq
  change (((word (266 - used)).truncate 32 * (word (step l)).truncate 32).signExtend 64).toNat = _
  rw [signed32 _ (by rw [hm]; omega), hm, bv_ofNat_toNat_of_lt (by omega)]

private theorem limit_shift (l : Fin 4) (used : Nat) :
    (word (digestLimit l used) <<< 32) >>> 32 = word (digestLimit l used) := by
  have hb : digestLimit l used ≤ 7_067_620 := limit_bound l used
  apply BitVec.eq_of_toNat_eq
  have hNat : (word (digestLimit l used)).toNat = digestLimit l used := bv_ofNat_toNat_of_lt (by omega)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    hNat, Nat.mod_eq_of_lt (by omega : digestLimit l used * 2 ^ 32 < 2 ^ 64),
    Nat.mul_div_cancel _ (by decide)]

private theorem digest_header (l : Fin 4) (pos : Nat) :
    ((word l.val <<< 8) ||| (leafWord pos l <<< 12)) + 36#64 = w0WotsDigest l.val (htLeafIdx pos l) 0 := by
  have hl := leaf_bound pos l
  have hh := l.isLt
  have hword : word l.val <<< 8 = word (2 ^ 8 * l.val) := by fin_cases l <;> decide
  have he : (word (2 ^ 8 * l.val) ||| (word (htLeafIdx pos l) <<< 12)) =
      word (2 ^ 8 * l.val + 2 ^ 12 * htLeafIdx pos l) :=
    by simpa only [Nat.mul_comm (htLeafIdx pos l) (2 ^ 12)] using
      (bv_or_shift_eq_add (a := 2 ^ 8 * l.val) (b := htLeafIdx pos l) (k := 12)
        (by omega) (by decide) (by omega))
  rw [hword, show leafWord pos l = word (htLeafIdx pos l) from rfl, he, bv_ofNat_add]
  simp only [w0WotsDigest, Nat.mod_eq_of_lt (by omega : l.val < 16), Nat.mod_eq_of_lt hl, Nat.zero_mod,
    Nat.mul_zero, Nat.add_zero]
  congr 1
  omega

private def ptrCode := sign_block_1370.take 4
shrincs_block ptrBlock := symRun {} ptrCode 0x1370#64 5

private def setupCode := sign_block_1370.drop 4
private def setupInit (l : Fin 4) : SymState := { SymState.init with regs :=
  { RegFile.init with
    r2 := .c stack
    r9 := .c (word (8 * l.val))
    r12 := .c (quotSlot l)
    r13 := .c (word (16 * l.val))
    r23 := .c (word l.val) } }

shrincs_block setup0 := symRunAux {} setupCode 0x1380#64 25 (setupInit 0)
shrincs_block setup1 := symRunAux {} setupCode 0x1380#64 25 (setupInit 1)
shrincs_block setup2 := symRunAux {} setupCode 0x1380#64 25 (setupInit 2)
shrincs_block setup3 := symRunAux {} setupCode 0x1380#64 25 (setupInit 3)

private def setupResult (l : Fin 4) : Result := ![setup0.res, setup1.res, setup2.res, setup3.res] l

private theorem setup_cert (l : Fin 4) :
    symRunAux {} setupCode 0x1380#64 25 (setupInit l) = some (setupResult l) := by
  fin_cases l
  · exact setup0
  · exact setup1
  · exact setup2
  · exact setup3

abbrev digestSetupClobbers :=
  [Reg.x2, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x23]

structure Ready (s : MachineState) (l : Fin 4) (pos used : Nat)
    (node : NodeM) (child : BitVec 256) : Prop where
  pc : s.pc = 0x13e0#64
  loop : LoopState s l (htLeafIdx pos l) 0 (digestLimit l used)
    (treeWord pos l) child (rankAddr l) (payloadAddr l) (carryTarget l node)
  stepReg : s.getReg .x7 = word (step l)
  rankOffset : s.getReg .x13 = word (16 * l.val)
  limitReg : s.getReg .x14 = word (digestLimit l used)
  quotient : QuotAt s (quotSlot l) (carryQuot l node).val

theorem tables_outside (l : Fin 4) : SignDigestTrial.TablesOutside (rankAddr l) (payloadAddr l) := by
  intro p hp r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hr
  rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl <;> fin_cases l <;> decide

theorem setup_search (s : MachineState) (l : Fin 4) (pos used : Nat) (node : NodeM)
    (child : BitVec 256) (hu : used ≤ Kq) (hd : Divided s l node)
    (hsp : s.getReg .x2 = stack) (h8 : s.getReg .x8 = 0x1180#64)
    (h20 : s.getReg .x20 = 0x1000#64) (h23 : s.getReg .x23 = word l.val)
    (h9 : s.getReg .x9 = word (8 * l.val)) (h22 : s.getReg .x22 = leafWord pos l)
    (h19 : s.getReg .x19 = treeWord pos l) (hchild : ChildAt s child)
    (hused : s.getMem usedAddr = word used) (hquot : s.getMem 0xfff620#64 = 0x2f20#64)
    (hr : RodataAt signImage s) :
    ∃ t, Steps signImage s 28 31 t ∧ Ready t l pos used node child ∧ t.getReg .x2 = stack ∧
      t.getReg .x23 = word l.val ∧ RegsPreserved digestSetupClobbers s t ∧
      MemEqOutside [quotientRange l] s t := by
  let u := ptrBlock.res.toState s
  have hcode : CodeAt signImage 0x1370#64 ptrCode :=
    sign_codeAt_slice 220 4 (by rw [signCode_length]; decide)
  have ho : ptrBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, ptrBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
  have hs := symRun_sound ptrBlock hcode s hd.pc ho
  have hureg : RegsPreserved [.x12, .x13, .x21] s u :=
    SymState.regsPreserved (st := ptrBlock.res.st) rfl s _
  have hum : u.mem = s.mem := rfl
  have husp : u.getReg .x2 = stack := hsp
  have hlr : u.getReg .x23 = word l.val := h23
  have hptr : u.getReg .x12 = quotSlot l := by
    change (s.getReg .x23 <<< 4) + s.getMem (s.getReg .x2 + 64#64) = _
    rw [h23, hsp, show stack + 64#64 = (0xfff620#64 : Word) from rfl, hquot]
    fin_cases l <;> decide
  have hix : u.getReg .x13 = word (16 * l.val) := by
    change s.getReg .x23 <<< 4 = _
    rw [h23]
    fin_cases l <;> decide
  have he : (setupInit l).toState u 0x1380#64 = u := by
    refine MachineState.ext' ?_ rfl rfl rfl rfl rfl rfl rfl
    funext a
    cases a <;> first | rfl | exact husp.symm | exact h9.symm | exact hptr.symm | exact hix.symm | exact hlr.symm
  let r := setupResult l
  let t := r.toState u
  have hcode' : CodeAt signImage 0x1380#64 setupCode := by
    change CodeAt signImage 0x1380#64 (((signCode.drop 220).take 28).drop 4)
    exact sign_codeAt_slice 224 24 (by rw [signCode_length]; decide)
  have ht := (symRunAux_sound {} signImage u setupCode 0x1380#64 25 (setupInit l) r (setup_cert l)
    hcode' (by fin_cases l <;> simp [r, setupResult, setup0.res, setup1.res, setup2.res, setup3.res])).1
  rw [he] at ht
  have hrc : r.steps = 24 ∧ r.cycles = 27 := by fin_cases l <;> decide
  rw [hrc.1, hrc.2] at ht
  have hm : MemEqOutside [quotientRange l] s t := by
    have hf : MemEqOutside [quotientRange l] u t := by
      unfold quotientRange
      apply fixedStores (r := r)
      fin_cases l <;> decide
    intro p hp
    simpa only [MachineState.getMem, hum] using hf p hp
  have hNextReg : RegsPreserved digestSetupClobbers u t :=
    SymState.regsPreserved (st := r.st) (by fin_cases l <;> decide) u _
  have htReg := hureg.trans hNextReg (fun _ h => reg_mem_of_subset (by decide) h) (fun _ h => h)
  have htab := tables s hr l
  have hLim : t.getReg .x14 = word (digestLimit l used) := by
    have hh : t.getReg .x14 =
        BinOp.eval (.w .mul) (266#64 - s.getMem usedAddr) (s.getMem (stepAddr l)) := by
      fin_cases l <;> rfl
    rw [hh, hused, htab.stride, limit_mul l used hu]
  have hloopLim : t.getReg .x6 = word (digestLimit l used) := by
    have hh : t.getReg .x6 = (t.getReg .x14 <<< 32) >>> 32 := by fin_cases l <;> rfl
    rw [hh, hLim, limit_shift]
  have hlimNe : word (digestLimit l used) ≠ 0#64 := by
    have h : 0 < digestLimit l used := limit_pos l used hu
    have hb : digestLimit l used ≤ 7_067_620 := limit_bound l used
    intro hz
    have he := congrArg BitVec.toNat hz
    rw [bv_ofNat_toNat_of_lt (by omega)] at he
    change digestLimit l used = 0 at he
    omega
  have hPc : t.pc = 0x13e0#64 := by
    have hh : (t.getReg .x6 == 0#64) = false := by
      rw [hloopLim, beq_eq_false_iff_ne]
      exact hlimNe
    fin_cases l <;>
      change (if (t.getReg .x6 == 0#64) = true then 0x1564#64 else 0x13e0#64) = _ <;>
      simp only [hh, Bool.false_eq_true, if_false]
  have hQ : QuotAt t (quotSlot l) (carryQuot l node).val := by
    have h0 : t.getMem (quotSlot l) = s.getReg .x10 := by fin_cases l <;> rfl
    have h1 : t.getMem (quotSlot l + 8#64) = s.getReg .x11 := by fin_cases l <;> rfl
    simpa only [QuotAt, h0, h1] using hd.quotient
  have hBase : t.getReg .x16 = w0WotsDigest l.val (htLeafIdx pos l) 0 := by
    have hh : t.getReg .x16 = ((word l.val <<< 8) ||| (s.getReg .x22 <<< 12)) + 36#64 := by
      fin_cases l <;> rfl
    rw [hh, h22, digest_header]
  have htarget : t.getReg .x15 = word (carryTarget l node) := by
    have hh : t.getReg .x15 = (s.getWord32 targetSlot).zeroExtend 64 := by fin_cases l <;> rfl
    rw [hh, hd.target]
    have hb := carryTarget_lt l node
    have hT : htT l ≤ 2 ^ 32 := by fin_cases l <;> decide
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show carryTarget l node < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show carryTarget l node < 2 ^ 64 by omega)]
  have hRank0 := hm (rankAddr l) (by fin_cases l <;> decide)
  have hRank1 := hm (rankAddr l + 8#64) (by fin_cases l <;> decide)
  have hPay := hm (payloadAddr l) (by fin_cases l <;> decide)
  have hrank : SignDigestRank.RankLimit t (rankAddr l) l := by
    refine ⟨?_, by fin_cases l <;> decide, by fin_cases l <;> decide, ?_⟩
    · fin_cases l <;> rfl
    · rw [hRank0, hRank1, htab.rankLo, htab.rankHi]
      exact limbs _ (by fin_cases l <;> decide)
  have hpay : SignDigestGate.PayloadLimit t (payloadAddr l) l (carryTarget l node) :=
    ⟨by fin_cases l <;> rfl, by fin_cases l <;> decide, hPay ▸ htab.payload,
      (htReg _ (by decide)).trans hd.divisor, htarget⟩
  have hCh := hchild.of_regs htReg (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, hs.trans ht, ⟨hPc, ⟨⟨(htReg _ (by decide)).trans h20, (htReg _ (by decide)).trans h8,
    ?_, hBase, (htReg _ (by decide)).trans h19, hCh.low, hCh.second, hCh.third, hCh.high⟩,
    hrank, hpay, hloopLim⟩, ?_, ?_, hLim, hQ⟩, ?_, ?_, htReg, hm⟩
  · fin_cases l <;> rfl
  · exact (show t.getReg .x7 = s.getMem (stepAddr l) from by fin_cases l <;> rfl).trans htab.stride
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl
  · fin_cases l <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuter
