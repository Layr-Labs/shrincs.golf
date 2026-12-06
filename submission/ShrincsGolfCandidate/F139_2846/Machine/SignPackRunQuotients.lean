import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFields
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush
import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCopy

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunQuotients

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Wire (Parts)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame (limbRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFields
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunPush (AccAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (base)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

def outBase (i : Fin 5) : Nat := 2692 + 12 * i.val
def lowByte (p : Parts) (i : Fin 5) (j : Nat) : Byte :=
  (WireSlots.quotient p i).extractLsb' (8 * j) 8

abbrev frame : List (Nat × Nat) := [(0xfff4d0, 0xfff580), (2688, 2752)]
abbrev byteFrame : List (Nat × Nat) := [(0xfff4d0, 0xfff580), (2692, 2752)]

private def capAddr (i : Fin 5) : Word := word (0xffffd0 + 8 * i.val)

private theorem data_cap (s : MachineState) (hr : RodataAt signImage s) (i : Fin 5) :
    s.getMem (capAddr i) = word (cap i) := by
  let address := capAddr i
  let w := word (cap i)
  have haa : address.toNat = 0xffffd0 + 8 * i.val := by fin_cases i <;> rfl
  have hbyte : ∀ j : Fin 8,
      signImage.data.getD (0x8b0 + 8 * i.val + j.val) 0#8 = w.extractLsb' (8 * j.val) 8 := by
    fin_cases i <;> decide +kernel
  have he (j : Nat) (hj : j < 8) :
      s.getByte (address + word j) = w.extractLsb' (8 * j) 8 := by
    have hi := i.isLt
    have hc := hr (0x8b0 + 8 * i.val + j) (by change 0x8b0 + 8 * i.val + j < 2264; omega)
    rw [dataBase_sign] at hc
    have hb : address + word j = word (0xfff720 + (0x8b0 + 8 * i.val + j)) := by
      unfold address capAddr
      rw [bv_ofNat_add]
      congr 1
      omega
    rw [hb]
    exact hc.trans (hbyte ⟨j, hj⟩)
  have hm := getMem_of_getByte (n := 8) s address w (by rw [haa]; omega)
    (by rw [haa]; have := i.isLt; omega) he 0 (by decide)
  simpa only [Nat.mul_zero, show word 0 = 0#64 from rfl, BitVec.add_zero,
    show ∀ v : Word, v.extractLsb' 0 64 = v by intro v; apply BitVec.eq_of_toNat_eq; simp] using hm

open private sext32 from ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder in
private theorem high_word (p : Parts) (i : Fin 5) :
    LoadKind.fromWord .w ((WireSlots.quotient p i).extractLsb' 64 64) 4 = word (high p i) := by
  have h := high_bound p i
  have hc : cap i < 2 ^ 31 := by fin_cases i <;> decide
  have hq : quotientNat p i < 2 ^ 128 := by
    unfold high at h
    omega
  have he : WireSlots.quotient p i = BitVec.ofNat 128 (quotientNat p i) := rfl
  rw [he]
  have hw : extractWord32 ((BitVec.ofNat 128 (quotientNat p i)).extractLsb' 64 64) 1 =
      BitVec.ofNat 32 (high p i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, high, Nat.mod_eq_of_lt hq]
    omega
  change (extractWord32 ((BitVec.ofNat 128 (quotientNat p i)).extractLsb' 64 64) 1).signExtend 64 = _
  rw [hw]
  have hh := sext32 (high p i) (h.trans hc)
  have hw' : (word (high p i)).truncate 32 = BitVec.ofNat 32 (high p i) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate_eq_setWidth, Nat.mod_mod_of_dvd, show 2 ^ 32 ∣ 2 ^ 64 by decide]
  rwa [hw'] at hh

private def init (i : Fin 5) : SymState := { SymState.init with regs := { RegFile.init with
    r2 := .c limbsBase, r8 := .c 0xffffffff#64, r9 := .c (word (i.val + 1)),
    r18 := .c (word (12 * i.val)), r19 := .c 0xffffd0#64, r20 := .c 0x2f20#64 } }

private def highInit (i : Fin 5) : SymState := { SymState.init with regs := { RegFile.init with
    r22 := .c (WireSlots.quotientAddr i) } }

private def nextInit (i : Fin 5) : SymState := { SymState.init with regs := { RegFile.init with
    r9 := .c (word i.val), r18 := .c (word (12 * i.val)) } }

private def nextPC (i : Fin 5) : Word := if i.val = 0 then 0x27a4#64 else 0x271c#64

shrincs_block pre0 := pathRun {} signImage sign_pc_tail_push 18 0x271c#64 (init 0)
shrincs_block pre1 := pathRun {} signImage sign_pc_tail_push 18 0x271c#64 (init 1)
shrincs_block pre2 := pathRun {} signImage sign_pc_tail_push 18 0x271c#64 (init 2)
shrincs_block pre3 := pathRun {} signImage sign_pc_tail_push 18 0x271c#64 (init 3)
shrincs_block pre4 := pathRun {} signImage sign_pc_tail_push 18 0x271c#64 (init 4)

private def pre (i : Fin 5) : Result := ![pre0.res, pre1.res, pre2.res, pre3.res, pre4.res] i
private theorem pre_cert (i : Fin 5) :
    pathRun {} signImage sign_pc_tail_push 18 0x271c#64 (init i) = some (pre i) := by
  fin_cases i
  · exact pre0
  · exact pre1
  · exact pre2
  · exact pre3
  · exact pre4

shrincs_block highCopy0 := pathRun {} signImage 0x2788#64 5 0x277c#64 (highInit 0)
shrincs_block highCopy1 := pathRun {} signImage 0x2788#64 5 0x277c#64 (highInit 1)
shrincs_block highCopy2 := pathRun {} signImage 0x2788#64 5 0x277c#64 (highInit 2)
shrincs_block highCopy3 := pathRun {} signImage 0x2788#64 5 0x277c#64 (highInit 3)
shrincs_block highCopy4 := pathRun {} signImage 0x2788#64 5 0x277c#64 (highInit 4)

private def highCopy (i : Fin 5) : Result := ![highCopy0.res, highCopy1.res, highCopy2.res, highCopy3.res, highCopy4.res] i
private theorem highCopy_cert (i : Fin 5) :
    pathRun {} signImage 0x2788#64 5 0x277c#64 (highInit i) = some (highCopy i) := by
  fin_cases i
  · exact highCopy0
  · exact highCopy1
  · exact highCopy2
  · exact highCopy3
  · exact highCopy4

shrincs_block next0 := pathRun {} signImage (nextPC 0) 3 0x279c#64 (nextInit 0)
shrincs_block next1 := pathRun {} signImage (nextPC 1) 3 0x279c#64 (nextInit 1)
shrincs_block next2 := pathRun {} signImage (nextPC 2) 3 0x279c#64 (nextInit 2)
shrincs_block next3 := pathRun {} signImage (nextPC 3) 3 0x279c#64 (nextInit 3)
shrincs_block next4 := pathRun {} signImage (nextPC 4) 3 0x279c#64 (nextInit 4)

private def next (i : Fin 5) : Result := ![next0.res, next1.res, next2.res, next3.res, next4.res] i
private theorem next_cert (i : Fin 5) :
    pathRun {} signImage (nextPC i) 3 0x279c#64 (nextInit i) = some (next i) := by
  fin_cases i
  · exact next0
  · exact next1
  · exact next2
  · exact next3
  · exact next4

shrincs_block enter := pathRun {} signImage 0x271c#64 8 0x2700#64 SymState.init
shrincs_block lowCopy := pathRun {} signImage 0x2768#64 3 0x2760#64 SymState.init

structure Cursor (s : MachineState) (i : Fin 5) : Prop where
  pc : s.pc = 0x271c#64
  sp : s.getReg .x2 = limbsBase
  mask : s.getReg .x8 = 0xffffffff#64
  countdown : s.getReg .x9 = word (i.val + 1)
  offset : s.getReg .x18 = word (12 * i.val)
  table : s.getReg .x19 = 0xffffd0#64
  source : s.getReg .x20 = 0x2f20#64

private theorem keep_slots {s t : MachineState} {p : Parts} (hw : WireSlots.At s p)
    (hf : MemEqOutside frame s t) : WireSlots.At t p :=
  hw.of_frame hf (by simp [frame])

private theorem keep_data {s t : MachineState} (hr : RodataAt signImage s)
    (hf : MemEqOutside frame s t) : RodataAt signImage t := by
  intro i hi
  rw [← hr i hi, dataBase_sign]
  apply hf.getByte (by simp [frame])
  intro r hrr
  have h : i < 2264 := hi
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [frame, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hrr
  rcases hrr with rfl | rfl <;> right <;> omega

private theorem splitByte (v : BitVec 128) (j : Nat) (hj : j < 12) :
    (if j < 8 then extractByte (v.extractLsb' 0 64) j
      else extractByte (v.extractLsb' 64 64) (j - 8)) = v.extractLsb' (8 * j) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h : j < 8
  · rw [if_pos h, extractByte_getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hk, show 8 * j + k < 64 by omega, decide_true, Bool.true_and, Nat.zero_add, Nat.mul_comm j 8]
  · rw [if_neg h, extractByte_getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [hk, show (j - 8) * 8 + k < 64 by omega, decide_true, Bool.true_and,
      show 64 + ((j - 8) * 8 + k) = 8 * j + k by omega]

/-- Insert one high quotient and write its twelve payload bytes. -/
private theorem round (s : MachineState) (p : Parts) (i : Fin 5) (acc : Nat)
    (hc : Cursor s i) (ha : AccAt s acc) (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hfit : insertHigh p i acc < base ^ 44) :
    ∃ t, Steps signImage s 443 575 t ∧ t.pc = nextPC i ∧
      (∀ h : 0 < i.val, Cursor t ⟨i.val - 1, by have := i.isLt; omega⟩) ∧
      AccAt t (insertHigh p i acc) ∧ t.getReg .x2 = limbsBase ∧
      (∀ j < 12, t.getByte (word (outBase i + j)) = lowByte p i j) ∧
      ByteFrame (limbRange ++ [(outBase i, outBase i + 12)]) s t := by
  let u := (pre i).toState s
  have hin : (init i).toState s 0x271c#64 = s := by
    refine MachineState.ext' ?_ rfl rfl hc.pc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first
      | rfl
      | exact hc.sp.symm
      | exact hc.mask.symm
      | exact hc.countdown.symm
      | exact hc.offset.symm
      | exact hc.table.symm
      | exact hc.source.symm
  have hs := (pathRun_sound {} signImage sign_pc_tail_push s 18 0x271c#64 _ _
    (pre_cert i) (by fin_cases i <;> simp [pre, pre0.res, pre1.res, pre2.res, pre3.res, pre4.res])).1
  rw [hin] at hs
  have hs' : Steps signImage s 17 17 u := by fin_cases i <;> exact hs
  have huMem : u.mem = s.mem := by fin_cases i <;> rfl
  have huAcc : AccAt u acc := by
    obtain ⟨xs, hl, hh, hv⟩ := ha.exists_limbs
    exact ⟨xs, hl, fun a => by simpa only [MachineState.getWord32, MachineState.getMem, huMem] using hh a, hv⟩
  have huRadix : u.getReg .x11 = word (cap i) := by
    have hh : u.getReg .x11 = LoadKind.fromWord .w (s.getMem (capAddr i)) 0 := by fin_cases i <;> rfl
    rw [hh, data_cap s hr i]
    fin_cases i <;> rfl
  have huDigit : u.getReg .x12 = word (high p i) := by
    have hh : u.getReg .x12 = LoadKind.fromWord .w (s.getMem (WireSlots.quotientAddr i + 8#64)) 4 :=
      by fin_cases i <;> rfl
    rw [hh, (hw.quotients i).2, high_word]
  have hp' : u.pc = sign_pc_tail_push := by fin_cases i <;> rfl
  have hptr : u.getReg .x10 = limbsBase := by fin_cases i <;> rfl
  have hra : u.getReg .x1 = 0x2760#64 := by fin_cases i <;> rfl
  obtain ⟨v, hpush, hvpc, hvAcc, hvRegs, hvMem⟩ :=
    SignPackRunPush.run u acc (cap i) (high p i) 0x2760#64 hp' huAcc hptr huRadix huDigit hra
      (by decide) (by fin_cases i <;> decide) (high_bound p i) hfit
  have hv (r : Reg) (h : r ∉ SignPackRunPush.clobbers) : v.getReg r = u.getReg r := hvRegs r h
  have reg22 : v.getReg .x22 = WireSlots.quotientAddr i :=
    (hv .x22 (by decide)).trans (by fin_cases i <;> rfl)
  let a := lowCopy.res.toState v
  have hLow := (pathRun_sound {} signImage 0x2768#64 v 3 0x2760#64 _ _
    lowCopy (by simp [lowCopy.res])).1
  rw [← hvpc, SymState.init_toState] at hLow
  have adr24 : a.getReg .x24 = word (outBase i) :=
    (hv .x24 (by decide)).trans (by fin_cases i <;> rfl)
  have val23 : a.getReg .x23 = (WireSlots.quotient p i).extractLsb' 0 64 := by
    change v.getReg .x23 = _
    rw [hv .x23 (by decide)]
    exact (show u.getReg .x23 = s.getMem (WireSlots.quotientAddr i) by fin_cases i <;> rfl).trans
      (hw.quotients i).1
  obtain ⟨b, hb, hbpc, hbOut, hbMem, hbRegs⟩ :=
    SignPackRunCopy.run .quotientLo 8 (outBase i) a _ rfl adr24 val23 rfl (by fin_cases i <;> decide)
  have hReg22 : b.getReg .x22 = WireSlots.quotientAddr i := (hbRegs _ (by decide)).trans reg22
  have hHiInit : (highInit i).toState b 0x277c#64 = b := by
    refine MachineState.ext' ?_ rfl rfl hbpc.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact hReg22.symm
  let d := (highCopy i).toState b
  have hd := (pathRun_sound {} signImage 0x2788#64 b 5 0x277c#64 _ _
    (highCopy_cert i) (by fin_cases i <;> simp [highCopy, highCopy0.res, highCopy1.res,
      highCopy2.res, highCopy3.res, highCopy4.res])).1
  rw [hHiInit] at hd
  have hd' : Steps signImage b 3 3 d := by fin_cases i <;> exact hd
  have hdStore : d.mem = b.mem := by fin_cases i <;> rfl
  have hbFrame : MemEqOutside frame a b := by
    apply (hbMem.mono (r₂ := frame) ?_).to_frame hb (by simp [frame])
    intro x h r hr'
    simp only [List.mem_singleton] at hr'
    subst r
    have hh := h (2688, 2752) (by simp [frame])
    have hi := i.isLt
    unfold outBase
    omega
  have hqmem : b.getMem (WireSlots.quotientAddr i + 8#64) =
      s.getMem (WireSlots.quotientAddr i + 8#64) := by
    rw [hbFrame _ (by fin_cases i <;> decide)]
    change v.getMem _ = s.getMem _
    rw [hvMem _ (by fin_cases i <;> decide)]
    change u.mem _ = s.mem _
    rw [huMem]
  have hval : d.getReg .x10 = (WireSlots.quotient p i).extractLsb' 64 64 :=
    (show d.getReg .x10 = b.getMem (WireSlots.quotientAddr i + 8#64) by fin_cases i <;> rfl).trans
      (hqmem.trans (hw.quotients i).2)
  have hdPC : d.pc = 0x2788#64 := by fin_cases i <;> rfl
  have hdA : d.getReg .x21 = word (outBase i + 8) := by
    have hh : d.getReg .x21 = b.getReg .x21 := by fin_cases i <;> rfl
    rw [hh, hbRegs _ (by decide)]
    change v.getReg .x21 = _
    rw [hv .x21 (by decide)]
    fin_cases i <;> rfl
  have hdN : d.getReg .x11 = 4#64 := by fin_cases i <;> rfl
  obtain ⟨e, he, hePC, heOut, heMem, heRegs⟩ :=
    SignPackRunCopy.run .quotientHi 4 (outBase i + 8) d _ hdPC hdA hval hdN (by fin_cases i <;> decide)
  have keep (r : Reg)
      (hcopy₀ : r ∉ [Reg.x24, Reg.x23, Reg.x10]) (hcopy₁ : r ∉ [Reg.x21, Reg.x10, Reg.x11])
      (hcall : r ∉ SignPackRunPush.clobbers)
      (hd' : d.getReg r = b.getReg r) (ha' : a.getReg r = v.getReg r) :
      e.getReg r = u.getReg r :=
    (heRegs _ hcopy₁).trans (hd'.trans ((hbRegs _ hcopy₀).trans (ha'.trans (hv _ hcall))))
  have h9 : e.getReg .x9 = word i.val :=
    (keep _ (by decide) (by decide) (by decide) (by fin_cases i <;> rfl) rfl).trans
      (by fin_cases i <;> rfl)
  have h18 : e.getReg .x18 = word (12 * i.val) :=
    (keep _ (by decide) (by decide) (by decide) (by fin_cases i <;> rfl) rfl).trans
      (by fin_cases i <;> rfl)
  have hnIn : (nextInit i).toState e 0x279c#64 = e := by
    refine MachineState.ext' ?_ rfl rfl hePC.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h9.symm | exact h18.symm
  let t := (next i).toState e
  have hn := (pathRun_sound {} signImage (nextPC i) e 3 0x279c#64 _ _
    (next_cert i) (by fin_cases i <;> simp [next, next0.res, next1.res, next2.res, next3.res, next4.res])).1
  rw [hnIn] at hn
  have hn' : Steps signImage e 2 2 t := by fin_cases i <;> exact hn
  have htm : t.mem = e.mem := by fin_cases i <;> rfl
  have htsp : t.getReg .x2 = limbsBase :=
    (show t.getReg .x2 = e.getReg .x2 by fin_cases i <;> rfl).trans
      ((keep _ (by decide) (by decide) (by decide) (by fin_cases i <;> rfl) rfl).trans
        (by fin_cases i <;> rfl))
  have hi := i.isLt
  have merged : ByteFrame [(outBase i, outBase i + 12)] v t := by
    intro x hx
    have hh := hx (outBase i, outBase i + 12) (by simp)
    have h₀ : Outside [(outBase i, outBase i + 8)] x := by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      omega
    have h₁ : Outside [(outBase i + 8, outBase i + 8 + 4)] x := by
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      omega
    have hdEq : d.getByte x = b.getByte x := by simp only [MachineState.getByte, MachineState.getMem, hdStore]
    have htEq : t.getByte x = e.getByte x := by simp only [MachineState.getByte, MachineState.getMem, htm]
    exact htEq.trans ((heMem _ h₁).trans (hdEq.trans (hbMem _ h₀)))
  have htAcc : AccAt t (insertHigh p i acc) := by
    obtain ⟨xs, hx, hxs, hval⟩ := hvAcc.exists_limbs
    refine ⟨xs, hx, ?_, hval⟩
    intro j
    rw [MachineState.getWord32, merged.getMem _ (by rw [alignToDword_toNat]; omega) ?_]
    · exact hxs j
    · intro k hk r hr
      simp only [List.mem_singleton] at hr
      subst r
      right
      have hJ : j.val < 44 := Nat.lt_of_lt_of_eq j.isLt hx
      change outBase i + 12 ≤ (alignToDword (word (0xfff4d0 + 4 * j.val)) + word k).toNat
      unfold outBase
      rw [BitVec.toNat_add, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨t, ?_, by fin_cases i <;> rfl, ?_, htAcc, htsp, ?_, ?_⟩
  · exact ((((((hs'.trans hpush).trans hLow).trans hb).trans hd').trans he).trans hn').of_eq (by decide) (by decide)
  · intro hn
    refine ⟨?_, htsp, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> first | rfl | (change 0 < 0 at hn; omega)
    · exact (show t.getReg .x8 = e.getReg .x8 by fin_cases i <;> rfl).trans
        ((keep _ (by decide) (by decide) (by decide) (by fin_cases i <;> rfl) rfl).trans
          (by fin_cases i <;> rfl))
    · fin_cases i <;> first | rfl | (change 0 < 0 at hn; omega)
    · fin_cases i <;> first | rfl | (change 0 < 0 at hn; omega)
    · exact (show t.getReg .x19 = e.getReg .x19 by fin_cases i <;> rfl).trans
        ((keep _ (by decide) (by decide) (by decide) (by fin_cases i <;> rfl) rfl).trans
          (by fin_cases i <;> rfl))
    · exact (show t.getReg .x20 = e.getReg .x20 by fin_cases i <;> rfl).trans
        ((keep _ (by decide) (by decide) (by decide) (by fin_cases i <;> rfl) rfl).trans
          (by fin_cases i <;> rfl))
  · intro j hj
    have htByte (x : Word) : t.getByte x = e.getByte x := by simp only [MachineState.getByte, MachineState.getMem, htm]
    rw [htByte, lowByte, ← splitByte _ _ hj]
    by_cases h : j < 8
    · rw [if_pos h, heMem _ ?_, show d.getByte (word (outBase i + j)) =
        b.getByte (word (outBase i + j)) by simp only [MachineState.getByte, MachineState.getMem, hdStore]]
      · exact hbOut j h
      · intro r hr
        simp only [List.mem_singleton] at hr
        subst r
        left
        unfold outBase
        rw [bv_ofNat_toNat_of_lt (by omega)]
        omega
    · rw [if_neg h, show outBase i + j = outBase i + 8 + (j - 8) by omega]
      exact heOut _ (by omega)
  · intro x hx
    have hm := merged x (fun r hr => hx r (List.mem_append.mpr (.inr hr)))
    have hh := hvMem.getByte (by simp [limbRange]) x (fun r hr => hx r (List.mem_append.mpr (.inl hr)))
    simpa only [MachineState.getByte, MachineState.getMem, huMem] using hm.trans hh

private def descend (p : Parts) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => descend p n (insertHigh p ⟨n % 5, Nat.mod_lt _ (by decide)⟩ acc)

private theorem round_le (p : Parts) (i : Fin 5) (acc : Nat) :
    acc ≤ insertHigh p i acc := by
  have hc : 1 ≤ cap i := by fin_cases i <;> decide
  unfold insertHigh
  calc
    acc ≤ acc * cap i := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left acc hc
    _ ≤ _ := Nat.le_add_right _ _

private theorem descend_le (p : Parts) (n acc : Nat) : acc ≤ descend p n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => exact (round_le p _ acc).trans (ih _)

private theorem loop (s : MachineState) (p : Parts) (n acc : Nat) (hn : n ≤ 5)
    (hpc : if n = 0 then s.pc = 0x27a4#64 else Cursor s ⟨n - 1, by omega⟩)
    (hsp : s.getReg .x2 = limbsBase) (ha : AccAt s acc)
    (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hfit : descend p n acc < base ^ 44) :
    ∃ t, Steps signImage s (443 * n) (575 * n) t ∧ t.pc = 0x27a4#64 ∧
      t.getReg .x2 = limbsBase ∧ AccAt t (descend p n acc) ∧
      (∀ i : Fin 5, i.val < n → ∀ j < 12, t.getByte (word (outBase i + j)) = lowByte p i j) ∧
      ByteFrame (limbRange ++ [(2692, 2692 + 12 * n)]) s t := by
  induction n generalizing s acc with
  | zero =>
    exact ⟨s, Steps.refl s, by simpa using hpc, hsp, ha, fun i h => by omega, fun _ _ => rfl⟩
  | succ n ih =>
    let i : Fin 5 := ⟨n, by omega⟩
    have hc : Cursor s i := by simpa [i] using hpc
    have hd : descend p (n + 1) acc = descend p n (insertHigh p i acc) := by
      simp only [descend, Nat.mod_eq_of_lt (by omega : n < 5), i]
    rw [hd] at hfit ⊢
    obtain ⟨u, hstep, hpu, hcu, huu, hus, huo, huf⟩ :=
      round s p i acc hc ha hr hw ((descend_le p n _).trans_lt hfit)
    have hfu : MemEqOutside frame s u := by
      apply (huf.mono (r₂ := frame) ?_).to_frame hstep (by simp [frame])
      intro a hh r hrr
      simp only [limbRange, List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hrr
      rcases hrr with rfl | rfl
      · exact hh _ (by simp [frame])
      · have ho := hh (2688, 2752) (by simp [frame])
        unfold outBase
        change (a.toNat < 2692 + 12 * n ∨ 2692 + 12 * n + 12 ≤ a.toNat)
        omega
    have hpcu : if n = 0 then u.pc = 0x27a4#64 else Cursor u ⟨n - 1, by omega⟩ := by
      by_cases hz : n = 0
      · simpa only [hz, if_true, nextPC, i] using hpu
      · rw [if_neg hz]
        exact hcu (by change 0 < n; omega)
    obtain ⟨t, hs, hpt, hst, hat, hbytes, hf⟩ :=
      ih u _ (by omega) hpcu hus huu (keep_data hr hfu) (keep_slots hw hfu) hfit
    refine ⟨t, (hstep.trans hs).of_eq (by omega) (by omega), hpt, hst, hat, ?_, ?_⟩
    · intro l hl j hj
      by_cases hh : l.val < n
      · exact hbytes l hh j hj
      · have hli : l = i := Fin.ext (by change l.val = n; omega)
        subst l
        rw [hf _ ?_, huo j hj]
        intro r hr
        simp only [limbRange, List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by dsimp [outBase, i]; omega)]
        rcases hr with rfl | rfl
        · left
          dsimp [outBase, i]
          omega
        · right
          dsimp [outBase, i]
          omega
    · intro a hh
      have hs' := hh (0xfff4d0, 0xfff580) (by simp [limbRange])
      have ho := hh (2692, 2692 + 12 * (n + 1)) (by simp [limbRange])
      rw [hf a ?_, huf a ?_]
      · intro r hr
        simp only [limbRange, List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hs'
        · dsimp [outBase, i]; omega
      · intro r hr
        simp only [limbRange, List.singleton_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact hs'
        · omega

/-- Pack all five carried quotients and retain the high parts in the tail. -/
theorem run (s : MachineState) (p : Parts) (acc : Nat) (hp : s.pc = 0x2700#64)
    (hsp : s.getReg .x2 = limbsBase) (h8 : s.getReg .x8 = 0xffffffff#64)
    (ha : AccAt s acc) (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hfit : quotients p acc < base ^ 44) :
    ∃ t, Steps signImage s 2222 2882 t ∧ t.pc = 0x27a4#64 ∧
      t.getReg .x2 = limbsBase ∧ AccAt t (quotients p acc) ∧
      (∀ i : Fin 5, ∀ j < 12, t.getByte (word (outBase i + j)) = lowByte p i j) ∧
      ByteFrame byteFrame s t := by
  let u := enter.res.toState s
  have hs := (pathRun_sound {} signImage 0x271c#64 s 8 0x2700#64 _ _
    enter (by simp [enter.res])).1
  rw [← hp, SymState.init_toState] at hs
  have hc : Cursor u 4 := ⟨rfl, hsp, h8, rfl, rfl, rfl, rfl⟩
  have hau : AccAt u acc := by
    obtain ⟨xs, hl, hh, hv⟩ := ha.exists_limbs
    exact ⟨xs, hl, fun i => hh i, hv⟩
  have hru : RodataAt signImage u := hr.of_getMem_eq (fun _ => rfl)
  have hwu : WireSlots.At u p := hw.of_mem (fun _ _ _ => rfl)
  obtain ⟨t, ht, hpt, hst, hat, hb, hf⟩ :=
    loop u p 5 acc (by decide) hc hsp hau hru hwu hfit
  exact ⟨t, hs.trans ht, hpt, hst, hat, fun i => hb i i.isLt, hf⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunQuotients
