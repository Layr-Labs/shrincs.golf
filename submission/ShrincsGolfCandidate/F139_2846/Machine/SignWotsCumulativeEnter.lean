import ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeEnter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame
open ShrincsGolfCandidate.F139_2846.Machine.SignWotsFactorial
open private stack_valid from ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeFrame
open private smallSigned from ShrincsGolfCandidate.F139_2846.Machine.SignTopChildren

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

private def saveCode := sign_block_3598.take 14
private def tailCode := (sign_block_3598.drop 15).take 8
shrincs_block gateBlock := symRun {} sign_block_3594 0x3594#64 1
shrincs_block saveBlock := symRun {} saveCode 0x3598#64 14
shrincs_block tailBlock := symRun {} tailCode 0x35d4#64 8

abbrev enterClobbers := [Reg.x2, .x5, .x6, .x7, .x13, .x14, .x15, .x16, .x17, .x28]

theorem tables_frame {s t : MachineState} {ranges : List (Nat × Nat)} (h : TablesAt s)
    (hGap : ∀ r ∈ ranges, 0xd610 ≤ r.1 ∧ r.2 ≤ 0xfffb80)
    (hMem : MemEqOutside ranges s t) : TablesAt t := by
  have keep (a : Word) (ha : a.toNat < 0xd610 ∨ 0xfffb80 ≤ a.toNat) : t.getMem a = s.getMem a :=
    hMem a (fun r hr => ha.elim (fun h => Or.inl (h.trans_le (hGap r hr).1))
      (fun h => Or.inr ((hGap r hr).2.trans h)))
  constructor
  · intro n hn
    unfold wordAt
    rw [keep (oddAddress n) (.inl (by simp only [oddAddress, BitVec.toNat_ofNat]; omega)),
      keep (oddAddress n + 8#64) (.inl (by simp only [oddAddress, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact h.odd n hn
  · intro n hn
    unfold wordAt
    rw [keep (invAddress n) (.inl (by simp only [invAddress, BitVec.toNat_ofNat]; omega)),
      keep (invAddress n + 8#64) (.inl (by simp only [invAddress, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    exact h.inv n hn
  · intro n hn
    unfold MachineState.getByte
    rw [keep _ (.inl (by rw [alignToDword_toNat]; simp only [valAddress, BitVec.toNat_ofNat]; omega))]
    exact h.val n hn
  · intro k hk j hj
    have hm : k * (k + 1) ≤ 22 * 23 := Nat.mul_le_mul hk (by omega)
    have hIdx : k * (k + 1) / 2 + j ≤ 275 := by omega
    unfold MachineState.getWord32
    rw [keep _ (.inr (by rw [alignToDword_toNat]; simp only [chooseAddress, BitVec.toNat_ofNat]; omega))]
    exact h.choose k hk j hj


theorem tables_kept {s t : MachineState} {p : Word} (h : TablesAt s)
    (hpLo : 0xd610 ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 0xfffb80)
    (hMem : MemEqOutside (stackRange p) s t) : TablesAt t :=
  tables_frame h (by intro r hr; rcases List.mem_singleton.mp hr with rfl; exact ⟨hpLo, hpHi⟩) hMem

/-- Save the cumulative routine's local registers and initialize its table
    cursors, parity index, and two-limb accumulator. -/
theorem enter (s : MachineState) (p : Word) (w b k : Nat) (hb : b + k ≤ 526) (hk : k ≤ 22)
    (hp : StackValid p) (hpLo : 0xd610 ≤ p.toNat) (hpHi : p.toNat + 32 ≤ 0xfffb80)
    (hpc : s.pc = sign_pc_cumulative) (hSp : s.getReg .x2 = p + 32#64)
    (hW : s.getReg .x10 = BitVec.ofNat 64 w) (hB : s.getReg .x12 = BitVec.ofNat 64 b)
    (hK : s.getReg .x11 = BitVec.ofNat 64 k) (hTables : TablesAt s) :
    ∃ t, Steps signImage s 24 27 t ∧ t.pc = 0x35f4#64 ∧ t.getReg .x2 = p ∧
      t.getReg .x10 = BitVec.ofNat 64 w ∧ t.getReg .x11 = BitVec.ofNat 64 k ∧
      t.getReg .x12 = BitVec.ofNat 64 b ∧ t.getReg .x16 = BitVec.ofNat 64 k ∧ t.getReg .x15 = 0#64 ∧
      t.getReg .x5 = (BitVec.ofNat 8 (valuation k)).zeroExtend 64 ∧ acc t = 0#128 ∧
      t.getReg .x6 = chooseAddress k 0 ∧ t.getReg .x7 = 0x9000#64 ∧
      t.getReg .x28 = 0xb200#64 ∧ t.getReg .x17 = 0xd000#64 ∧
      SavedAt t s p ∧ RegsPreserved enterClobbers s t ∧ MemEqOutside (stackRange p) s t := by
  let u := gateBlock.res.toState s
  have hsu := symRun_sound gateBlock codeAt_sign_block_3594 s hpc (by simp [Result.obligs, gateBlock.res, Oblig.all])
  have huPc : u.pc = 0x3598#64 := by
    change (if CmpOp.eval .lt (s.getReg .x12) 0#64 then _ else _) = _
    have hMsb : (BitVec.ofNat 64 b).msb = false := by
      rw [BitVec.msb_eq_decide, bv_ofNat_toNat_of_lt (by omega)]
      exact decide_eq_false (by omega)
    rw [hB]
    simp [CmpOp.eval, E.eval, BitVec.slt, BitVec.toInt, hMsb, BitVec.toNat_ofNat] <;> omega
  have huReg : RegsPreserved [] s u := SymState.regsPreserved (st := gateBlock.res.st) rfl s _
  have huSp : u.getReg .x2 = p + 32#64 := hSp
  let v := saveBlock.res.toState u
  have hvSp : v.getReg .x2 = p := by
    change u.getReg .x2 + 0xffffffffffffffe0#64 = _
    rw [huSp, BitVec.add_assoc]
    exact BitVec.add_zero p
  have ho : saveBlock.res.obligs u := by
    apply (Oblig.all_iff u _).mpr
    intro o ho
    simp only [saveBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> simp only [Oblig.holds, E.eval, Addr.eval, huSp, BitVec.add_assoc]
    · exact stack_valid p hp 0
    · exact stack_valid p hp 1
    · exact stack_valid p hp 2
    · exact stack_valid p hp 3
  have huv := symRun_sound saveBlock (CodeAt.sub codeAt_sign_block_3598 0 14 (by decide)) u huPc ho
  have hAdd (x y : Word) : p + x = p + y ↔ x = y := ⟨word_add_cancel_left, congrArg (p + ·)⟩
  have hvSave : SavedAt v s p := by
    intro j
    fin_cases j <;> simp (config := {decide := true}) [v, Result.toState_getMem, saveBlock.res, memEval, Addr.eval, E.eval,
      huSp, BitVec.add_assoc, hAdd, savedReg, huReg] <;> rfl
  have hvMem : MemEqOutside (stackRange p) s v := by
    apply SymState.memEqOutside (s := u)
    intro kv hk a ha he
    have hout := ha _ (List.mem_singleton_self _)
    rw [he] at hout
    have hHi := hp.2
    simp only [saveBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, huSp, BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_ofNat,
        Prod.fst, Prod.snd, MEMORY_BYTES] at * <;> omega
  have hvReg : RegsPreserved [.x2, .x5, .x6, .x13, .x14, .x15, .x16, .x17] u v :=
    SymState.regsPreserved (st := saveBlock.res.st) rfl u _
  have hvK : v.getReg .x16 = BitVec.ofNat 64 k := by
    change (u.getReg .x11 <<< 32) >>> 32 = _
    rw [show u.getReg .x11 = s.getReg .x11 from rfl, hK]
    interval_cases k <;> decide
  have hvVal : v.getReg .x5 + signExtend12 1024#12 = valAddress k := by
    change ((u.getReg .x11 <<< 32) >>> 32) + 0xd000#64 + 1024#64 = _
    rw [show ((u.getReg .x11 <<< 32) >>> 32) = BitVec.ofNat 64 k from hvK, BitVec.add_assoc,
      show (0xd000#64 : Word) + 1024#64 = BitVec.ofNat 64 0xd400 from rfl, bv_ofNat_add, Nat.add_comm]
  have hvValid : accessValid (v.getReg .x5 + signExtend12 1024#12) 1 = true := by
    rw [hvVal]
    apply accessValid_of_nat <;> simp only [valAddress, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega
  let x := ((v.setReg .x5 ((v.getByte (v.getReg .x5 + signExtend12 1024#12)).zeroExtend 64)).setPC (v.pc + 4#64))
  have hvx : Steps signImage v 1 1 x :=
    Steps.of_lbu (CodeAt.fetch_at codeAt_sign_block_3598 14 _ rfl v rfl) hvValid
  have hxV : x.getReg .x5 = (BitVec.ofNat 8 (valuation k)).zeroExtend 64 := by
    have hh : x.getReg .x5 = (v.getByte (v.getReg .x5 + signExtend12 1024#12)).zeroExtend 64 :=
      by
        change (v.setReg .x5 _).getReg .x5 = _
        exact MachineState.getReg_setReg_eq (by decide : Reg.x5 ≠ Reg.x0)
    rwa [hvVal, (tables_kept hTables hpLo hpHi hvMem).val k (by omega)] at hh
  let t := tailBlock.res.toState x
  have hxt := symRun_sound tailBlock (CodeAt.sub codeAt_sign_block_3598 15 8 (by decide)) x rfl
    (by simp [Result.obligs, tailBlock.res, Oblig.all])
  have htRow : t.getReg .x6 = chooseAddress k 0 := by
    have hxCount : x.getReg .x6 = (s.getReg .x11 + 1#64) * s.getReg .x11 := rfl
    change (BinOp.eval (.w .srl) (x.getReg .x6) 1#64 <<< 2) + 0xfffb80#64 = _
    rw [hxCount, hK]
    interval_cases k <;> decide
  have hxReg : RegsPreserved [.x5] v x := by
    intro r hr
    change (v.setReg .x5 _).getReg r = _
    exact MachineState.getReg_setReg_ne v .x5 r _ (fun h => hr (by simp [h]))
  have htReg : RegsPreserved [.x6, .x7, .x28] x t := SymState.regsPreserved (st := tailBlock.res.st) rfl x _
  refine ⟨t, ((hsu.trans huv).trans hvx).trans hxt, rfl, hvSp, hW, hK, hB, hvK, rfl,
    (htReg .x5 (by decide)).trans hxV, ?_, htRow, rfl, rfl, rfl, hvSave, ?_, hvMem⟩
  · change (0#64 ++ 0#64) = 0#128
    decide
  · exact ((huReg.trans hvReg (by simp) (fun _ x => reg_mem_of_subset (by decide) x)).trans hxReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)).trans htReg
      (fun _ x => x) (fun _ x => reg_mem_of_subset (by decide) x)

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsCumulativeEnter
