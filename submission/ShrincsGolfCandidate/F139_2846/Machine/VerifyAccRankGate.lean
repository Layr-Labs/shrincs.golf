import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open private mem_word word dataEnd from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeTables

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

abbrev rankAddr (l : Fin 4) : Word := BitVec.ofNat 64 (0xfdf420 + 16 * l.val)
abbrev payloadAddr (l : Fin 4) : Word := BitVec.ofNat 64 (0xfdeff8 + 8 * l.val)

private def rankLimit (l : Fin 4) : BitVec 128 := BitVec.ofNat 128 (htKr l * layerCount l)

private theorem data_word (s : MachineState) (h : RodataAt verifyImage s) (a : Nat)
    (ha : a % 8 = 0) (hl : 0xfdef90 ≤ a) (hh : a + 8 ≤ 0xfffff7) :
    s.getMem (BitVec.ofNat 64 a) = word a :=
  mem_word s h a ha (by rw [dataBase_verify]; exact hl)
    (by rw [dataEnd]; exact hh)

private theorem rankLo (s : MachineState) (h : RodataAt verifyImage s) (l : Fin 4) :
    s.getMem (rankAddr l) = (rankLimit l).extractLsb' 0 64 := by
  rw [data_word s h (0xfdf420 + 16 * l.val) (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem rankHi (s : MachineState) (h : RodataAt verifyImage s) (l : Fin 4) :
    s.getMem (rankAddr l + 8#64) = (rankLimit l).extractLsb' 64 64 := by
  rw [← show BitVec.ofNat 64 8 = 8#64 from rfl, bv_ofNat_add,
    data_word s h (0xfdf420 + 16 * l.val + 8) (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem payloadLimit (s : MachineState) (h : RodataAt verifyImage s) (l : Fin 4) :
    s.getMem (payloadAddr l) = BitVec.ofNat 64 (htKt l * htT l) := by
  rw [data_word s h (0xfdeff8 + 8 * l.val) (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

shrincs_block load := symRun {} verify_block_11a8 0x11a8#64 8
shrincs_block high := symRun {} verify_block_11c4 0x11c4#64 3
shrincs_block low := symRun {} verify_block_11cc 0x11cc#64 3
shrincs_block checkRank := symRun {} verify_block_11d4 0x11d4#64 3
shrincs_block checkPayload := symRun {} verify_block_11dc 0x11dc#64 7

abbrev clobbers : List Reg := [.x10, .x11, .x12, .x15, .x22]

private theorem compare (s : MachineState) (l : Fin 4) (a : BitVec 256)
    (hpc : s.pc = 0x11a8#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (16 * l.val))
    (h18 : s.getReg .x18 = 0x1180#64)
    (ha : AnswerAt s a) (hro : RodataAt verifyImage s) :
    ∃ t, Steps verifyImage s 9 9 t ∧ t.pc = 0x11d4#64 ∧
      t.getReg .x12 = (if lo128 a < htKr l * layerCount l then 1#64 else 0#64) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t ∧
      pair t .x10 .x11 = BitVec.ofNat 128 (lo128 a) := by
  let u := load.res.toState s
  have ho : load.res.obligs s := by
    fin_cases l <;> simp [load.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, h13, h18] <;> decide
  have hsu := symRun_sound load codeAt_verify_block_11a8 s hpc ho
  have hAddr : u.getReg .x12 = rankAddr l := by
    change s.getReg .x13 + 0xfdf420#64 = _
    rw [h13]
    fin_cases l <;> rfl
  have hl : u.getReg .x10 = a.extractLsb' 0 64 := by
    change s.getMem (s.getReg .x18) = _
    rw [h18]
    exact ha.1
  have hh : u.getReg .x11 = a.extractLsb' 64 64 := by
    change s.getMem (s.getReg .x18 + 8#64) = _
    rw [h18]
    exact ha.2.1
  have hlim : u.getReg .x15 = (rankLimit l).extractLsb' 64 64 := by
    change s.getMem (s.getReg .x13 + 0xfdf428#64) = _
    have he : s.getReg .x13 + 0xfdf428#64 = rankAddr l + 8#64 := by
      rw [h13]
      fin_cases l <;> rfl
    rw [he, rankHi s hro]
  have huPc : u.pc = if u.getReg .x11 = u.getReg .x15 then 0x11cc#64 else 0x11c4#64 := by
    change (if u.getReg .x11 == u.getReg .x15 then 0x11cc#64 else 0x11c4#64) = _
    simp only [beq_iff_eq]
  have hMem : u.mem = s.mem := rfl
  have hlow : u.getMem (u.getReg .x12) = (rankLimit l).extractLsb' 0 64 := by
    rw [hAddr, MachineState.getMem, hMem]
    exact rankLo s hro l
  have hcmp : less (u.getReg .x10) (u.getReg .x11) (u.getMem (u.getReg .x12)) (u.getReg .x15) = true ↔
      lo128 a < htKr l * layerCount l := by
    rw [hl, hh, hlim, hlow, less_eq, answer_pair]
    have he : (rankLimit l).extractLsb' 64 64 ++ (rankLimit l).extractLsb' 0 64 = rankLimit l := by
      fin_cases l <;> rfl
    rw [he, BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat]
    have hn : lo128 a < 2 ^ 128 := (a.extractLsb' 0 128).isLt
    change lo128 a % 2 ^ 128 < (rankLimit l).toNat ↔ _
    rw [Nat.mod_eq_of_lt hn]
    have hf : htKr l * layerCount l < 2 ^ 128 := by fin_cases l <;> decide
    unfold rankLimit
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  have huPair : pair u .x10 .x11 = BitVec.ofNat 128 (lo128 a) := by
    rw [pair, hl, hh, answer_pair]
  have huReg : RegsPreserved clobbers s u := SymState.regsPreserved (st := load.res.st) rfl s _
  by_cases hb : u.getReg .x11 = u.getReg .x15
  · have ho' : low.res.obligs u := by
      rw [Result.obligs]
      fin_cases l <;> simp [low.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hAddr, accessValid] <;> decide
    let t := low.res.toState u
    have hut := symRun_sound low codeAt_verify_block_11cc u (huPc.trans (if_pos hb)) ho'
    have hc : (u.getReg .x10).ult (u.getMem (u.getReg .x12)) ↔ lo128 a < htKr l * layerCount l := by
      simpa only [less, if_pos hb] using hcmp
    refine ⟨t, hsu.trans hut, rfl, ?_, hMem,
      huReg.trans (SymState.regsPreserved (st := low.res.st) rfl u _) (fun _ x => x) (fun _ x => x), huPair⟩
    change (if (u.getReg .x10).ult (u.getMem (u.getReg .x12)) then 1#64 else 0#64) = _
    simp only [hc]
  · have ho' : high.res.obligs u := by simp [high.res, Result.obligs, Oblig.all]
    let t := high.res.toState u
    have hut := symRun_sound high codeAt_verify_block_11c4 u (huPc.trans (if_neg hb)) ho'
    have hc : (u.getReg .x11).ult (u.getReg .x15) ↔ lo128 a < htKr l * layerCount l := by
      simpa only [less, if_neg hb] using hcmp
    refine ⟨t, hsu.trans hut, rfl, ?_, hMem,
      huReg.trans (SymState.regsPreserved (st := high.res.st) rfl u _) (fun _ x => x) (fun _ x => x), huPair⟩
    change (if (u.getReg .x11).ult (u.getReg .x15) then 1#64 else 0#64) = _
    simp only [hc]

/-- The caller checks both digest limbs before it computes the 128-bit remainder. -/
theorem run (s : MachineState) (l : Fin 4) (a : BitVec 256)
    (hpc : s.pc = 0x11a8#64) (h13 : s.getReg .x13 = BitVec.ofNat 64 (16 * l.val))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (8 * l.val)) (h18 : s.getReg .x18 = 0x1180#64)
    (ha : AnswerAt s a) (hro : RodataAt verifyImage s) :
    ∃ c ≤ 17, ∃ t, Steps verifyImage s c c t ∧
      t.pc = (if wotsValidAns l a then 0x11f4#64 else 0x1418#64) ∧
      t.getReg .x22 = 1#64 ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t ∧
      pair t .x10 .x11 = BitVec.ofNat 128 (lo128 a) ∧
      (wotsValidAns l a = true → t.getReg .x12 = a.extractLsb' 128 64) := by
  obtain ⟨u, hsu, huPc, huCmp, hum, hur, huPair⟩ := compare s l a hpc h13 h18 ha hro
  let v := checkRank.res.toState u
  have huv := symRun_sound checkRank codeAt_verify_block_11d4 u huPc
    (by simp [checkRank.res, Result.obligs, Oblig.all])
  have hv : v.pc = if lo128 a < htKr l * layerCount l then 0x11dc#64 else 0x1418#64 := by
    change (if u.getReg .x12 == 0#64 then 0x1418#64 else 0x11dc#64) = _
    rw [huCmp]
    split <;> rfl
  have hvr : RegsPreserved clobbers s v := hur.trans (SymState.regsPreserved (st := checkRank.res.st) rfl u _)
    (fun _ x => x) (fun _ x => x)
  by_cases h : lo128 a < htKr l * layerCount l
  · have hv16 := (hvr .x16 (by decide)).trans h16
    have hv18 := (hvr .x18 (by decide)).trans h18
    have hvm : v.mem = s.mem := hum
    have ho : checkPayload.res.obligs v := by
      fin_cases l <;> simp [checkPayload.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hv16, hv18, accessValid] <;> decide
    let t := checkPayload.res.toState v
    have hvt := symRun_sound checkPayload codeAt_verify_block_11dc v (by rwa [if_pos h] at hv) ho
    have hp : v.getMem (v.getReg .x18 + 16#64) = a.extractLsb' 128 64 := by
      rw [hv18, MachineState.getMem, hvm]
      exact ha.2.2.1
    have hp' : v.getMem (v.getReg .x16 + 0xfdeff8#64) = BitVec.ofNat 64 (htKt l * htT l) := by
      rw [hv16]
      have he : BitVec.ofNat 64 (8 * l.val) + 0xfdeff8#64 = payloadAddr l := by fin_cases l <;> rfl
      rw [he, MachineState.getMem, hvm]
      exact payloadLimit s hro l
    refine ⟨17, le_rfl, t, (hsu.trans huv).trans hvt, ?_, rfl, hvm,
      hvr.trans (SymState.regsPreserved (st := checkPayload.res.st) rfl v _) (fun _ x => x) (fun _ x => x), huPair, fun _ => hp⟩
    change (if !(v.getMem (v.getReg .x18 + 16#64)).ult (v.getMem (v.getReg .x16 + 0xfdeff8#64))
      then 0x1418#64 else 0x11f4#64) = _
    have hb : htKt l * htT l < 2 ^ 64 := by fin_cases l <;> decide
    rw [hp, hp', wotsValidAns, decide_eq_true h, Bool.true_and]
    by_cases hz : (a.extractLsb' 128 64).toNat < htKt l * htT l
    · rw [decide_eq_true hz, show _ = true from BitVec.ult_iff_toNat_lt.mpr
        (by rwa [bv_ofNat_toNat_of_lt hb])]
      rfl
    · rw [decide_eq_false hz, show (a.extractLsb' 128 64).ult (BitVec.ofNat 64 (htKt l * htT l)) = false from
        Bool.eq_false_iff.mpr (fun he => hz (by
          have hlt := BitVec.ult_iff_toNat_lt.mp he
          rwa [bv_ofNat_toNat_of_lt hb] at hlt))]
      rfl
  · refine ⟨11, by decide, v, hsu.trans huv, ?_, rfl, hum, hvr, huPair, ?_⟩
    · rw [hv, if_neg h, wotsValidAns, decide_eq_false h]
      rfl
    · simp [wotsValidAns, h]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
