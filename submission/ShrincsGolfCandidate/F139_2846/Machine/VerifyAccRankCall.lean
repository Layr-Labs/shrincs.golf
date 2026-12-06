import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankRun
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankStep (dividend)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyTopWords (lo)
open private data_word from ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankGate

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev digitsPtr : Word := VerifyStart.stack + 49#64
abbrev clobbers : List Reg := [.x1, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19]

shrincs_block callBlock := symRun {} verify_block_1248 0x1248#64 11
shrincs_block nextBlock := symRun {} verify_block_1270 0x1270#64 9

private theorem modulusLo (s : MachineState) (h : RodataAt verifyImage s) (l : Fin 4) :
    s.getMem (lo (16 * l.val) + 0xfdf090#64) = (BitVec.ofNat 128 (layerCount l)).extractLsb' 0 64 := by
  rw [← show lo 0xfdf090 = 0xfdf090#64 from rfl, bv_ofNat_add,
    data_word s h (16 * l.val + 0xfdf090) (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem modulusHi (s : MachineState) (h : RodataAt verifyImage s) (l : Fin 4) :
    s.getMem (lo (16 * l.val) + 0xfdf098#64) = (BitVec.ofNat 128 (layerCount l)).extractLsb' 64 64 := by
  rw [← show lo 0xfdf098 = 0xfdf098#64 from rfl, bv_ofNat_add,
    data_word s h (16 * l.val + 0xfdf098) (by omega) (by omega) (by have := l.isLt; omega)]
  fin_cases l <;> decide

private theorem htCut (l : Fin 4) :
    lo (htH l) - (if (lo l.val + 0xfffffffffffffffd#64).ult 1#64 then 1#64 else 0#64) =
      lo (htH l - if l = 3 then 1 else 0) := by
  fin_cases l <;> decide

/-- Load the modulus from the verifier image, call rank reduction, and pass
    the resulting double word into the unranking routine. -/
theorem run (s : MachineState) (l : Fin 4) (a : BitVec 256)
    (hpc : s.pc = 0x1248#64) (hsp : s.getReg .x2 = VerifyStart.stack)
    (h9 : s.getReg .x9 = lo l.val) (h13 : s.getReg .x13 = lo (16 * l.val))
    (h14 : s.getReg .x14 = lo (htH l)) (hro : RodataAt verifyImage s)
    (hnum : dividend s = BitVec.ofNat 128 (lo128 a))
    (hvalid : lo128 a < htKr l * layerCount l) :
    ∃ k ≤ 297, ∃ t, Steps verifyImage s k k t ∧ t.pc = verify_pc_unrank_wots ∧
      t.getReg .x1 = 0x1290#64 ∧ t.getReg .x10 = lo l.val ∧
      pair t .x11 .x12 = BitVec.ofNat 128 (wotsRank l a).val ∧ t.getReg .x13 = digitsPtr ∧
      t.getReg .x19 = lo (htH l - if l = 3 then 1 else 0) ∧
      t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let u := callBlock.res.toState s
  have ho : callBlock.res.obligs s := by
    fin_cases l <;> simp [callBlock.res, Result.obligs, Oblig.all, Oblig.holds, E.eval, Addr.eval, h13] <;> decide
  have hs : Steps verifyImage s 10 10 u := symRun_sound callBlock codeAt_verify_block_1248 s hpc ho
  have hmod : pair u .x12 .x13 = BitVec.ofNat 128 (layerCount l) := by
    change (s.getMem (s.getReg .x13 + 0xfdf098#64) ++ s.getMem (s.getReg .x13 + 0xfdf090#64)) =
      BitVec.ofNat 128 (layerCount l)
    rw [h13, modulusLo s hro, modulusHi s hro]
    fin_cases l <;> rfl
  have hcut : u.getReg .x19 = lo (htH l - if l = 3 then 1 else 0) := by
    change s.getReg .x14 -
      (if (s.getReg .x9 + 0xfffffffffffffffd#64).ult 1#64 then 1#64 else 0#64) = _
    rw [h14, h9, htCut]
  obtain ⟨k, hk, v, huv, hvp, hvn, hvm, hvr⟩ :=
    VerifyAccRankRun.run u l a rfl hnum hmod hvalid
  have hLink : u.getReg .x1 = 0x1270#64 := rfl
  have hvp' : v.pc = 0x1270#64 := by rw [hvp, hLink]; decide
  let t := nextBlock.res.toState v
  have ht : Steps verifyImage v 8 8 t := symRun_sound nextBlock codeAt_verify_block_1270 v hvp'
    (by simp [nextBlock.res, Result.obligs, Oblig.all])
  have hur : RegsPreserved clobbers s u := SymState.regsPreserved (st := callBlock.res.st) rfl s _
  have hsv : RegsPreserved clobbers s v := hur.trans hvr (fun _ x => x)
    (fun r hr => by simp [VerifyAccRankStep.clobbers, clobbers] at hr ⊢; tauto)
  refine ⟨10 + k + 8, by omega, t, (hs.trans huv).trans ht, rfl, rfl,
    (hsv .x9 (by decide)).trans h9, hvn, ?_, (hvr .x19 (by decide)).trans hcut, hvm, ?_⟩
  · change v.getReg .x2 + 49#64 = _
    rw [hsv .x2 (by decide), hsp]
  · exact hsv.trans (SymState.regsPreserved (st := nextBlock.res.st) rfl v _) (fun _ x => x) (fun _ x => x)


end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankCall
