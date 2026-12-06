import ShrincsGolfCandidate.F139_2846.Machine.SignDigestQuery

namespace ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

shrincs_block rankHi := symRun {} sign_block_141c 0x141c#64 4
shrincs_block rankLo := symRun {} sign_block_1428 0x1428#64 3
shrincs_block rankCmp := symRun {} sign_block_1430 0x1430#64 3

private theorem toNat_rank (a : BitVec 256) :
    lo128 a = (a.extractLsb' 64 64).toNat * 2 ^ 64 + (a.extractLsb' 0 64).toNat := by
  have he : a.extractLsb' 0 128 = a.extractLsb' 64 64 ++ a.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add, hi,
      decide_true, Bool.true_and]
    by_cases h : i < 64
    · simp [h]
    · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  simp only [lo128, he, BitVec.toNat_append]
  rw [Nat.or_comm, nat_lor_eq_add_of_shift (a.extractLsb' 0 64).isLt, Nat.add_comm]

private theorem compare (s : MachineState) (x y : Word) (hp : s.pc = 0x1430#64)
    (hx : s.getReg .x10 = x) (hy : s.getReg .x11 = y) :
    ∃ t, Steps signImage s 2 2 t ∧
      t.pc = (if x.toNat < y.toNat then 0x1438#64 else 0x144c#64) ∧
      RegsPreserved [.x10, .x11] s t ∧ t.mem = s.mem := by
  let t := rankCmp.res.toState s
  have ho : rankCmp.res.obligs s := by simp [Result.obligs, rankCmp.res, Oblig.all]
  refine ⟨t, symRun_sound rankCmp codeAt_sign_block_1430 s hp ho, ?_,
    SymState.regsPreserved (st := rankCmp.res.st) rfl s _, rfl⟩
  simp only [t, rankCmp.res, Result.toState, SymState.toState, E.eval, CmpOp.eval, BinOp.eval,
    beq_iff_eq, hx, hy, BitVec.ult]
  split <;> rename_i hh
  · have hlt : x.toNat < y.toNat := of_decide_eq_true hh
    simp [hlt]
  · have hn : ¬ x.toNat < y.toNat := fun h => hh (decide_eq_true h)
    simp [hn]

structure RankLimit (s : MachineState) (p : Word) (layer : Fin 4) : Prop where
  address : s.getReg .x17 = p
  valid0 : accessValid p 8 = true
  valid1 : accessValid (p + 8#64) 8 = true
  value : (s.getMem (p + 8#64)).toNat * 2 ^ 64 + (s.getMem p).toNat = htKr layer * layerCount layer

/-- Compare the two low answer words against the signer rank bound. On a
    high-word tie, the low word determines whether the rank is accepted. -/
theorem rank (s : MachineState) (p : Word) (l : Fin 4) (a : BitVec 256)
    (hp : s.pc = 0x141c#64) (hptr : s.getReg .x8 = 0x1180#64)
    (ha : AnswerAt s a) (hl : RankLimit s p l) :
    ∃ k t, k ≤ 7 ∧ Steps signImage s k k t ∧
      t.pc = (if lo128 a < htKr l * layerCount l then 0x1438#64 else 0x144c#64) ∧
      RegsPreserved [.x10, .x11] s t ∧ t.mem = s.mem := by
  let u := rankHi.res.toState s
  have ho : rankHi.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, rankHi.res, Oblig.all, Oblig.holds, E.eval,
      Addr.eval, hptr, hl.address, hl.valid1]
  have hsu := symRun_sound rankHi codeAt_sign_block_141c s hp ho
  have huReg : RegsPreserved [.x10, .x11] s u :=
    SymState.regsPreserved (st := rankHi.res.st) rfl s _
  have hx : u.getReg .x10 = a.extractLsb' 64 64 := by
    change s.getMem (s.getReg .x8 + 8#64) = _
    rw [hptr]
    exact ha.2.1
  have hy : u.getReg .x11 = s.getMem (p + 8#64) := by
    change s.getMem (s.getReg .x17 + 8#64) = _
    rw [hl.address]
  have huPc : u.pc = if a.extractLsb' 64 64 = s.getMem (p + 8#64) then 0x1428#64 else 0x1430#64 := by
    simp only [u, rankHi.res, Result.toState, SymState.toState, E.eval, BinOp.eval, CmpOp.eval,
      hptr, hl.address, show (0x1180#64 : Word) + 8#64 = 0x1188#64 from rfl, ha.2.1]
    by_cases h : a.extractLsb' 64 64 = s.getMem (p + 8#64) <;> simp [h]
  rw [← hl.value, toNat_rank]
  have hlow (w : Word) : w.toNat < 2 ^ 64 := w.isLt
  by_cases he : a.extractLsb' 64 64 = s.getMem (p + 8#64)
  · rw [if_pos he] at huPc
    let v := rankLo.res.toState u
    have huPtr : u.getReg .x8 = 0x1180#64 := hptr
    have huLimit : u.getReg .x17 = p := hl.address
    have hov : rankLo.res.obligs u := by
      simp (config := {decide := true}) [Result.obligs, rankLo.res, Oblig.all, Oblig.holds, E.eval,
        Addr.eval, huPtr, huLimit, hl.valid0]
    have huv := symRun_sound rankLo codeAt_sign_block_1428 u huPc hov
    have hvReg : RegsPreserved [.x10, .x11] u v :=
      SymState.regsPreserved (st := rankLo.res.st) rfl u _
    have hvx : v.getReg .x10 = a.extractLsb' 0 64 := by
      change u.getMem (u.getReg .x8) = _
      rw [huPtr]
      exact ha.1
    have hvy : v.getReg .x11 = s.getMem p := by
      change u.getMem (u.getReg .x17) = _
      rw [huLimit]; rfl
    obtain ⟨t, hvt, htPc, htReg, htMem⟩ := compare v _ _ rfl hvx hvy
    refine ⟨7, t, le_rfl, (hsu.trans huv).trans hvt, ?_,
      (huReg.trans hvReg (fun _ x => x) (fun _ x => x)).trans htReg (fun _ x => x) (fun _ x => x), htMem⟩
    rw [he]
    simpa only [Nat.add_lt_add_iff_left] using htPc
  · rw [if_neg he] at huPc
    obtain ⟨t, hut, htPc, htReg, htMem⟩ := compare u _ _ huPc hx hy
    refine ⟨5, t, by decide, hsu.trans hut, ?_,
      huReg.trans htReg (fun _ x => x) (fun _ x => x), htMem⟩
    have hi : (a.extractLsb' 64 64).toNat ≠ (s.getMem (p + 8#64)).toNat :=
      fun hh => he (BitVec.eq_of_toNat_eq hh)
    have hcmp : (a.extractLsb' 64 64).toNat * 2 ^ 64 + (a.extractLsb' 0 64).toNat <
        (s.getMem (p + 8#64)).toNat * 2 ^ 64 + (s.getMem p).toNat ↔
        (a.extractLsb' 64 64).toNat < (s.getMem (p + 8#64)).toNat := by
      have := hlow (a.extractLsb' 0 64)
      have := hlow (s.getMem p)
      omega
    simpa only [hcmp] using htPc

end ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank
