-- Boot-time permutation for the signer, using the byte-access lemmas of Lz.lean.
import ShrincsGolfCandidate.Match.Machine.Lz

namespace ShrincsGolfCandidate.S2769.Machine.BootPack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open Lz
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

-- Nine words in the signer's skipped HMSG return slot, starting at 0x4744.
def stripeInit : List (BitVec 32) := [
  0x00ff53b7#32, 0x00ff5537#32, 0x00ff35b7#32, 0x97058593#32, 0x000016b7#32, 0x32068313#32, 0x33f68693#32, 0x01000637#32, 0x1b10006f#32]
def stripeCode : List (BitVec 32) := [
  0x0003ce03#32, 0x01c58023#32, 0x00938393#32, 0x02d3f3b3#32, 0x00a383b3#32, 0x00158593#32, 0xfff30313#32, 0xfe0312e3#32]

-- A 64-byte stride modulo 4927 puts equal fields of adjacent records
-- together. Its inverse is 77. The loop tracks the *absolute* source
-- address, so the increment before REMU is 77 - (0xff5000 % 4927) = 9.
def stripeNext (src : Nat) : Nat :=
  (rv64_remu (W (0xff2970 + src) + 9#64) 4927#64).toNat + 9872
def unstripe : Nat → Nat → Nat → Nat → Option Nat
  | 0, m, _, _ => some m
  | n + 1, m, src, dst =>
    if src < 54928 ∧ dst < 54928 then
      unstripe n (Lz.setB m dst (Lz.byteOf m src)) (stripeNext src) (dst + 1)
    else none

private def stripeTail := stripeCode.drop 2
shrincs_block stripeStart := symRun {} stripeInit 0x4744#64 9
shrincs_block stripeStep := symRun {} stripeTail 0x511c#64 6

private theorem next_address (src : Nat) :
    rv64_remu (W (0xff2970 + src) + 9#64) 4927#64 + 0xff5000#64 =
      W (0xff2970 + stripeNext src) := by
  unfold stripeNext
  rw [Nat.add_comm _ 9872, ← Nat.add_assoc, Nat.add_comm (0xff2970 + 9872),
      W]
  simp only [BitVec.ofNat_add, BitVec.ofNat_toNat]
  rfl

private theorem stripe_iter {im : Image} (hc : CodeAt im 0x5114#64 stripeCode)
    {m src dst cnt : Nat} {s : MachineState} (hsrc : src < 54928) (hdst : dst < 54928)
    (hc1 : 1 ≤ cnt) (hc2 : cnt ≤ 4896)
    (hp : s.pc = 0x5114#64) (h7 : s.getReg .x7 = W (0xff2970 + src))
    (h11 : s.getReg .x11 = W (0xff2970 + dst)) (h6 : s.getReg .x6 = W cnt)
    (h10 : s.getReg .x10 = 0xff5000#64) (h13 : s.getReg .x13 = 4927#64)
    (hb : BytesAt s 0xff2970 54928 m) :
    ∃ u, Steps im s 8 11 u ∧ u.pc = (if cnt = 1 then 0x5134#64 else 0x5114#64) ∧
      u.getReg .x7 = W (0xff2970 + stripeNext src) ∧
      u.getReg .x11 = W (0xff2970 + (dst + 1)) ∧ u.getReg .x6 = W (cnt - 1) ∧
      u.getReg .x10 = 0xff5000#64 ∧ u.getReg .x13 = 4927#64 ∧ u.getReg .x12 = s.getReg .x12 ∧
      BytesAt u 0xff2970 54928 (setB m dst (byteOf m src)) ∧
      MemEqOutside [(0xff2970, 0x1000000)] s u := by
  have hBn : 0xff2970 + 54928 ≤ MEMORY_BYTES := by decide
  have st1 := lbu_step hc 0 (w := 0x0003ce03#32) (rd := .x28) (rs := .x7) rfl rfl hp
    hBn hb hsrc h7
  obtain ⟨h1pc, h1_28, h1r, h1mem⟩ := step_frame s (rd := .x28) (W (byteOf m src)) (by decide)
  generalize (s.setReg .x28 (W (byteOf m src))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_28 h1r h1mem
  have h1pc' : s1.pc = 0x5118#64 := by rw [h1pc, hp]; rfl
  have st2 := sb_step hc 1 (w := 0x01c58023#32) (rs1 := .x11) (rs2 := .x28) rfl rfl h1pc' hBn hdst
    ((h1r _ (by decide)).trans h11) h1_28
  let s2 := (s1.setByte (W (0xff2970 + dst)) (BitVec.ofNat 8 (byteOf m src))).setPC (s1.pc + 4#64)
  have h2pc : s2.pc = 0x511c#64 := by change s1.pc + 4#64 = _; rw [h1pc']; rfl
  have h2r (q : Reg) (hne : q ≠ .x28) : s2.getReg q = s.getReg q := by
    exact Eq.trans (show s2.getReg q = s1.getReg q by cases q <;> rfl) (h1r q hne)
  have h2b : BytesAt s2 0xff2970 54928 (setB m dst (byteOf m src)) :=
    ((hb.congr h1mem).store (by decide) hdst (byteOf_lt m src)).congr
      (fun _ => MachineState.getMem_setPC)
  have h2out : MemEqOutside [(0xff2970, 0x1000000)] s s2 := by
    intro a ha
    unfold s2
    rw [MachineState.getMem_setPC, setByte_outside s1 (by decide) (by decide) hdst _ a ha, h1mem]
  have hs : CodeAt im 0x511c#64 stripeTail := by
    have ht := CodeAt.sub hc 2 6 (by decide)
    exact ht
  let u := stripeStep.res.toState s2
  have st3 : Steps im s2 6 9 u := symRun_sound stripeStep hs s2 h2pc trivial
  have hum : ∀ q, u.getMem q = s2.getMem q := SymState.memEq_of_nil rfl s2 _
  have hpred : W cnt + 18446744073709551615#64 = W (cnt - 1) :=
    W_add_neg (k := 1) hc1 (by omega) (by decide)
  refine ⟨u, (st1.trans st2).trans st3, ?_, ?_, ?_, ?_, ?_, ?_, h2r .x12 (by decide), h2b.congr hum,
    fun a ha => (hum a).trans (h2out a ha)⟩
  · simp only [u, Result.toState, SymState.toState_pc, stripeStep.res, E.eval, CmpOp.eval,
      BinOp.eval, h2r .x6 (by decide), h6, hpred]
    by_cases he : cnt = 1
    · subst cnt; decide
    · have hn : (W (cnt - 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro h
        have := W_inj (a := cnt - 1) (b := 0) (by omega) (by decide) h
        omega
      rw [if_pos hn, if_neg he]
  · change rv64_remu (s2.getReg .x7 + 9#64) (s2.getReg .x13) + s2.getReg .x10 = _
    rw [h2r .x7 (by decide), h2r .x13 (by decide), h2r .x10 (by decide), h7, h13, h10]
    exact next_address src
  · change s2.getReg .x11 + 1#64 = _
    rw [h2r .x11 (by decide), h11, ← Nat.add_assoc]
    exact (BitVec.ofNat_add (0xff2970 + dst) 1).symm
  · change s2.getReg .x6 + 18446744073709551615#64 = _
    rw [h2r .x6 (by decide), h6, hpred]
  · exact (h2r .x10 (by decide)).trans h10
  · exact (h2r .x13 (by decide)).trans h13

private theorem stripe_loop {im : Image} (hc : CodeAt im 0x5114#64 stripeCode) :
    ∀ (cnt m src dst m' : Nat) (s : MachineState), 1 ≤ cnt → cnt ≤ 4896 →
      unstripe cnt m src dst = some m' →
      s.pc = 0x5114#64 → s.getReg .x7 = W (0xff2970 + src) →
      s.getReg .x11 = W (0xff2970 + dst) → s.getReg .x6 = W cnt →
      s.getReg .x10 = 0xff5000#64 → s.getReg .x13 = 4927#64 → BytesAt s 0xff2970 54928 m →
      ∃ t, Steps im s (8 * cnt) (11 * cnt) t ∧ t.pc = 0x5134#64 ∧ t.getReg .x12 = s.getReg .x12 ∧
        BytesAt t 0xff2970 54928 m' ∧ MemEqOutside [(0xff2970, 0x1000000)] s t := by
  intro cnt
  induction cnt with
  | zero => intro m src dst m' s h; omega
  | succ k ih =>
    intro m src dst m' s hpos hk hrun hp h7 h11 h6 h10 h13 hb
    rw [unstripe] at hrun
    split at hrun
    · rename_i hcond
      obtain ⟨u, step, upc, u7, u11, u6, u10, u13, u12, ub, um⟩ :=
        stripe_iter hc hcond.1 hcond.2 hpos hk hp h7 h11 h6 h10 h13 hb
      cases k with
      | zero =>
        rw [unstripe] at hrun
        cases hrun
        exact ⟨u, step, by rw [upc, if_pos rfl], u12, ub, um⟩
      | succ k =>
        rw [if_neg (by omega)] at upc
        obtain ⟨t, rest, tp, t12, tb, tm⟩ := ih _ _ _ m' u (by omega) (by omega) hrun upc u7 u11 u6 u10 u13 ub
        exact ⟨t, Steps.of_eq (step.trans rest) (by omega) (by omega), tp, t12.trans u12, tb,
          fun q hq => (tm q hq).trans (um q hq)⟩
    · cases hrun

theorem stripe_run {im : Image} (hi : CodeAt im 0x4744#64 stripeInit)
    (hc : CodeAt im 0x5114#64 stripeCode) {m m' : Nat} (hr : unstripe 4896 m 9872 0 = some m')
    {s : MachineState} (hp : s.pc = 0x4744#64) (hb : BytesAt s 0xff2970 54928 m) :
    ∃ t, Steps im s 39177 53865 t ∧ t.pc = 0x5134#64 ∧ t.getReg .x12 = 0x1000000#64 ∧
      BytesAt t 0xff2970 54928 m' ∧ MemEqOutside [(0xff2970, 0x1000000)] s t := by
  let u := stripeStart.res.toState s
  have st : Steps im s 9 9 u := symRun_sound stripeStart hi s hp trivial
  have um : ∀ q, u.getMem q = s.getMem q := SymState.memEq_of_nil rfl s _
  obtain ⟨t, rest, pc, t12, b, tm⟩ := stripe_loop hc 4896 m 9872 0 m' u (by decide) (by decide)
    hr rfl rfl rfl rfl rfl rfl (hb.congr um)
  exact ⟨t, st.trans rest, pc, t12, b, fun q hq => (tm q hq).trans (um q)⟩

end ShrincsGolfCandidate.S2769.Machine.BootPack
