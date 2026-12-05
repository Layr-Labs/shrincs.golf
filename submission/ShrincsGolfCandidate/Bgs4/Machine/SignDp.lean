import ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers

/-! The signer's DP buffer is initially zero. Execute the shortened initializer with its
eight rows and installed capacities as concrete symbolic memory. Each row path is
checked by the kernel, and the final rows are compared to `bgsDpFast`. -/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignCodebookHelpers

set_option maxRecDepth 100000

private abbrev code := AutoLayout.SG_CODE_bgs_build_dp_compact
private abbrev body : Image := ⟨code.take 34, []⟩
private abbrev caps : Word := 0x0008070706050403#64

private def symbolicWords (words : List (Word × Word)) : SymMem :=
  words.map fun (address, value) => (⟨none, address⟩, .c value)

private def lookupWord (words : List (Word × Word)) (address : Word) : Option Word :=
  (words.find? fun pair => pair.1 == address).map Prod.snd

private theorem readSymbolicWords (s : MachineState) (words : List (Word × Word)) (a : Word) :
    memEval s (symbolicWords words) a = (lookupWord words a).getD (s.getMem a) := by
  induction words with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨b, v⟩
    by_cases h : a = b
    · simp [symbolicWords, lookupWord, memEval, Addr.eval, E.eval, h]
    · have h' : b ≠ a := Ne.symm h
      simpa [symbolicWords, lookupWord, memEval, Addr.eval, E.eval, h, h'] using ih

private theorem preserveKnownWord (s : MachineState) (words : List (Word × Word)) (a : Word)
    (h : ∀ p ∈ words, p.1 = a → p.2 = s.getMem a) :
    memEval s (symbolicWords words) a = s.getMem a := by
  induction words with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨b, v⟩
    change (if a = b then v else memEval s (symbolicWords tail) a) = s.getMem a
    by_cases he : a = b
    · rw [if_pos he]
      exact h (b, v) (by simp) he.symm
    · rw [if_neg he]
      exact ih (fun q hq => h q (by simp [hq]))

private def seedWords : List (Word × Word) :=
  (ADDR_CCAP, caps) :: (List.range 64).map (fun j => (ADDR_DP + BitVec.ofNat 64 (8 * j), 0#64))

private def seed : SymState := { SymState.init with mem := symbolicWords seedWords }

private theorem seed_toState (s : MachineState) (pc : Word)
    (hcap : s.getMem ADDR_CCAP = caps)
    (hz : ∀ j < 64, s.getMem (ADDR_DP + BitVec.ofNat 64 (8 * j)) = 0#64) :
    seed.toState s pc = s.setPC pc := by
  calc
    seed.toState s pc = SymState.init.toState s pc := by
      refine SymState.toState_congr (σ := seed) (σ' := SymState.init) rfl ?_ pc
      funext a
      apply preserveKnownWord
      rintro ⟨b,v⟩ hp hab
      simp only [seedWords, List.mem_cons, Prod.mk.injEq, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨rfl,rfl⟩ | ⟨j,hj,hp⟩
      · simp [← hab, hcap]
      · obtain ⟨hb, hv⟩ := hp
        subst b
        subst v
        rw [← hab, hz j hj]
    _ = s.setPC pc := by
      rw [← SymState.toState_setPC_base]
      exact SymState.init_toState (s.setPC pc)

shrincs_block dpEnter := pathRun {} body 0x1088#64 8 0x1000#64 seed
shrincs_block dpRow1 := pathRun {} body 0x1088#64 1437 0x1020#64 dpEnter.res.st
shrincs_block dpRow2 := pathRun {} body 0x1088#64 1337 0x1020#64 dpRow1.res.st
shrincs_block dpRow3 := pathRun {} body 0x1088#64 1337 0x1020#64 dpRow2.res.st
shrincs_block dpRow4 := pathRun {} body 0x1088#64 1226 0x1020#64 dpRow3.res.st
shrincs_block dpRow5 := pathRun {} body 0x1088#64 1104 0x1020#64 dpRow4.res.st
shrincs_block dpRow6 := pathRun {} body 0x1088#64 971 0x1020#64 dpRow5.res.st
shrincs_block dpRow7 := pathRun {} body 0x1088#64 827 0x1020#64 dpRow6.res.st

private theorem runPath {fuel : Nat} {pc : Word} {inState : SymState} {out : Result}
    (h : pathRun {} body 0x1088#64 fuel pc inState = some out) (hnil : out.st.obl = [])
    (s : MachineState) :
    Steps body (inState.toState s pc) out.steps out.cycles (out.toState s) :=
  (pathRun_sound {} body 0x1088#64 s fuel pc inState out h
    (by rw [hnil]; simp)).1

private def finalWords : List (Word × Word) :=
  dpRow7.res.st.mem.map fun (address, value) => (address.off, value.eval initialMachine)

private theorem finalMem : dpRow7.res.st.mem = symbolicWords finalWords := rfl

private theorem finalFrame :
    finalWords.all (fun (a, v) =>
      decide ((a = ADDR_CCAP ∧ v = caps) ∨ (0x1400 ≤ a.toNat ∧ a.toNat < 0x1600))) = true := by
  decide +kernel

private def dpAddress (m rem : Nat) : Word := ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)

private theorem finalTable :
    ∀ (m : Fin 8) (rem : Fin 17),
      let a := dpAddress m.val rem.val
      (lookupWord finalWords (alignToDword a)).map (fun w => (extractHalfword w (byteOffset a / 2)).toNat) =
        some ((bgsDpFast m.val).getD rem.val 0) := by
  decide +kernel

/-- The signer builds the DP table in place. The eliminated clearing loop
    is covered by the caller's zero-memory invariant. -/
theorem buildSignDp (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_bgs_build_dp)
    (hcap : s.getMem ADDR_CCAP = caps)
    (hz : ∀ j < 64, s.getMem (ADDR_DP + BitVec.ofNat 64 (8 * j)) = 0#64) :
    ∃ t, Steps signImage s 8248 8248 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      BgsDpTableAt t ∧ RegsPreserved bgsBuildDpClob s t ∧ MemEqOutside bgsBuildDpMem s t := by
  have hcode := AutoLayout.codeAt_SG_bgs_build_dp
  have hbody : CodeAt signImage AutoLayout.SG_PC_bgs_build_dp body.code := by
    simpa [body] using CodeAt.sub hcode 0 34 (by decide)
  have h1 := (runPath dpEnter rfl s).trans (runPath dpRow1 rfl s)
  have h2 := h1.trans (runPath dpRow2 rfl s)
  have h3 := h2.trans (runPath dpRow3 rfl s)
  have h4 := h3.trans (runPath dpRow4 rfl s)
  have h5 := h4.trans (runPath dpRow5 rfl s)
  have h6 := h5.trans (runPath dpRow6 rfl s)
  have h7 := h6.trans (runPath dpRow7 rfl s)
  rw [seed_toState s 0x1000#64 hcap hz] at h7
  have hs := Steps.relocate hbody rfl h7
  have hp0 : (s.setPC 0x1000#64).setPC ((s.setPC 0x1000#64).pc + (AutoLayout.SG_PC_bgs_build_dp - 0x1000#64)) = s := by
    change s.setPC (0x1000#64 + (AutoLayout.SG_PC_bgs_build_dp - 0x1000#64)) = s
    rw [show (0x1000#64 + (AutoLayout.SG_PC_bgs_build_dp - 0x1000#64)) = AutoLayout.SG_PC_bgs_build_dp by decide, ← hpc]
    cases s; rfl
  rw [hp0] at hs
  let u := dpRow7.res.st.toState s (AutoLayout.SG_PC_bgs_build_dp + BitVec.ofNat 64 (4 * 34))
  have hs' : Steps signImage s 8247 8247 u := hs
  have hret := Steps.of_ret hcode 34 rfl u rfl
  have hr : RegsPreserved bgsBuildDpClob s u := SymState.regsPreserved (st := dpRow7.res.st) rfl s _
  let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  refine ⟨t, hs'.trans hret, ?_, ?_, hr.trans (setPC_regsPreserved [] u _) (by simp) (by simp), ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [hr .x1 (by decide)]
  · intro m hm rem hrem
    simp only [t, MachineState.getHalfword, MachineState.getMem_setPC]
    have h := finalTable ⟨m, by omega⟩ ⟨rem, by unfold BGS_E at hrem; omega⟩
    change (lookupWord finalWords (alignToDword (dpAddress m rem))).map
      (fun w => (extractHalfword w (byteOffset (dpAddress m rem) / 2)).toNat) =
      some ((bgsDpFast m).getD rem 0) at h
    rw [bgsDp_eq_fast _ _ hrem]
    change (extractHalfword (u.getMem (alignToDword (dpAddress m rem))) (byteOffset (dpAddress m rem) / 2)).toNat = _
    rw [SymState.toState_getMem, finalMem, readSymbolicWords]
    cases hp : lookupWord finalWords (alignToDword (dpAddress m rem)) with
    | none => simp [hp] at h
    | some w => simpa [hp] using h
  · intro a ha
    rw [MachineState.getMem_setPC, SymState.toState_getMem, finalMem]
    apply preserveKnownWord
    intro p hp he
    have hh := of_decide_eq_true (List.all_eq_true.mp finalFrame p hp)
    rcases hh with ⟨h0,h1⟩ | hDP
    · have hEq : a = ADDR_CCAP := he.symm.trans h0
      rw [h1,hEq,hcap]
    · have hb := ha (0x1400,0x1600) (by simp [bgsBuildDpMem])
      rw [he] at hDP
      omega

end ShrincsGolfCandidate.Bgs4.Machine.SignDp
