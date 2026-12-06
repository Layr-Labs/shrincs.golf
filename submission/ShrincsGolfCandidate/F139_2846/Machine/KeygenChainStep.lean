import ShrincsGolfCandidate.F139_2846.Machine.Base
import ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

def SlotAt (s : MachineState) (p : Word) (n : NodeC) : Prop :=
  s.getMem p = (chainSlot n).1 ∧
  s.getMem (p + 8#64) = (chainSlot n).2.1 ∧
  s.getMem (p + 16#64) = (chainSlot n).2.2

def SlotValid (p : Word) : Prop :=
  0x1320 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 24 ≤ MEMORY_BYTES

private theorem slotWord_valid {p : Word} (hp : SlotValid p) (j : Fin 3) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have ⟨_, ha, hr⟩ := hp
  have hj := j.isLt
  apply accessValid_of_nat
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold MEMORY_BYTES at *
    omega
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

private theorem slotWord_ne_query {p : Word} (hp : SlotValid p) (off : Fin 3) :
    p + BitVec.ofNat 64 (8 * off.val) ≠ requestAddress := by
  have ⟨hl, _, hr⟩ := hp
  have hj := off.isLt
  intro he
  have h := congrArg BitVec.toNat he
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, requestAddress] at h
  change _ = 4096 at h
  unfold MEMORY_BYTES at hr
  omega

def QueryPadded (s : MachineState) : Prop :=
  s.getMem 0x1008#64 = 0 ∧ s.getMem 0x1020#64 = 0 ∧
  s.getMem 0x1028#64 = 0 ∧ s.getMem 0x1030#64 = 0 ∧ s.getMem 0x1038#64 = 0

private theorem queryHeader (lf ch st : Nat) (n : NodeC) :
    (chainSlot n).2.2 <<< 60 ||| w0WotsStep 3 lf ch st =
      chainHeader (w0WotsStep 3 lf ch st) (nodeCBit120 n) 0 := by
  rw [BitVec.or_comm]
  have hn := nodeCBit120_lt n
  have hf := Nat.mod_lt lf (by decide : 0 < 4096)
  have hc := Nat.mod_lt ch (by decide : 0 < 256)
  have hs := Nat.mod_lt st (by decide : 0 < 256)
  unfold chainSlot chainHeader w0WotsStep
  dsimp only
  rw [bv_or_shift_eq_add (k := 60) (by omega) (by decide) (by omega)]
  congr 1
  simp only [BitVec.toNat_ofNat, Nat.mul_zero, Nat.add_zero]
  omega

shrincs_block queryBlock := symRun { noAlias := true } keygen_block_1464 0x1464#64 11

/-- Simulate one chain request. The padding words are installed by the chain
    prologue and persist across iterations. -/
theorem hash_step (s : MachineState) (p : Word) (n : NodeC) (lf ch st : Nat)
    (hpc : s.pc = 0x1464#64) (hp : SlotValid p) (hn : SlotAt s p n)
    (hpad : QueryPadded s) (hPtr : s.getReg .x14 = p)
    (hReq : s.getReg .x17 = requestAddress) (hDst : s.getReg .x12 = answerAddress)
    (hHeader : s.getReg .x13 = w0WotsStep 3 lf ch st)
    (hBit : s.getReg .x10 = (chainSlot n).2.2) :
    SimRun keygenImage s (qQuery (reqWotsStep 3 lf ch st 0 n)) 11
      (fun t a c =>
        t.pc = 0x1490#64 ∧
        t.getMem answerAddress = a.extractLsb' 0 64 ∧
        t.getMem (answerAddress + 8#64) = a.extractLsb' 64 64 ∧
        t.getMem (answerAddress + 16#64) = a.extractLsb' 128 64 ∧
        t.getMem (answerAddress + 24#64) = a.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11] s t ∧ QueryPadded t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧
        c = ⟨11, 140, 1, 1⟩) := by
  let u := queryBlock.res.toState s
  have hv0 : accessValid p 8 = true := by simpa using slotWord_valid hp 0
  have hv1 : accessValid (p + 8#64) 8 = true := slotWord_valid hp 1
  have hne0 : p ≠ requestAddress := by simpa using slotWord_ne_query hp 0
  have hne1 : p + 8#64 ≠ requestAddress := slotWord_ne_query hp 1
  have hne2 : p + 8#64 ≠ requestAddress + 16#64 := by
    have ⟨hl, _, hr⟩ := hp
    intro he
    have h := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, requestAddress] at h
    unfold MEMORY_BYTES at hr
    omega
  have ho : queryBlock.res.obligs s := by
    simp (config := {decide := true}) [Result.obligs, queryBlock.res, Oblig.all,
      Oblig.holds, Addr.eval, E.eval, hPtr, hReq, hv0, hv1, hne0, hne1, hne2]
  have hs := symRun_sound queryBlock codeAt_keygen_block_1464 s hpc ho
  change Steps keygenImage s 10 10 u at hs
  have hf := symRun_ecall queryBlock codeAt_keygen_block_1464 s ho rfl
  have hu0 : u.getReg .x10 = requestAddress := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerAddress := hDst
  have hs0 : u.getReg .x5 = 0 := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = reqWotsStep 3 lf ch st 0 n := by
    obtain ⟨h0, h1, _⟩ := hn
    obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hpad
    unfold reqWotsStep
    apply hashInput_eq_qBlock1 u requestAddress hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hPtr, hReq, hHeader, hBit, h0, h1, hp0, hp1, hp2, hp3, hp4,
        requestAddress, queryHeader] <;> rfl
  have hframe : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [queryBlock.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl <;>
      (simp [Addr.eval, E.eval, hReq, requestAddress]; intro he; simpa [he] using hout)
  refine (SimRun.steps_then hs (SimRun.of_hash hf hs0 hv hq)).conseq le_rfl ?_
  rintro t a c ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  obtain ⟨ha0, ha1, ha2, ha3⟩ := writeHash_getMem_words u a
  have hw (w : Word) (h0 : w ≠ 0x1180#64) (h1 : w ≠ 0x1188#64)
      (h2 : w ≠ 0x1190#64) (h3 : w ≠ 0x1198#64) : (writeHash u a).getMem w = u.getMem w := by
    apply writeHash_getMem_ne
    · simpa only [hu2] using h0
    · rw [hu2, show answerAddress + 8#64 = 0x1188#64 from rfl]
      exact h1
    · rw [hu2, show answerAddress + 16#64 = 0x1190#64 from rfl]
      exact h2
    · rw [hu2, show answerAddress + 24#64 = 0x1198#64 from rfl]
      exact h3
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa only [hu2] using ha0
  · simpa only [hu2] using ha1
  · simpa only [hu2] using ha2
  · simpa only [hu2] using ha3
  · intro r hr
    rw [writeHash_getReg]
    exact Base.SymState.regsPreserved (st := queryBlock.res.st) rfl s _ r hr
  · obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := hpad
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      rw [hw _ (by decide) (by decide) (by decide) (by decide)] <;>
      simp (config := {decide := true}) [u, queryBlock.res, memEval, Addr.eval, E.eval,
        hReq, requestAddress, hp0, hp1, hp2, hp3, hp4]
  · intro w hwOut
    have hout := hwOut (0x1180, 0x11a0) (by simp)
    rw [hw w (by intro h; simpa [h] using hout) (by intro h; simpa [h] using hout)
      (by intro h; simpa [h] using hout) (by intro h; simpa [h] using hout)]
    exact hframe w (fun rng hr => hwOut rng (List.mem_cons.mpr (.inl (List.mem_singleton.mp hr))))

end ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
