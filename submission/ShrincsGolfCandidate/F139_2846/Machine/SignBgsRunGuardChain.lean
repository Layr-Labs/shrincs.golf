import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardSave

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardArgs
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafCall (guardSlot)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunChainCall (call_guard)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (no_stores widen_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule (walk)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer (AnswerAt)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.SignDecodeHMsgRoundHead (leafAddr)
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub (reg_mem_of_subset)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev workFrame : List (Nat × Nat) :=
  hashFrame ++ [(0xfff168, 0xfff170), (0xfff210, 0xfff240)]

abbrev guardFrame (p : Word) : List (Nat × Nat) := workFrame ++ [(p.toNat, p.toNat + 24)]

abbrev clobbers : List Reg := [.x1, .x2, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15,
  .x16, .x17, .x20, .x24, .x28, .x29, .x30, .x31]

structure Inputs (s : MachineState) (r : Fin 12) (o selected i leaf cap stop : Nat)
    (p ta : Word) (a : BitVec 256) : Prop where
  pc : s.pc = 0x2d40#64
  stack : s.getReg .x2 = treeStack
  ansReg : s.getReg .x20 = 0x1180#64
  ans : AnswerAt s a
  header : s.getReg .x25 + 4#64 = w0BgsGuard r.val o i 0
  radixDigit : s.getReg .x10 = digitWord (a.extractLsb' 128 64) (a.extractLsb' 192 64)
  stop : s.getReg .x24 = BitVec.ofNat 64 stop
  cap : s.getReg .x23 = BitVec.ofNat 64 cap
  pos : s.getMem digest = ta
  digestMem : s.getMem 0xfff1e8#64 = digest
  mask : s.getMem 0xfff1d0#64 = 0x00ffffffffffffff#64
  owner : s.getMem 0xfff1f0#64 = BitVec.ofNat 64 o
  selectedOwner : s.getMem 0xfff1e0#64 = BitVec.ofNat 64 selected
  leafReg : s.getReg .x19 = BitVec.ofNat 64 i
  leafBase : s.getMem 0xfff1b8#64 = digest + BitVec.ofNat 64 r.val
  leafByte : s.getByte (leafAddr r.val) = BitVec.ofNat 8 leaf
  save : s.getMem 0xfff1b0#64 = p

structure Post (s t : MachineState) (p : Word) (tracked : Prop) (mid last : NodeC) : Prop where
  pc : t.pc = 0x2e24#64
  sp : t.getReg .x2 = treeStack
  answer : t.getReg .x20 = 0x1180#64
  radix : t.getReg .x9 = 139#64
  digestReg : t.getReg .x24 = digest
  g0 : t.getReg .x14 = (chainSlot last).1
  g1 : t.getReg .x13 = (chainSlot last).2.1
  g2 : t.getReg .x12 = (chainSlot last).2.2
  saved : tracked → SlotAt t p mid
  regs : RegsPreserved clobbers s t
  mem : MemEqOutside (guardFrame p) s t
  untouched : ¬ tracked → MemEqOutside workFrame s t

theorem run (s : MachineState) (r : Fin 12) (o selected i leaf cap stop : Nat)
    (p ta : Word) (a : BitVec 256)
    (ho : o < 256) (hos : selected < 256) (hi : i < 16) (hl : leaf < 16)
    (hp : SlotValid p) (hplo : 0x2000 ≤ p.toNat) (hphi : p.toNat + 24 ≤ 0x24b8)
    (hstop : stop ≤ cap) (hcap : cap ≤ 12)
    (h : Inputs s r o selected i leaf cap stop p ta a) :
    SimRun signImage s (walk (fun k g => reqBgsGuard r.val o i k ta g) (loNodeC a) cap stop) 950
      (fun t x c => Post s t p (o = selected ∧ i = leaf) x.1 x.2 ∧
        c.blocks = cap ∧ c.calls = cap ∧ c.cycles ≤ 116 + 173 * cap) := by
  let base := w0BgsGuard r.val o i 0
  let u := first.res.toState s
  obtain ⟨hs₁, huPc, huRa, huBase, huAns, huArgs, huReg, huMem⟩ :=
    first_call s a base ta stop h.pc h.stack h.ansReg h.ans h.header
      h.radixDigit h.stop h.digestMem h.pos h.mask
  have h₁ := call_guard u guardInput guardSlot ta r.val o i 0 stop (loNodeC a)
    (by unfold SlotValid; decide) (by unfold SlotValid; decide) (by decide) (Nat.zero_le _) (by omega) huPc huArgs
  have narrowCall {x y : MachineState}
      (hm : MemEqOutside (SignBgsRunChainCall.frame guardInput guardSlot) x y) :
      MemEqOutside workFrame x y := by
    apply widen_frame hm
    intro rg hrg
    simp only [SignBgsRunChainCall.frame, SignBgsRunChainSetup.frame,
      SignChainLoop.workRanges, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact ⟨(0x1000, 0x1040), by simp [guardFrame, workFrame, hashFrame], by decide, by decide⟩
      | exact ⟨(0x1180, 0x11a0), by simp [guardFrame, workFrame, hashFrame], by decide, by decide⟩
      | exact ⟨(0xfff168, 0xfff170), by simp [guardFrame, workFrame, hashFrame], by decide, by decide⟩
      | exact ⟨(0xfff210, 0xfff240), by simp [guardFrame, workFrame, hashFrame], by decide, by decide⟩
  have narrowInput {x y : MachineState} (hm : MemEqOutside inputFrame x y) :
      MemEqOutside workFrame x y := by
    apply widen_frame hm
    intro rg hrg
    simp only [inputFrame, List.mem_singleton] at hrg
    subst rg
    exact ⟨(0xfff210, 0xfff240), by simp [guardFrame, workFrame, hashFrame], by decide, by decide⟩
  have widenWork {x y : MachineState} (hm : MemEqOutside workFrame x y) :
      MemEqOutside (guardFrame p) x y := hm.mono fun _ h a ha => h a (List.mem_append_left _ ha)
  have outside (b : Word) (hb : b.toNat < 0x1000 ∨ 0x24b8 ≤ b.toNat ∧ b.toNat < 0xfff168 ∨
      0xfff170 ≤ b.toNat ∧ b.toNat < 0xfff210 ∨ 0xfff240 ≤ b.toNat) :
      ∀ rg ∈ guardFrame p, b.toNat < rg.1 ∨ rg.2 ≤ b.toNat := by
    intro rg hrg
    simp only [guardFrame, workFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hrg
    rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega
  have h₁' : SimRun signImage s
      (VerifyBgsRound.chain (fun k x => reqBgsGuard r.val o i k ta x) 0 (loNodeC a) stop) 470
      (fun v mid c => v.pc = 0x2d98#64 ∧ v.getReg .x2 = treeStack ∧
        v.getReg .x9 = base ∧ v.getReg .x20 = 0x1180#64 ∧
        v.getReg .x23 = BitVec.ofNat 64 cap ∧ v.getReg .x24 = BitVec.ofNat 64 stop ∧
        SlotAt v guardSlot mid ∧ RegsPreserved clobbers s v ∧ MemEqOutside (guardFrame p) s v ∧
        MemEqOutside workFrame s v ∧
        c.blocks = stop ∧ c.calls = stop ∧ c.cycles ≤ 53 + 173 * stop) := by
    refine (SimRun.steps_then hs₁ h₁).conseq (by omega) ?_
    rintro v mid c ⟨c₁, ⟨hv, hb, ha, hc⟩, _, rfl⟩ _
    refine ⟨hv.pc.trans (by rw [huRa]; decide), (hv.regs .x2 (by decide)).trans huArgs.stack,
      (hv.regs .x9 (by decide)).trans huBase, (hv.regs .x20 (by decide)).trans huAns,
      (hv.regs .x23 (by decide)).trans ((huReg .x23 (by decide)).trans h.cap),
      (hv.regs .x24 (by decide)).trans ((huReg .x24 (by decide)).trans h.stop),
      hv.slot, huReg.trans hv.regs (fun _ x => reg_mem_of_subset (by decide) x)
        (fun _ x => reg_mem_of_subset (by decide) x),
      widenWork ((narrowInput huMem).trans (narrowCall hv.mem)),
      (narrowInput huMem).trans (narrowCall hv.mem), ?_, ?_, ?_⟩
    · simpa only [ExecCost.add, Nat.zero_add, Nat.sub_zero] using hb
    · simpa only [ExecCost.add, Nat.zero_add, Nat.sub_zero] using ha
    · simp only [ExecCost.add, Nat.sub_zero] at hc ⊢
      omega
  let req := fun k g => reqBgsGuard r.val o i k ta g
  let next := fun mid => VerifyBgsRound.chain req stop mid (cap - stop) >>=
    fun last => pure (mid, last)
  change SimRun signImage s (VerifyBgsRound.chain req 0 (loNodeC a) stop >>= next) 950 _
  refine SimRun.conseq
    (SimRun.bind (m₁ := 470) (m₂ := 480) (ideal₂ := next)
      (P₂ := fun _ mid _ t x c₂ => Post s t p (o = selected ∧ i = leaf) mid x.2 ∧
        c₂.blocks = cap - stop ∧ c₂.calls = cap - stop ∧ c₂.cycles ≤ 63 + 173 * (cap - stop) ∧ x.1 = mid)
      h₁' ?_) le_rfl ?_
  · rintro v mid c ⟨hvPc, hvSp, hvBase, hvAns, hvCap, hvStop, hvSlot, hvReg, hvMem, hvWork, _, _, _⟩ _
    have hb (x : Word) (hx : x = 0xfff1f0#64 ∨ x = 0xfff1e0#64 ∨ x = 0xfff1b8#64 ∨
        x = 0xfff1b0#64 ∨ x = 0xfff1e8#64 ∨ x = digest) :
        v.getMem x = s.getMem x := by
      apply hvMem x
      apply outside
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hLeafByte : v.getByte (leafAddr r.val) = BitVec.ofNat 8 leaf := by
      have hbyte := h.leafByte
      unfold MachineState.getByte at hbyte ⊢
      rw [hvMem _ (outside _ (by fin_cases r <;> decide))]
      exact hbyte
    obtain ⟨w, k, hk, hkle, hwPc, hwSp, hw0, hw1, hw2, hwReg, hwSave⟩ :=
      SignBgsRunGuardSave.save_prefix v r o selected i leaf p mid ho hos hi hl hvPc hvSp hvSlot hp
        ((hb _ (by simp)).trans h.owner) ((hb _ (by simp)).trans h.selectedOwner)
        ((hvReg .x19 (by decide)).trans h.leafReg) ((hb _ (by simp)).trans h.leafBase)
        hLeafByte ((hb _ (by simp)).trans h.save)
    have hwMem : MemEqOutside (guardFrame p) v w := by
      by_cases ht : o = selected ∧ i = leaf
      · rw [if_pos ht] at hwSave
        exact widen_frame hwSave.2 (by
          intro rg hrg
          simp only [List.mem_singleton] at hrg
          subst rg
          exact ⟨_, by simp [guardFrame, workFrame, hashFrame], le_rfl, le_rfl⟩)
      · rw [if_neg ht] at hwSave
        exact no_stores hwSave _
    have hwSaved (ht : o = selected ∧ i = leaf) : SlotAt w p mid := by
      rw [if_pos ht] at hwSave
      exact hwSave.1
    have hsw := hvMem.trans hwMem
    let x := second.res.toState w
    obtain ⟨hx, hxPc, hxRa, hxDigest, hxArgs, hxReg, hxMem⟩ :=
      second_call w mid base ta stop cap hwPc hwSp
        ((hwReg .x9 (by decide)).trans hvBase) ((hwReg .x24 (by decide)).trans hvStop)
        ((hwReg .x23 (by decide)).trans hvCap) hw0 hw1 hw2
        ((hsw _ (outside _ (by decide))).trans h.digestMem)
        ((hsw _ (outside _ (by decide))).trans h.pos)
    have h₂ := call_guard x guardInput guardSlot ta r.val o i stop cap mid
      (by unfold SlotValid; decide) (by unfold SlotValid; decide) (by decide) hstop hcap hxPc hxArgs
    have h₂' := (SimRun.steps_then (hk.trans hx) h₂).then_steps_var (M := 5) (Q := fun t last c₂ =>
      Post s t p (o = selected ∧ i = leaf) mid last ∧ c₂.blocks = cap - stop ∧
        c₂.calls = cap - stop ∧ c₂.cycles ≤ 63 + 173 * (cap - stop)) (by
      rintro y last c₂ ⟨c', ⟨hy, hb₂, ha₂, hc₂⟩, _, rfl⟩ _
      have hyPc : y.pc = 0x2e04#64 := hy.pc.trans (by rw [hxRa]; decide)
      obtain ⟨hz, hzPc, hzSp, hzRadix, hz0, hz1, hz2, hzReg, hzMem⟩ :=
        finish_guard y last hyPc ((hy.regs .x2 (by decide)).trans hxArgs.stack) hy.slot
      have hwy := (narrowInput hxMem).trans (narrowCall hy.mem)
      have hsave (ht : o = selected ∧ i = leaf) : SlotAt (finish.res.toState y) p mid := by
        have hn := SignBgsRunMem.slot_frame hp (hwSaved ht) hwy (by
          intro rg hrg
          simp only [guardFrame, workFrame, hashFrame, List.cons_append, List.nil_append, List.mem_cons,
            List.not_mem_nil, or_false] at hrg
          rcases hrg with rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega)
        exact ⟨(hzMem _).trans hn.1, (hzMem _).trans hn.2.1, (hzMem _).trans hn.2.2⟩
      refine ⟨5, 5, _, le_rfl, hz, ⟨hzPc, hzSp, ?_, hzRadix, ?_, hz0, hz1, hz2, hsave, ?_,
        (hsw.trans (widenWork hwy)).trans (no_stores hzMem _), ?_⟩, ?_, ?_, ?_⟩
      · rw [hzReg .x20 (by decide), hy.regs .x20 (by decide), hxReg .x20 (by decide),
          hwReg .x20 (by decide), hvAns]
      · rw [hzReg .x24 (by decide), hy.regs .x24 (by decide), hxDigest]
      · intro rg hr
        rw [hzReg rg (fun hm => hr (reg_mem_of_subset (by decide) hm)),
          hy.regs rg (fun hm => hr (reg_mem_of_subset (by decide) hm)),
          hxReg rg (fun hm => hr (reg_mem_of_subset (by decide) hm)),
          hwReg rg (fun hm => hr (reg_mem_of_subset (by decide) hm)), hvReg rg hr]
      · intro ht
        rw [if_neg ht] at hwSave
        exact (hvWork.trans (no_stores hwSave _)).trans
          (hwy.trans (no_stores hzMem _))
      · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using hb₂
      · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using ha₂
      · simp only [ExecCost.add]
        omega)
    change SimRun signImage v
      (VerifyBgsRound.chain (fun k g => reqBgsGuard r.val o i k ta g) stop mid (cap - stop) >>=
        pure ∘ fun last => (mid, last)) _ _
    rw [← map_eq_bind_pure_comp]
    exact (h₂'.map (fun last => (mid, last))).conseq (by omega) (by
      rintro t pair c₂ ⟨last, hpost, rfl⟩ _
      exact ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, rfl⟩)
  · rintro t x c ⟨v, mid, c₁, c₂, hv, _, ht, _, rfl⟩ _
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hb₁, ha₁, hc₁⟩ := hv
    obtain ⟨ht, hb₂, ha₂, hc₂, mids⟩ := ht
    rw [mids]
    refine ⟨ht, ?_, ?_, ?_⟩ <;> simp only [ExecCost.add] <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunGuardChain
