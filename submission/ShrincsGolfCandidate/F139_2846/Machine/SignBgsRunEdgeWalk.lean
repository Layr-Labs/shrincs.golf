import ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeTail

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeWalk

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEntry (treeStack digest)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLeafStore (nodeSlot nodeSlot_valid)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeFirst (Hits stop Cursor Digit)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunMem (widen_frame slot_frame)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule (walk)
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunQueries (hashFrame)
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

abbrev scratch : List (Nat × Nat) :=
  hashFrame ++ [(0xfff168, 0xfff170), (0xfff1f8, 0xfff240)]

abbrev frame (i : Nat) (p : Word) (hit : Prop) [Decidable hit] : List (Nat × Nat) :=
  scratch ++ SignBgsRunEdgeTail.storeFrame i ++ if hit then [(p.toNat, p.toNat + 24)] else []

private theorem first_frame {s t : MachineState}
    (h : MemEqOutside SignBgsRunEdgeFirst.callFrame s t) : MemEqOutside scratch s t :=
  widen_frame h (by
    simp only [SignBgsRunEdgeFirst.callFrame, List.mem_singleton, forall_eq]
    exact ⟨(0xfff1f8, 0xfff240), by simp [scratch, hashFrame], by decide, by decide⟩)

private theorem second_frame {s t : MachineState}
    (h : MemEqOutside SignBgsRunEdgeTail.callFrame s t) : MemEqOutside scratch s t :=
  widen_frame h (by
    simp only [SignBgsRunEdgeTail.callFrame, List.mem_singleton, forall_eq]
    exact ⟨(0xfff1f8, 0xfff240), by simp [scratch, hashFrame], by decide, by decide⟩)

private theorem chain_frame {s t : MachineState} {p q : Word}
    (hp : p = SignBgsRunEdgeFirst.input ∧ q = SignBgsRunEdgeFirst.output ∨
      p = SignBgsRunEdgeTail.input ∧ q = SignBgsRunEdgeTail.output)
    (h : MemEqOutside (SignBgsRunChainCall.frame p q) s t) : MemEqOutside scratch s t := by
  apply widen_frame h
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    intro a ha <;>
    simp only [SignBgsRunChainCall.frame, SignBgsRunChainSetup.frame,
      SignChainLoop.workRanges, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨(0x1000, 0x1040), by simp [scratch, hashFrame], by decide, by decide⟩
    | exact ⟨(0x1180, 0x11a0), by simp [scratch, hashFrame], by decide, by decide⟩
    | exact ⟨(0xfff168, 0xfff170), by simp [scratch, hashFrame], by decide, by decide⟩
    | exact ⟨(0xfff1f8, 0xfff240), by simp [scratch, hashFrame], by decide, by decide⟩

private theorem slot_nat (i : Nat) (hi : i < 16) :
    (nodeSlot i).toNat = 0xfff258 + 24 * i := by
  exact bv_ofNat_toNat_of_lt (by omega)

private theorem widen_scratch {s t : MachineState} {i : Nat} {p : Word} {hit : Prop} [Decidable hit]
    (h : MemEqOutside scratch s t) : MemEqOutside (frame i p hit) s t :=
  h.mono fun _ ha a hm => ha a (List.mem_append_left _ (List.mem_append_left _ hm))

private theorem outside {p a : Word} {i : Nat} {hit : Prop} [Decidable hit]
    (hi : i < 16) (hp : 0x2000 ≤ p.toNat) (hq : p.toNat + 24 ≤ 0x24b8)
    (ha : a.toNat < 0x1000 ∨
      0x24b8 ≤ a.toNat ∧ a.toNat < 0xfff168 ∨
      0xfff170 ≤ a.toNat ∧ a.toNat < 0xfff1f8 ∨
      0xfff3d8 ≤ a.toNat) :
    ∀ rg ∈ frame i p hit, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat := by
  intro rg hrg
  simp only [frame, scratch, hashFrame, SignBgsRunEdgeTail.storeFrame, List.cons_append,
    List.nil_append, List.mem_cons, slot_nat i hi] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl | hr
  all_goals try (simp only [Prod.fst, Prod.snd]; omega)
  split at hr
  · rw [List.mem_singleton] at hr
    subst rg
    simp only [Prod.fst, Prod.snd]
    omega
  · exact (List.not_mem_nil hr).elim

private theorem keep_saved {s t : MachineState} {x : NodeC} {p : Word} {i : Nat}
    (hi : i < 16) (hp : SlotValid p) (hlo : 0x2000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x24b8)
    (hx : SlotAt s p x) (hm : MemEqOutside (scratch ++ SignBgsRunEdgeTail.storeFrame i) s t) :
    SlotAt t p x := by
  apply slot_frame hp hx hm
  intro rg hrg
  simp only [scratch, hashFrame, SignBgsRunEdgeTail.storeFrame, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, slot_nat i hi] at hrg
  rcases hrg with rfl | rfl | rfl | rfl | rfl <;> simp only [Prod.fst, Prod.snd] <;> omega

abbrev clobbers : List Reg := SignBgsRunEdgeFirst.callClobbers ++ SignChainEnter.callerClobbers ++
  SignBgsRunEdgeTail.saveClobbers ++ SignBgsRunEdgeTail.callClobbers ++ SignBgsRunEdgeTail.storeClobbers

structure Post (s t : MachineState) (r o selected d i target cap count : Nat)
    (p ta : Word) (x : NodeC × NodeC) (c : ExecCost) : Prop where
  cursor : Cursor t r o d (i + 1) target cap count p ta
  node : SlotAt t (nodeSlot i) x.2
  saved : Hits o selected i target → SlotAt t p x.1
  mem : MemEqOutside (frame i p (Hits o selected i target)) s t
  regs : RegsPreserved clobbers s t
  blocks : c.blocks = cap
  calls : c.calls = cap
  cycles : c.cycles ≤ 124 + 173 * cap

theorem run (s : MachineState) (r o selected d i target cap count digit : Nat)
    (p ta addr : Word) (x : NodeC)
    (hr : r < 12) (ho : o < 256) (hos : selected < 256) (hd : d < 4)
    (hi : i < count) (hn : count ≤ 16) (ht : target < 16) (hc : cap ≤ 12)
    (hDigit : digit ≤ cap) (ha : accessValid addr 1 = true)
    (hp : SlotValid p) (hlo : 0x2000 ≤ p.toNat) (hhi : p.toNat + 24 ≤ 0x24b8)
    (hs : Cursor s r o d i target cap count p ta) (hz : Digit s o selected digit addr)
    (hptr : s.getMem SignBgsRunEdgeTail.digestPtr = digest) (hx : SlotAt s (nodeSlot i) x) :
    SimRun signImage s (walk (fun k g => reqBgsEdge r o d i k ta g) x cap
      (stop o selected i target cap digit)) 540
      (fun t xs c => Post s t r o selected d i target cap count p ta xs c) := by
  let len := stop o selected i target cap digit
  let req := fun k g => reqBgsEdge r o d i k ta g
  let hit := Hits o selected i target
  have hlen : len ≤ cap := Nat.sub_le ..
  have hi' : i < 16 := by omega
  obtain ⟨u, n, hsu, hn', huPc, huRa, hu23, hu24, hu22, huArg, huReg, huMem⟩ :=
    SignBgsRunEdgeFirst.first_call s r o selected d i target cap count digit p ta addr x
      hr ho hos hd hi' ht hi hDigit hc ha hs hz hx
  have h₁ := SignBgsRunChainCall.call_edge u _ _ ta r o d i 0 len x
    (by unfold SlotValid MEMORY_BYTES; decide) (by unfold SlotValid MEMORY_BYTES; decide) (by decide) (Nat.zero_le _) (by omega) huPc huArg
  let next := fun mid => VerifyBgsRound.chain req len mid (cap - len) >>= fun last => pure (mid, last)
  change SimRun signImage s (VerifyBgsRound.chain req 0 x (len - 0) >>= next) 540 _
  -- Retain the exact bound of each chain so the two bounds add to 35 * cap.
  refine (SimRun.bind (ideal₂ := next) (m₁ := n + (28 + 35 * (len - 0)))
    (m₂ := 62 + 35 * (cap - len))
    (P₂ := fun _ mid _ t xs c => xs.1 = mid ∧ Cursor t r o d (i + 1) target cap count p ta ∧
      SlotAt t (nodeSlot i) xs.2 ∧ (hit → SlotAt t p mid) ∧ MemEqOutside (frame i p hit) s t ∧
      RegsPreserved clobbers s t ∧ c.blocks = cap - len ∧ c.calls = cap - len ∧
      c.cycles ≤ 65 + 173 * (cap - len))
    (SimRun.steps_then hsu h₁) ?_).conseq (by omega) ?_
  · rintro v mid c ⟨c₁, ⟨hv, _, _, _⟩, _, rfl⟩ _
    have hvReg (g : Reg) (hg : g ∉ SignChainEnter.callerClobbers) : v.getReg g = u.getReg g :=
      hv.regs g hg
    have hvMem := (first_frame huMem).trans (chain_frame (.inl ⟨rfl, rfl⟩) hv.mem)
    have hvPc : v.pc = 0x2fdc#64 := hv.pc.trans (by rw [huRa]; decide)
    obtain ⟨w, k, hvw, hk, hwPc, hwSlot, hwReg, hwMem⟩ :=
      SignBgsRunEdgeTail.save_prefix v p mid hit hp hvPc
        ((hvReg .x2 (by decide)).trans huArg.stack) ((hvReg .x24 (by decide)).trans hu24)
        ((hvReg .x19 (by decide)).trans ((huReg .x19 (by decide)).trans hs.saved)) hv.slot
    have hsw : MemEqOutside (frame i p hit) s w := by
      apply (widen_scratch hvMem).trans
      exact hwMem.mono fun _ ha a hm => ha a (List.mem_append_right _ hm)
    have hmem (a : Word) (ha : ∀ rg ∈ frame i p hit, a.toNat < rg.1 ∨ rg.2 ≤ a.toNat) :=
      hsw a ha
    let y := SignBgsRunEdgeTail.call.res.toState w
    have hmSlot : SlotAt w SignBgsRunEdgeTail.incoming mid :=
      slot_frame (by unfold SlotValid MEMORY_BYTES; decide) hv.slot hwMem (by
        intro rg hrg
        by_cases hh : hit
        · simp only [if_pos hh, List.mem_singleton] at hrg
          subst rg
          exact .inr (by change p.toNat + 24 ≤ 0xfff228; omega)
        · simp [hh] at hrg)
    obtain ⟨hwy, hyPc, hyRa, hy24, hyArg, hyReg, hyMem⟩ :=
      SignBgsRunEdgeTail.second_call w r o d i len cap ta mid hwPc
        ((hwReg .x2 (by decide)).trans ((hvReg .x2 (by decide)).trans huArg.stack))
        ((hwReg .x23 (by decide)).trans ((hvReg .x23 (by decide)).trans hu23))
        ((hwReg .x22 (by decide)).trans ((hvReg .x22 (by decide)).trans hu22))
        ((hwReg .x21 (by decide)).trans ((hvReg .x21 (by decide)).trans
          ((huReg .x21 (by decide)).trans hs.capReg)))
        ((hmem _ (outside hi' hlo hhi (by decide))).trans hptr)
        ((hmem _ (outside hi' hlo hhi (by decide))).trans hs.pos) hmSlot
    have h₂ := SignBgsRunChainCall.call_edge y _ _ ta r o d i len cap mid
      (by unfold SlotValid MEMORY_BYTES; decide) (by unfold SlotValid MEMORY_BYTES; decide) (by decide) hlen hc hyPc hyArg
    have hr₂ := (SimRun.steps_then (hvw.trans hwy) h₂).then_steps_var (M := 11)
      (Q := fun t last c => Cursor t r o d (i + 1) target cap count p ta ∧
        SlotAt t (nodeSlot i) last ∧ (hit → SlotAt t p mid) ∧ MemEqOutside (frame i p hit) s t ∧
        RegsPreserved clobbers s t ∧ c.blocks = cap - len ∧ c.calls = cap - len ∧
        c.cycles ≤ 65 + 173 * (cap - len)) (by
      rintro z last c₂ ⟨c', ⟨hz', hb, ha', hcy⟩, _, rfl⟩ _
      have hreg (g : Reg) (h₁ : g ∉ SignBgsRunEdgeFirst.callClobbers)
          (h₂ : g ∉ SignChainEnter.callerClobbers) (h₃ : g ∉ SignBgsRunEdgeTail.saveClobbers)
          (h₄ : g ∉ SignBgsRunEdgeTail.callClobbers) : z.getReg g = s.getReg g := by
        rw [hz'.regs g h₂, hyReg g h₄, hwReg g h₃, hvReg g h₂, huReg g h₁]
      obtain ⟨hzt, htPc, htSp, ht25, ht26, ht27, htSlot, htReg, htMem⟩ :=
        SignBgsRunEdgeTail.finish z i count last hi hn (hz'.pc.trans (by rw [hyRa]; decide))
          ((hz'.regs .x2 (by decide)).trans hyArg.stack)
          ((hreg .x18 (by decide) (by decide) (by decide) (by decide)).trans hs.boundary)
          ((hreg .x25 (by decide) (by decide) (by decide) (by decide)).trans hs.counter)
          ((hreg .x26 (by decide) (by decide) (by decide) (by decide)).trans hs.node)
          ((hreg .x27 (by decide) (by decide) (by decide) (by decide)).trans hs.offset) hz'.slot
      let t := SignBgsRunEdgeTail.store.res.toState z
      have hwt := ((second_frame hyMem).trans (chain_frame (.inr ⟨rfl, rfl⟩) hz'.mem)).append htMem
      have hst := hsw.trans (hwt.mono fun _ ha a hm => ha a (List.mem_append_left _ hm))
      have hkeep (g : Reg) (h₁ : g ∉ SignBgsRunEdgeFirst.callClobbers)
          (h₂ : g ∉ SignChainEnter.callerClobbers) (h₃ : g ∉ SignBgsRunEdgeTail.saveClobbers)
          (h₄ : g ∉ SignBgsRunEdgeTail.callClobbers)
          (h₅ : g ∉ SignBgsRunEdgeTail.storeClobbers) : t.getReg g = s.getReg g :=
        (htReg g h₅).trans (hreg g h₁ h₂ h₃ h₄)
      refine ⟨11, 11, t, le_rfl, hzt, ⟨htPc, htSp, ht25, ht26, ht27, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, (hst _ (outside hi' hlo hhi (by decide))).trans hs.pos⟩, htSlot,
        fun hh => keep_saved hi' hp hlo hhi (hwSlot hh) hwt, hst, ?_, ?_, ?_, ?_⟩
      · exact (hkeep .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.targetReg
      · exact (hkeep .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.header
      · exact (hkeep .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.boundary
      · exact (hkeep .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.saved
      · exact (hkeep .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.answer
      · exact (hkeep .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hs.capReg
      · exact (htReg .x24 (by decide)).trans ((hz'.regs .x24 (by decide)).trans hy24)
      · intro g hg
        apply hkeep g <;> intro hh <;> apply hg <;>
          simp only [clobbers, List.mem_append] at * <;> tauto
      · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using hb
      · simpa only [ExecCost.add, Nat.zero_add, Nat.add_zero] using ha'
      · simp only [ExecCost.add]
        omega)
    change SimRun signImage v (_ >>= pure ∘ fun last => (mid, last)) _ _
    rw [← map_eq_bind_pure_comp]
    refine (hr₂.map (fun last => (mid, last))).conseq (by omega) ?_
    rintro t _ c₂ ⟨last, hpost, rfl⟩ _
    exact ⟨rfl, hpost⟩
  · rintro t xs c ⟨v, mid, _, c₂, ⟨c₁, ⟨_, hb₁, ha₁, hcy₁⟩, _, rfl⟩, _,
      ⟨he, hcur, hnode, hsave, hm, hregs, hb₂, ha₂, hcy₂⟩, _, rfl⟩ _
    refine ⟨hcur, hnode, he.symm ▸ hsave, hm, hregs, ?_, ?_, ?_⟩ <;>
      simp only [ExecCost.add] <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunEdgeWalk
