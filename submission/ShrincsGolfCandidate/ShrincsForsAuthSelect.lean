import ShrincsGolfCandidate.ShrincsForsAuthPayload

/-! A complete checked path through sibling loading and either child order. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthSelect
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv ShrincsForsAuthLoad
  ShrincsForsAuthMemory ShrincsForsAuthPayload
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

private theorem choose_state (s : MachineState) :
    ShrincsForsAuthOrder.choose.res.toState s =
      s.setPC (if s.getReg .x16 = 0 then 6108 else 6684) := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> rfl
  · exact ShrincsForsAuthOrder.choose_pc s

def selected (s : MachineState) : MachineState :=
  if s.getReg .x14 &&& 1 = 0 then evenPayload.res.toState s else oddPayload.res.toState s

def cost (s : MachineState) : Nat := if s.getReg .x14 &&& 1 = 0 then 123 else 124

theorem selected_steps (s : MachineState) (hmem : loadSibling.res.obligs s) :
    Steps ShrincsMachine.verifyImage (entry.toState s 6352) (cost s) (cost s) (selected s) := by
  have h := (load_steps s hmem).trans
    (ShrincsForsAuthOrder.choose_steps (loadSibling.res.toState s) (by rfl))
  rw [choose_state, parity] at h
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · simp only [cost, selected, hb, if_true]
    simp only [hb, if_true] at h
    exact h.trans (even_steps s hmem)
  · simp only [cost, selected, hb, if_false]
    simp only [hb, if_false] at h
    exact h.trans (odd_steps s hmem)

theorem execute_selected (s : MachineState)
    (hbound : (siblingAddress s).toNat ≤ 5984)
    (halign : (siblingAddress s).toNat % 8 = 0) (fuel : Nat) :
    execute ShrincsMachine.verifyImage (fuel + cost s) (entry.toState s 6352) =
      (fun r : Execution => r.charge (cost s) 0) <$>
        execute ShrincsMachine.verifyImage fuel (selected s) :=
  (selected_steps s (obligations s hbound halign)).execute fuel

def pairBytes (t : MachineState) : BitVec 256 :=
  (t.getMem 16776176#64 ++ t.getMem 16776168#64) ++
    (t.getMem 16776160#64 ++ t.getMem 16776152#64)

/-- The payload is current-node then sibling for an even index, and sibling
then current-node for an odd index (little-endian byte packing). -/
theorem selected_bytes (s : MachineState) :
    pairBytes (selected s) =
      if s.getReg .x14 &&& 1 = 0 then
        (s.getMem (siblingAddress s + 8) ++ s.getMem (siblingAddress s)) ++
          (s.getReg .x11 ++ s.getReg .x10)
      else
        (s.getReg .x11 ++ s.getReg .x10) ++
          (s.getMem (siblingAddress s + 8) ++ s.getMem (siblingAddress s)) := by
  by_cases hb : s.getReg .x14 &&& 1 = 0
  · simp only [selected, hb, if_true, pairBytes,
      payload_word0, payload_word1, payload_word2, payload_word3]
  · simp only [selected, hb, if_false, pairBytes,
      odd_payload_word0, odd_payload_word1, odd_payload_word2, odd_payload_word3]

end ShrincsGolfCandidate.ShrincsForsAuthSelect
#print axioms ShrincsGolfCandidate.ShrincsForsAuthSelect.execute_selected

#print axioms ShrincsGolfCandidate.ShrincsForsAuthSelect.selected_bytes
