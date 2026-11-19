import ShrincsGolfCandidate.ShrincsKeygenPairFrame
import ShrincsGolfCandidate.ShrincsKeygenPairCall
import ShrincsGolfCandidate.ShrincsKeygenEncoding
import ShrincsGolfCandidate.ShrincsForsPairEncoding
/-! The key-generation parent caller supplies the tree address and ordered child nodes. -/
namespace ShrincsGolfCandidate.ShrincsKeygenPairContext
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsRelocatedReads ShrincsKeygenPairFrame
open ShrincsKeygenPairHelper (stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

shrincs_expr header0 :=
  ((readMem {} ⟨none, 16771336⟩ (ShrincsKeygenPairCall.result 0).st.mem).getD (.c 0, [])).1

shrincs_expr header1 :=
  ((readMem {} ⟨none, 16771344⟩ (ShrincsKeygenPairCall.result 0).st.mem).getD (.c 0, [])).1

shrincs_expr header2 :=
  ((readMem {} ⟨none, 16771352⟩ (ShrincsKeygenPairCall.result 0).st.mem).getD (.c 0, [])).1

shrincs_expr header3 :=
  ((readMem {} ⟨none, 16771360⟩ (ShrincsKeygenPairCall.result 0).st.mem).getD (.c 0, [])).1

def headerExpr (i : Fin 4) : E :=
  match i.val with
  | 0 => header0.res
  | 1 => header1.res
  | 2 => header2.res
  | _ => header3.res

theorem header_constant (i : Fin 4) : constantReads (headerExpr i) = true := by
  fin_cases i <;> rfl

theorem header_read (height : Fin 9) (i : Fin 4) :
    readMem {} ⟨none, BitVec.ofNat 64 (stack height+616+8*i.val)⟩
      (ShrincsKeygenPairCall.result height).st.mem =
        some (relocate (BitVec.ofNat 64 (720*height.val)) (headerExpr i), []) := by
  fin_cases height <;> fin_cases i <;> rfl

theorem header_word (s : MachineState) (height : Fin 9) (i : Fin 4) :
    ((ShrincsKeygenPairCall.result height).toState s).getMem
      (BitVec.ofNat 64 (stack height+616+8*i.val)) =
      (headerExpr i).eval (shifted s (BitVec.ofNat 64 (720*height.val))) :=
  (Result.toState_getMem_of_read (ShrincsKeygenPairCall.result height) s
    (header_read height i) (by simp [Oblig.all])).trans
      (relocate_eval (headerExpr i) s _ (header_constant i))

theorem shifted_read (s : MachineState) (offset addr : Nat) :
    (shifted s (BitVec.ofNat 64 offset)).getMem (BitVec.ofNat 64 addr) =
      s.getMem (BitVec.ofNat 64 (addr+offset)) := by
  change s.getMem (BitVec.ofNat 64 addr + BitVec.ofNat 64 offset) = _
  rw [← BitVec.ofNat_add]

theorem shifted_header (s : MachineState) (height : Fin 9) (i : Fin 4) :
    (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem (BitVec.ofNat 64 (16771336+8*i.val)) =
      (headerExpr i).eval (shifted s (BitVec.ofNat 64 (720*height.val))) := by
  rw [shifted_read]
  have he : 16771336+8*i.val+720*height.val = stack height+616+8*i.val := by
    unfold stack
    omega
  rw [he, header_word]

theorem shifted_reg (s : MachineState) (offset : Word) (r : Reg) :
    (shifted s offset).getReg r = s.getReg r := rfl

theorem packed_address (s : MachineState) (height : Fin 9) (field : BitVec 6) (index : BitVec 17)
    (hf : s.getReg .x21 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    packedAddress (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))) = ShrincsKeygenEncoding.addressBits 2 0 field index := by
  have h0 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16771336#64 =
      header0.res.eval (shifted s (BitVec.ofNat 64 (720*height.val))) :=
    by
      have hx := shifted_header s height (⟨0, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, headerExpr, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  have h1 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16771344#64 =
      header1.res.eval (shifted s (BitVec.ofNat 64 (720*height.val))) :=
    by
      have hx := shifted_header s height (⟨1, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, headerExpr, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  have h2 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16771352#64 =
      header2.res.eval (shifted s (BitVec.ofNat 64 (720*height.val))) :=
    by
      have hx := shifted_header s height (⟨2, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, headerExpr, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  have h3 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16771360#64 =
      header3.res.eval (shifted s (BitVec.ofNat 64 (720*height.val))) :=
    by
      have hx := shifted_header s height (⟨3, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, headerExpr, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  unfold packedAddress
  rw [h0, h1, h2, h3]
  norm_num [headerExpr, header0.res, header1.res, header2.res, header3.res,
    low32, high32, E.eval, BinOp.eval, UnOp.eval, wordResult, StoreKind.merge,
    LoadKind.fromWord, alignToDword, byteOffset, shifted_reg,
    hf, hi, ShrincsKeygenEncoding.addressBits]
  simp only [extractByte, extractWord32, replaceByte, replaceWord32]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases j <;> simp [BitVec.getElem_signExtend, Bool.or_comm, Bool.or_left_comm, Bool.or_assoc]

theorem shifted_payload_word (s : MachineState) (height : Fin 9) (i : Fin 4) :
    (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem (BitVec.ofNat 64 (16770760+8*i.val)) =
      s.getReg (ShrincsKeygenPairCall.payloadReg i) := by
  rw [shifted_read]
  have he : 16770760+8*i.val+720*height.val = stack height+40+8*i.val := by
    unfold stack
    omega
  rw [he, ShrincsKeygenPairCall.stored_payload]

theorem payload_value (s : MachineState) (height : Fin 9) :
    payload (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))) =
      (s.getReg .x11 ++ s.getReg .x10) ++ (s.getReg .x9 ++ s.getReg .x20) := by
  have h0 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16770760#64 = s.getReg .x20 :=
    by
      have hx := shifted_payload_word s height (⟨0, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, ShrincsKeygenPairCall.payloadReg, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  have h1 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16770768#64 = s.getReg .x9 :=
    by
      have hx := shifted_payload_word s height (⟨1, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, ShrincsKeygenPairCall.payloadReg, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  have h2 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16770776#64 = s.getReg .x10 :=
    by
      have hx := shifted_payload_word s height (⟨2, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, ShrincsKeygenPairCall.payloadReg, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  have h3 : (shifted ((ShrincsKeygenPairCall.result height).toState s)
      (BitVec.ofNat 64 (720*height.val))).getMem 16770784#64 = s.getReg .x11 :=
    by
      have hx := shifted_payload_word s height (⟨3, by decide⟩ : Fin 4)
      norm_num only [Fin.val_mk, ShrincsKeygenPairCall.payloadReg, Nat.reduceAdd, Nat.reduceMul] at hx
      exact hx
  unfold payload
  rw [h0, h1, h2, h3]
  simpa only [BitVec.cast_eq] using BitVec.append_assoc
    (x₁ := s.getReg .x11 ++ s.getReg .x10) (x₂ := s.getReg .x9) (x₃ := s.getReg .x20)

theorem pair_request (s : MachineState) (height : Fin 9) (field : BitVec 6) (index : BitVec 17)
    (hf : s.getReg .x21 = field.setWidth 64) (hi : s.getReg .x8 = index.setWidth 64) :
    pairQuery height ((ShrincsKeygenPairCall.result height).toState s) =
      ShrincsRawOracle.request (.publicHash (.thash ShrincsMachine.publicSeed
        (ShrincsRawOracle.addressBytes (ShrincsKeygenEncoding.address 2 0 field index))
        [ShrincsBytes.unpack (s.getReg .x9 ++ s.getReg .x20),
          ShrincsBytes.unpack (s.getReg .x11 ++ s.getReg .x10)])) := by
  rw [ShrincsForsPairEncoding.pair_request _ (ShrincsKeygenEncoding.address_fits 2 0 field index),
    pairQuery, baseQuery, payload_value, packed_address s height field index hf hi,
    ShrincsKeygenEncoding.compact_address]

end ShrincsGolfCandidate.ShrincsKeygenPairContext
#print axioms ShrincsGolfCandidate.ShrincsKeygenPairContext.packed_address

#print axioms ShrincsGolfCandidate.ShrincsKeygenPairContext.pair_request
