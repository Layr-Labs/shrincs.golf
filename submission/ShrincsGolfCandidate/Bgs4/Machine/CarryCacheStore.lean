import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheMem

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree CarryCacheData
set_option maxRecDepth 2000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 200000
set_option Elab.async false

def block (i n : Nat) : List (BitVec 32) := (code.drop i).take n
shrincs_block storeLeafSym := symRun {} (block 152 8) 0x1000#64 12
shrincs_block storeParentSym := symRun {} (block 197 8) 0x1000#64 12

theorem storeLeafIndep : allPcIndep (block 152 8) = true := rfl
theorem storeParentIndep : allPcIndep (block 197 8) = true := rfl
theorem storeLeafPres : regFilePreserved [.x5, .x6, .x22] storeLeafSym.res.st.regs = true := rfl
theorem storeParentPres : regFilePreserved [.x5, .x6, .x22] storeParentSym.res.st.regs = true := rfl

theorem addr_valid {i off : Nat} (hi : i < 1024) (ho : off = 0 ∨ off = 8) :
    accessValid (addr i off) 8 = true := by
  rcases ho with rfl | rfl <;> apply accessValid_of_nat
  all_goals rw [addr_nat hi (by decide)]
  all_goals try (unfold MEMORY_BYTES; omega)
  all_goals omega

theorem leaf_addr (i : Nat) (_hi : i < 512) :
    ((BitVec.ofNat 64 i + 512#64) <<< 4) + 0x200000#64 = addr (512 + i) 0 := by
  change ((BitVec.ofNat 64 i + BitVec.ofNat 64 512) <<< 4) + BitVec.ofNat 64 0x200000 = _
  rw [bv_ofNat_add, bv_ofNat_shl, bv_ofNat_add]
  unfold addr
  congr 1
  norm_num only [Nat.reducePow]
  omega

theorem addr_add8 (i : Nat) : addr i 0 + 8#64 = addr i 8 := by
  unfold addr
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]

theorem store_leaf {image : Image} (lay : Layout image) (i : Nat) (hi : i < 512)
    (cache : Table) (nd : Node) (hnd : nodeHi nd = false) (hM : InMerkle nd)
    (s : MachineState) (hpc : s.pc = PC 152) (hs : s.getReg .x22 = BitVec.ofNat 64 i)
    (h14 : s.getReg .x14 = nodeLo0 nd) (h15 : s.getReg .x15 = nodeLo1 nd) (hc : CacheAt s cache) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = PC 160 ∧
      t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      CacheAt t (Function.update cache (0, i) nd) ∧
      MemEqOutside [(0x200000, 0x204000)] s t := by
  have h4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have ha := leaf_addr i hi
  have ha8 : (BitVec.ofNat 64 i + 512#64) <<< 4 + 2097160#64 = addr (512 + i) 8 := by
    change (BitVec.ofNat 64 i + BitVec.ofNat 64 512) <<< 4 + BitVec.ofNat 64 2097160 = _
    rw [bv_ofNat_add, bv_ofNat_shl, bv_ofNat_add]
    unfold addr
    congr 1
    norm_num only [Nat.reducePow]
    omega
  have hv0 := addr_valid (i := 512 + i) (by omega) (Or.inl rfl)
  have hv8 := addr_valid (i := 512 + i) (by omega) (Or.inr rfl)
  have hobl : storeLeafSym.res.obligs s := by
    simp only [Result.obligs, storeLeafSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs, h4, ha, ha8, BitVec.add_zero, addr_add8, List.all_cons, List.all_nil, Bool.and_true]
    simp [hv0, hv8]
  have hst := symRun_reloc storeLeafSym storeLeafIndep (lay.slice 152 8 (by decide)) s hpc hobl
  let t := storeLeafSym.res.st.toState s (storeLeafSym.res.pc.eval s + (PC 152 - 0x1000#64))
  have hm : ∀ a, t.getMem a = if a = addr (512 + i) 8 then nodeLo1 nd else
      if a = addr (512 + i) 0 then nodeLo0 nd else s.getMem a := by
    intro a
    simp only [t, SymState.toState_getMem, storeLeafSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs, h4, ha, ha8, BitVec.add_zero, addr_add8, h14, h15]
  refine ⟨t, hst, ?_, ?_, SymState.regsPreserved storeLeafPres s _, ?_, ?_⟩
  · change 0x1020#64 + (PC 152 - 0x1000#64) = PC 160
    decide
  · change s.getReg .x22 + 1#64 = BitVec.ofNat 64 (i + 1)
    rw [hs, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · apply CacheAt.store hc (0, i) (by simpa [ValidKey] using hi) nd hnd hM
    exact hm
  · intro a ha
    have h0 := ha (0x200000, 0x204000) (by simp)
    have hn : ∀ off, off = 0 ∨ off = 8 → a ≠ addr (512 + i) off := by
      intro off hoff heq
      rw [heq, addr_nat (by omega) (by rcases hoff with rfl | rfl <;> decide)] at h0
      omega
    rw [hm, if_neg (hn 8 (Or.inr rfl)), if_neg (hn 0 (Or.inl rfl))]

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
