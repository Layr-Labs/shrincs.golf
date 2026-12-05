import ShrincsGolfCandidate.Bgs4.Machine.CarryCacheStore

namespace ShrincsGolfCandidate.Bgs4.Machine.CarryCache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire TopCache
open Machine.Rv Machine.Base Machine.BuildTree CarryCacheData
set_option maxRecDepth 2000
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 200000
set_option Elab.async false

theorem store_parent {image : Image} (lay : Layout image) (level i : Nat)
    (hl : level < 9) (hi : i < 2 ^ (8 - level))
    (cache : Table) (nd : Node) (hnd : nodeHi nd = false) (hM : InMerkle nd)
    (s : MachineState) (hpc : s.pc = PC 197) (hs : s.getReg .x22 = BitVec.ofNat 64 i)
    (hn : s.getReg .x23 = BitVec.ofNat 64 (2 ^ (8 - level)))
    (h14 : s.getReg .x14 = nodeLo0 nd) (h15 : s.getReg .x15 = nodeLo1 nd) (hc : CacheAt s cache) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = PC 205 ∧
      t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      CacheAt t (Function.update cache (level + 1, i) nd) ∧
      MemEqOutside [(0x200000, 0x204000)] s t := by
  have h4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have hkey : ValidKey (level + 1, i) := by
    simp only [ValidKey, Prod.fst, Prod.snd]
    exact ⟨by omega, by simpa only [show 9 - (level + 1) = 8 - level by omega] using hi⟩
  have hind : index (level + 1, i) = 2 ^ (8 - level) + i := by
    simp only [index, heapIndex, show 9 - (level + 1) = 8 - level by omega]
  have hb := (index_bound (level + 1, i) hkey).2
  rw [hind] at hb
  have ha : (BitVec.ofNat 64 (2 ^ (8 - level)) + BitVec.ofNat 64 i) <<< 4 + 0x200000#64 =
      addr (2 ^ (8 - level) + i) 0 := by
    rw [bv_ofNat_add, bv_ofNat_shl, show (0x200000#64 : Word) = BitVec.ofNat 64 2097152 from rfl, bv_ofNat_add]
    unfold addr
    congr 1
    norm_num only [Nat.reducePow]
    omega
  have ha8 : (BitVec.ofNat 64 (2 ^ (8 - level)) + BitVec.ofNat 64 i) <<< 4 + 2097160#64 =
      addr (2 ^ (8 - level) + i) 8 := by
    rw [bv_ofNat_add, bv_ofNat_shl, show (2097160#64 : Word) = BitVec.ofNat 64 2097160 from rfl, bv_ofNat_add]
    unfold addr
    congr 1
    norm_num only [Nat.reducePow]
    omega
  have hv0 := addr_valid (i := 2 ^ (8 - level) + i) (by omega) (Or.inl rfl)
  have hv8 := addr_valid (i := 2 ^ (8 - level) + i) (by omega) (Or.inr rfl)
  have hobl : storeParentSym.res.obligs s := by
    simp only [Result.obligs, storeParentSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs, hn, h4, ha, ha8, BitVec.add_zero, addr_add8, List.all_cons, List.all_nil, Bool.and_true]
    simp [hv0, hv8]
  have hst := symRun_reloc storeParentSym storeParentIndep (lay.slice 197 8 (by decide)) s hpc hobl
  let t := storeParentSym.res.st.toState s (storeParentSym.res.pc.eval s + (PC 197 - 0x1000#64))
  have hm : ∀ a, t.getMem a = if a = addr (2 ^ (8 - level) + i) 8 then nodeLo1 nd else
      if a = addr (2 ^ (8 - level) + i) 0 then nodeLo0 nd else s.getMem a := by
    intro a
    simp only [t, SymState.toState_getMem, storeParentSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs, hn, h4, ha, ha8, BitVec.add_zero, addr_add8, h14, h15]
  refine ⟨t, hst, ?_, ?_, SymState.regsPreserved storeParentPres s _, ?_, ?_⟩
  · change 0x1020#64 + (PC 197 - 0x1000#64) = PC 205
    decide
  · change s.getReg .x22 + 1#64 = BitVec.ofNat 64 (i + 1)
    rw [hs, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · apply CacheAt.store hc (level + 1, i) hkey nd hnd hM
    simpa only [hind] using hm
  · intro a ha
    have h0 := ha (0x200000, 0x204000) (by simp)
    have hn : ∀ off, off = 0 ∨ off = 8 → a ≠ addr (2 ^ (8 - level) + i) off := by
      intro off hoff heq
      rw [heq, addr_nat (by omega) (by rcases hoff with rfl | rfl <;> decide)] at h0
      omega
    rw [hm, if_neg (hn 8 (Or.inr rfl)), if_neg (hn 0 (Or.inl rfl))]

end ShrincsGolfCandidate.Bgs4.Machine.CarryCache
