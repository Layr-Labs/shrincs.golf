import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackS5

/-!
# `Cubic3S` signature unpacking: stages 6-8 (`R97`, `us_rlo`, pad/return) (`SigUnpackS678.lean`)

Split of the former monolithic `SigUnpack.lean`; the literal RV64IM blocks live in the generated
`SigUnpackBlocksA` / `SigUnpackBlocksB` (`tools/lean_emit_v2.py`, sha256-pinned to `Images.lean`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.SigMem
open ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackBlocks

/-! ### Stage 6 (`R97`), Stage 7 (`us_rlo`), and Stage 8 (`pad` + return) -/

theorem r97_nodeAt_regs (sig : Bytes S_BYTES) (lo0 lo1 : Word)
    (h0 : ∀ j < 64, lo0.getLsbD j = sig.getLsbD (1161 + j))
    (h1 : ∀ j < 64, lo1.getLsbD j = (decide (j < 33) && sig.getLsbD (1225 + j))) :
    let r : RVal := sig.extractLsb' 1161 97
    nodeLo0 (r.zeroExtend 129) = lo0 ∧
    nodeLo1 (r.zeroExtend 129) = lo1 ∧
    BitVec.ofNat 64 (nodeHiBit (r.zeroExtend 129)) = 0#64 := by
  intro r
  have hrlt : (r.zeroExtend 129).toNat < 2 ^ 97 := by
    change (BitVec.setWidth 129 r).toNat < 2 ^ 97
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans r.isLt (by decide))]; exact r.isLt
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [h0 j hj]; unfold nodeLo0
    change (BitVec.extractLsb' 0 64 (BitVec.setWidth 129 r)).getLsbD j = _
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    simp [hj, show j < 129 by omega, show j < 97 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [h1 j hj]; unfold nodeLo1
    change (BitVec.extractLsb' 64 64 (BitVec.setWidth 129 r)).getLsbD j = _
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    simp [hj, show 64 + j < 129 by omega]
    by_cases hj33 : j < 33 <;> simp [hj33, show 64 + j < 97 ↔ j < 33 by omega,
      show 1161 + (64 + j) = 1225 + j by omega]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeHiBit_eq_div, Nat.div_eq_of_lt (lt_trans hrlt (by decide))]

theorem us_memEval_nil {s : MachineState} {a : Word} : memEval s [] a = s.getMem a := rfl

theorem us_memEval_cons_eq {s : MachineState} {k : Addr} {v : E} {ws : SymMem} {a : Word}
    (h : a = k.eval s) : memEval s ((k, v) :: ws) a = v.eval s := if_pos h

theorem us_memEval_cons_ne {s : MachineState} {k : Addr} {v : E} {ws : SymMem} {a : Word}
    (h : a ≠ k.eval s) : memEval s ((k, v) :: ws) a = memEval s ws a := if_neg h

theorem us_stage6 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 113))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 1161)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s) :
    ∃ t : MachineState, ∃ k, k ≤ 52 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 131) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 1258 ∧
      t.getReg .x18 = BitVec.ofNat 64 177 ∧
      NarrAt t TOTAL_NODES (((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' 1161 97).zeroExtend 129) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackBodyRanges s t ∧
      (∀ idx < 177, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64)) ∧
      (∀ l : Fin D_LAYERS, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
        s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val))) := by
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 113)) usBlkR97A := usBlkR97A_at hcode
  have hstA : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymR97A usIndepR97A hsubA s hpc trivial) rfl rfl
  set s1 := usSymR97A.res.st.toState s (usSymR97A.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 113) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 115) := by
    simp only [hs1, SymState.toState_pc, usSymR97A.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 113)) (BitVec.ofNat 64 (4 * 2))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymR97A.res, RegFile.get, E.eval, hx9]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymR97A.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hs1, SymState.toState_getReg, usSymR97A.res, RegFile.get, E.eval]
  have hregsA : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresR97A s _
  have hmemA : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemR97A s _
  obtain ⟨t1, k1, hk1, hgb1, ht1pc, ht1bits, hregs1, hmem1⟩ :=
    us_call_getBits hcode hgb 115 (by decide) 0xdf1ff0ef#32 (BitVec.ofNat 21 0x1ffdf0)
      rfl decode_jal_115 (by decide) s1 hs1pc 1161 64 (by decide) (by decide) (by decide) hs1_10 hs1_11
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregs1 .x9 (by decide), hs1_9]
  have hsubB : CodeAt image (base + BitVec.ofNat 64 (4 * 116)) usBlkR97B := usBlkR97B_at hcode
  have hoblB : usSymR97B.res.obligs t1 := trivial
  have hstB : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc usSymR97B usIndepR97B hsubB t1 ht1pc hoblB) rfl rfl
  set s2 := usSymR97B.res.st.toState t1 (usSymR97B.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 116) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 122) := by
    simp only [hs2, SymState.toState_pc, usSymR97B.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 116)) (BitVec.ofNat 64 (4 * 6))
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1225 := by
    simp only [hs2, SymState.toState_getReg, usSymR97B.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_10 : s2.getReg .x10 = BitVec.ofNat 64 1225 := by
    simp only [hs2, SymState.toState_getReg, usSymR97B.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 33 := by
    simp only [hs2, SymState.toState_getReg, usSymR97B.res, RegFile.get, E.eval]
  have hregsB : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresR97B t1 _
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hmemB : MemEqOutside unpackBodyRanges t1 s2 := SymState.memEqOutside t1 _ (by
    intro kv hkv addr had
    simp only [usSymR97B.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval]
    have h1 := had (0x2000, 0x3640) (by simp [unpackBodyRanges])
    exact hne _ _ (by simp only [us_toNat_ofNat]; omega))
  obtain ⟨t2, k2, hk2, hgb2, ht2pc, ht2bits, hregs2, hmem2⟩ :=
    us_call_getBits hcode hgb 122 (by decide) 0xdd5ff0ef#32 (BitVec.ofNat 21 0x1ffdd4)
      rfl decode_jal_122 (by decide) s2 hs2pc 1225 33 (by decide) (by decide) (by decide) hs2_10 hs2_11
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 1225 := by rw [hregs2 .x9 (by decide), hs2_9]
  have hsubC : CodeAt image (base + BitVec.ofNat 64 (4 * 123)) usBlkR97C := usBlkR97C_at hcode
  have hoblC : usSymR97C.res.obligs t2 := trivial
  have hstC : Steps image _ 8 8 _ := Steps.of_eq (symRun_reloc usSymR97C usIndepR97C hsubC t2 ht2pc hoblC) rfl rfl
  set t := usSymR97C.res.st.toState t2 (usSymR97C.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 123) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 131) := by
    simp only [ht, SymState.toState_pc, usSymR97C.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 123)) (BitVec.ofNat 64 (4 * 8))
  have ht8 : t.getReg .x8 = 0#64 := by simp only [ht, SymState.toState_getReg, usSymR97C.res, RegFile.get, E.eval]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 1258 := by
    simp only [ht, SymState.toState_getReg, usSymR97C.res, RegFile.get, E.eval, BinOp.eval, ht2_9, bv_ofNat_add]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [ht, SymState.toState_getReg, usSymR97C.res, RegFile.get, E.eval]
  have hregsC : RegsPreserved usBodyClob t2 t := SymState.regsPreserved usPresR97C t2 _
  have hmemC : MemEqOutside unpackBodyRanges t2 t := SymState.memEqOutside t2 _ (by
    intro kv hkv addr had
    have h1 := had (0x2000, 0x3640) (by simp [unpackBodyRanges])
    simp only [usSymR97C.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval]; exact hne _ _ (by simp only [us_toNat_ofNat]; omega)))
  have hmemA' : MemEqOutside unpackBodyRanges s s1 := fun a _ => hmemA a
  have hmemAll : MemEqOutside unpackBodyRanges s t :=
    (((hmemA'.trans (fun a _ => hmem1 a)).trans hmemB).trans (fun a _ => hmem2 a)).trans hmemC
  have hn0 : ∀ j < 64, (t1.getReg .x12).getLsbD j = (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (1161 + j) := by
    intro j hj; rw [ht1bits j hj, readBuffer_sig_getLsbD s0 (by unfold S_BYTES; omega)]
    simp only [hj, decide_true, Bool.true_and]
    exact memEq_sigBit (hmem0.trans hmemA') (by unfold S_BYTES; omega)
  have hn1 : ∀ j < 64, (t2.getReg .x12).getLsbD j = (decide (j < 33) && (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (1225 + j)) := by
    intro j hj; rw [ht2bits j hj]; by_cases hj33 : j < 33
    · simp only [hj33, decide_true, Bool.true_and]
      rw [readBuffer_sig_getLsbD s0 (by unfold S_BYTES; omega)]
      exact memEq_sigBit ((hmem0.trans hmemA').trans ((MemEqOutside.trans (fun a _ => hmem1 a) hmemB)))
        (by unfold S_BYTES; omega)
    · simp [hj33]
  have ⟨e0, e1, e2⟩ := r97_nodeAt_regs (readBuffer s0 LAYOUT_SIG S_BYTES) (t1.getReg .x12) (t2.getReg .x12) hn0 hn1
  have hnarr177 : NarrAt t TOTAL_NODES (((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' 1161 97).zeroExtend 129) := by
    unfold NarrAt NodeAt TOTAL_NODES narrAddr; norm_num
    refine ⟨?_, ?_, ?_⟩
    · simp only [ht, SymState.toState_getMem, usSymR97C.res]
      rw [us_memEval_cons_ne (by simp only [Addr.eval]; decide),
        us_memEval_cons_ne (by simp only [Addr.eval]; decide),
        us_memEval_cons_ne (by simp only [Addr.eval]; decide), us_memEval_nil, hmem2]
      simp only [hs2, SymState.toState_getMem, usSymR97B.res]
      rw [us_memEval_cons_eq (by simp only [Addr.eval])]
      simp only [E.eval]; exact e0.symm
    · simp only [ht, SymState.toState_getMem, usSymR97C.res]
      rw [us_memEval_cons_ne (by simp only [Addr.eval]; decide),
        us_memEval_cons_ne (by simp only [Addr.eval]; decide),
        us_memEval_cons_eq (by simp only [Addr.eval]; decide)]
      simp only [E.eval]; exact e1.symm
    · simp only [ht, SymState.toState_getMem, usSymR97C.res]
      rw [us_memEval_cons_ne (by simp only [Addr.eval]; decide),
        us_memEval_cons_eq (by simp only [Addr.eval]; decide)]
      simp only [E.eval]; exact e2.symm
  have hkeepN : ∀ idx < 177, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64) := by
    intro idx hidx
    have hna : (narrAddr idx + 16#64).toNat = 0x2000 + 32 * idx + 16 := narrAddr_off_toNat (by omega) (by decide)
    simp only [ht, SymState.toState_getMem, usSymR97C.res]
    rw [us_memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_nil, hmem2]
    simp only [hs2, SymState.toState_getMem, usSymR97B.res]
    rw [us_memEval_cons_ne (hne _ _ (by rw [hna]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_nil, hmem1, hmemA]
  have hkeepC : ∀ l : Fin D_LAYERS, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) =
      s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)) := fun l => by
    have := l.isLt; unfold D_LAYERS at this
    have hctrs_toNat : (ADDR_CTRS + BitVec.ofNat 64 (8 * l.val)).toNat = 0x1340 + 8 * l.val := by
      rw [ADDR_CTRS, BitVec.toNat_add, show (0x1340#64 : Word).toNat = 0x1340 from rfl,
        bv_ofNat_toNat_of_lt (by omega : 8 * l.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp only [ht, SymState.toState_getMem, usSymR97C.res]
    rw [us_memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_nil, hmem2]
    simp only [hs2, SymState.toState_getMem, usSymR97B.res]
    rw [us_memEval_cons_ne (hne _ _ (by rw [hctrs_toNat]; simp only [Addr.eval, us_toNat_ofNat]; omega)),
      us_memEval_nil, hmem1, hmemA]
  have hregsAll : RegsPreserved usBodyClob s t :=
    ((((hregsA.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsB (fun _ h => h) (fun _ h => h)).trans
      hregs2 (fun _ h => h) gb_sub_body).trans hregsC (fun _ h => h) (fun _ h => h))
  exact ⟨t, 2 + k1 + 6 + k2 + 8, by omega,
    Steps.of_eq ((((hstA.trans hgb1).trans hstB).trans hgb2).trans hstC) (by omega) (by omega),
    htpc, ht8, ht9, ht18, hnarr177, hregsAll, hmemAll, hkeepN, hkeepC⟩

def rloBitPos (i : Nat) : Nat :=
  if i < 5 then 1258 + 121 * i
  else if i < 137 then 1863 + 122 * (i - 5)
  else 17967 + 121 * (i - 137)

def rloSh (i : Nat) : Nat := if i < 5 then 57 else if i < 137 then 58 else 57
def rloRsh (i : Nat) : Nat := if i < 5 then 7 else if i < 137 then 6 else 7
def rloBudget (i : Nat) : Nat := if i < 5 then 60 else if i < 137 then 61 else 62

theorem rloBitPos_step {i : Nat} (hi : i < 177) :
    rloBitPos (i + 1) = rloBitPos i + 64 + rloSh i := by
  unfold rloBitPos rloSh
  split_ifs with h1 h2 h3 h4 h5 <;> omega

theorem rloBitPos_bd {i : Nat} (hi : i < 177) :
    rloBitPos i + (64 + rloSh i) ≤ 8 * S_BYTES := by
  unfold rloBitPos rloSh S_BYTES; split_ifs with h1 h2 h3 h4 <;> omega

theorem rloSh_bd (i : Nat) : 57 ≤ rloSh i ∧ rloSh i ≤ 58 := by
  unfold rloSh; split_ifs with h1 h2 h3 <;> omega

theorem rloRsh_bd (i : Nat) : 6 ≤ rloRsh i ∧ rloRsh i ≤ 7 := by
  unfold rloRsh; split_ifs with h1 h2 h3 <;> omega

theorem rloSh_add_rloRsh (i : Nat) : rloSh i + rloRsh i = 64 := by
  unfold rloSh rloRsh; split_ifs with h1 h2 h3 h4 h5 <;> omega

theorem rlo_fit_parts (i : Nat) :
    (if i < 5 then 141 else 67) * 2 ^ (64 + rloSh i) ≤ 2 ^ 129 := by
  unfold rloSh; split_ifs with h1 h2 h3 <;> decide

theorem rlo_hi_le (i : Nat) : (if i < 5 then 141 else 67) ≤ 2 ^ 64 := by
  split_ifs with h1 <;> decide

theorem rloBudget_eq (i : Nat) :
    rloBudget i = 57 + (if i < 5 then 3 else if i < 137 then 4 else 5) := by
  unfold rloBudget; split_ifs with h1 h2 h3 <;> omega

theorem us_rlo_step {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState) (i : Nat) (hi : i < 177)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 131))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 i)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (rloBitPos i))
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 177)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s)
    (hiVal : Nat) (hhi_lt : hiVal < (if i < 5 then 141 else 67))
    (hhi_mem : s.getMem (narrAddr i + 16#64) = BitVec.ofNat 64 hiVal) :
    ∃ t : MachineState, ∃ steps, steps ≤ rloBudget i ∧ Steps image s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (if i + 1 < 177 then 4 * 131 else 4 * 164) ∧
      t.getReg .x8 = BitVec.ofNat 64 (i + 1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (rloBitPos (i + 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 177 ∧
      NodeAt t (narrAddr i) (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos i) (64 + rloSh i)) hiVal) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside [(0x2000, 0x3640)] s t ∧
      (∀ idx ≤ 177, idx ≠ i → ∀ off ≤ 24, off % 8 = 0 →
        t.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off)) := by
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hpos_bd : rloBitPos i + (64 + rloSh i) ≤ 8 * S_BYTES := by
    exact rloBitPos_bd hi
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 131)) usBlkRLo0 := usBlkRLo0_at hcode
  have hst0 : Steps image _ 5 5 _ := Steps.of_eq (symRun_reloc usSymRLo0 usIndepRLo0 hsub0 s hpc trivial) rfl rfl
  set s1 := usSymRLo0.res.st.toState s (usSymRLo0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 131) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 136) := by
    simp only [hs1, SymState.toState_pc, usSymRLo0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 131)) (BitVec.ofNat 64 (4 * 5))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx8]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (rloBitPos i) := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx9]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx18]
  have hs1_19 : s1.getReg .x19 = narrAddr i := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, BinOp.eval, hx8, h5]
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      narrAddr_toNat (by omega)]; simp; omega
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (rloBitPos i) := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by
    simp only [hs1, SymState.toState_getReg, usSymRLo0.res, RegFile.get, E.eval]
  have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresRLo0 s _
  have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemRLo0 s _
  obtain ⟨t1, k1, hk1, hgb1, ht1pc, ht1bits, hregs1, hmem1⟩ :=
    us_call_getBits hcode hgb 136 (by decide) 0xd9dff0ef#32 (BitVec.ofNat 21 0x1ffd9c)
      rfl decode_jal_136 (by decide) s1 hs1pc (rloBitPos i) 64 (by unfold S_BYTES at hpos_bd; omega) (by decide) (by decide) hs1_10 hs1_11
  have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 i := by rw [hregs1 .x8 (by decide), hs1_8]
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (rloBitPos i) := by rw [hregs1 .x9 (by decide), hs1_9]
  have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregs1 .x18 (by decide), hs1_18]
  have ht1_19 : t1.getReg .x19 = narrAddr i := by rw [hregs1 .x19 (by decide), hs1_19]
  have ht1_lo0 : ∀ j < 64, (t1.getReg .x12).getLsbD j = (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (rloBitPos i + j) := by
    intro j hj; rw [ht1bits j hj, readBuffer_sig_getLsbD s0 (by unfold S_BYTES at hpos_bd ⊢; omega)]
    simp only [hj, decide_true, Bool.true_and]
    exact memEq_sigBit (hmem0.trans (fun a _ => hmem01 a)) (by unfold S_BYTES at hpos_bd ⊢; omega)
  have hsubBr1 : CodeAt image (base + BitVec.ofNat 64 (4 * 137)) usBlkRLoBr1 := usBlkRLoBr1_at hcode
  have hoblBr1 : usSymRLoBr1.res.obligs t1 := by
    simp only [Result.obligs, usSymRLoBr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht1_19]
    exact narrAddr_valid (by omega) (by decide : 0 ≤ 24) (by decide)
  have hstBr1 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymRLoBr1 usIndepRLoBr1 hsubBr1 t1 ht1pc hoblBr1) rfl rfl
  set s2 := usSymRLoBr1.res.st.toState t1 (usSymRLoBr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 137) - 0x1000#64)) with hs2
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, ht1_8]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, BinOp.eval, ht1_9, bv_ofNat_add]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, ht1_18]
  have hs2_19 : s2.getReg .x19 = narrAddr i := by
    simp only [hs2, SymState.toState_getReg, usSymRLoBr1.res, RegFile.get, E.eval, ht1_19]
  have hregsBr1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresRLoBr1 t1 _
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hmemBr1 : MemEqOutside [(0x2000, 0x3640)] t1 s2 := SymState.memEqOutside t1 _ (by
    intro kv hkv addr had
    simp only [usSymRLoBr1.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval, E.eval, ht1_19]
    have h1 := had (0x2000, 0x3640) List.mem_cons_self
    exact hne _ _ (by rw [BitVec.add_zero, narrAddr_toNat (by omega)]; omega))
  -- Branch on i < 5 vs 5 <= i < 137 vs 137 <= i < 177 to reach base + 4 * 151 with s4 = rloSh i, s5 = rloRsh i
  have hbranch : ∃ s3 : MachineState, ∃ kbr, kbr ≤ (if i < 5 then 3 else if i < 137 then 4 else 5) ∧
      Steps image s2 kbr kbr s3 ∧
      s3.pc = base + BitVec.ofNat 64 (4 * 151) ∧
      s3.getReg .x8 = BitVec.ofNat 64 i ∧
      s3.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) ∧
      s3.getReg .x18 = BitVec.ofNat 64 177 ∧
      s3.getReg .x19 = narrAddr i ∧
      s3.getReg .x20 = BitVec.ofNat 64 (rloSh i) ∧
      s3.getReg .x21 = BitVec.ofNat 64 (rloRsh i) ∧
      RegsPreserved usBodyClob s2 s3 ∧
      (∀ a, s3.getMem a = s2.getMem a) := by
    by_cases hi5 : i < 5
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 146) := by
        simp only [hs2, SymState.toState_pc, usSymRLoBr1.res, E.eval, CmpOp.eval, ht1_8]
        rw [bv_ult_ofNat (by omega) (by decide), decide_eq_true hi5]
        simp only [↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 137)) (BitVec.ofNat 64 (4 * 9))
      have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 146)) usBlkRLoS1 := usBlkRLoS1_at hcode
      have hstS1 : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymRLoS1 usIndepRLoS1 hsubS1 s2 hs2pc trivial) rfl rfl
      set s3 := usSymRLoS1.res.st.toState s2 (usSymRLoS1.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 146) - 0x1000#64)) with hs3
      refine ⟨s3, 3, by simp [hi5], hstS1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved usPresRLoS1 s2 _,
        SymState.memEq_of_nil usMemRLoS1 s2 _⟩
      · simp only [hs3, SymState.toState_pc, usSymRLoS1.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 146)) (BitVec.ofNat 64 (4 * 5))
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_8]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_9]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_18]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, hs2_19]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, rloSh, hi5, ↓reduceIte]
      · simp only [hs3, SymState.toState_getReg, usSymRLoS1.res, RegFile.get, E.eval, rloRsh, hi5, ↓reduceIte]
    · have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 141) := by
        simp only [hs2, SymState.toState_pc, usSymRLoBr1.res, E.eval, CmpOp.eval, ht1_8]
        rw [bv_ult_ofNat (by omega) (by decide), decide_eq_false hi5]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 137)) (BitVec.ofNat 64 (4 * 4))
      have hsubBr2 : CodeAt image (base + BitVec.ofNat 64 (4 * 141)) usBlkRLoBr2 := usBlkRLoBr2_at hcode
      have hstBr2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRLoBr2 usIndepRLoBr2 hsubBr2 s2 hs2pc trivial) rfl rfl
      set s2b := usSymRLoBr2.res.st.toState s2 (usSymRLoBr2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64)) with hs2b
      have hs2b_8 : s2b.getReg .x8 = BitVec.ofNat 64 i := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_8]
      have hs2b_9 : s2b.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_9]
      have hs2b_18 : s2b.getReg .x18 = BitVec.ofNat 64 177 := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_18]
      have hs2b_19 : s2b.getReg .x19 = narrAddr i := by
        simp only [hs2b, SymState.toState_getReg, usSymRLoBr2.res, RegFile.get, E.eval, hs2_19]
      have hregsBr2 : RegsPreserved usBodyClob s2 s2b := SymState.regsPreserved usPresRLoBr2 s2 _
      have hmemBr2 : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil usMemRLoBr2 s2 _
      by_cases hi137 : i < 137
      · have hs2bpc : s2b.pc = base + BitVec.ofNat 64 (4 * 149) := by
          simp only [hs2b, SymState.toState_pc, usSymRLoBr2.res, E.eval, CmpOp.eval, hs2_8]
          rw [bv_ult_ofNat (by omega) (by decide), decide_eq_true hi137]
          simp only [↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 141)) (BitVec.ofNat 64 (4 * 8))
        have hsubCh : CodeAt image (base + BitVec.ofNat 64 (4 * 149)) usBlkRLoCh := usBlkRLoCh_at hcode
        have hstCh : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRLoCh usIndepRLoCh hsubCh s2b hs2bpc trivial) rfl rfl
        set s3 := usSymRLoCh.res.st.toState s2b (usSymRLoCh.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 149) - 0x1000#64)) with hs3
        refine ⟨s3, 4, by simp [hi5, hi137], Steps.of_eq (hstBr2.trans hstCh) (by omega) (by omega),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hregsBr2.trans (SymState.regsPreserved usPresRLoCh s2b _) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil usMemRLoCh s2b _ a, hmemBr2 a]⟩
        · simp only [hs3, SymState.toState_pc, usSymRLoCh.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 149)) (BitVec.ofNat 64 (4 * 2))
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_8]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_9]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_18]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, hs2b_19]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, rloSh, hi5, hi137, ↓reduceIte]
        · simp only [hs3, SymState.toState_getReg, usSymRLoCh.res, RegFile.get, E.eval, rloRsh, hi5, hi137, ↓reduceIte]
      · have hs2bpc : s2b.pc = base + BitVec.ofNat 64 (4 * 143) := by
          simp only [hs2b, SymState.toState_pc, usSymRLoBr2.res, E.eval, CmpOp.eval, hs2_8]
          rw [bv_ult_ofNat (by omega) (by decide), decide_eq_false hi137]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 141)) (BitVec.ofNat 64 (4 * 2))
        have hsubMk : CodeAt image (base + BitVec.ofNat 64 (4 * 143)) usBlkRLoMk := usBlkRLoMk_at hcode
        have hstMk : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymRLoMk usIndepRLoMk hsubMk s2b hs2bpc trivial) rfl rfl
        set s3 := usSymRLoMk.res.st.toState s2b (usSymRLoMk.res.pc.eval s2b + (base + BitVec.ofNat 64 (4 * 143) - 0x1000#64)) with hs3
        refine ⟨s3, 5, by simp [hi5, hi137], Steps.of_eq (hstBr2.trans hstMk) (by omega) (by omega),
          ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hregsBr2.trans (SymState.regsPreserved usPresRLoMk s2b _) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil usMemRLoMk s2b _ a, hmemBr2 a]⟩
        · simp only [hs3, SymState.toState_pc, usSymRLoMk.res, E.eval]
          exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 143)) (BitVec.ofNat 64 (4 * 8))
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_8]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_9]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_18]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, hs2b_19]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, rloSh, hi5, hi137, ↓reduceIte]
        · simp only [hs3, SymState.toState_getReg, usSymRLoMk.res, RegFile.get, E.eval, rloRsh, hi5, hi137, ↓reduceIte]
  obtain ⟨s3, kbr, hkbr, hstBr, hs3pc, hs3_8, hs3_9, hs3_18, hs3_19, hs3_20, hs3_21, hregsBr, hmemBr⟩ := hbranch
  have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 151)) usBlkRLoHi := usBlkRLoHi_at hcode
  have hstHi : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRLoHi usIndepRLoHi hsubHi s3 hs3pc trivial) rfl rfl
  set s4 := usSymRLoHi.res.st.toState s3 (usSymRLoHi.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 151) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 153) := by
    simp only [hs4, SymState.toState_pc, usSymRLoHi.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 151)) (BitVec.ofNat 64 (4 * 2))
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 i := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_8]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_9]
  have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_18]
  have hs4_19 : s4.getReg .x19 = narrAddr i := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_19]
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 (rloSh i) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_20]
  have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (rloRsh i) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_21]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (rloBitPos i + 64) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_9]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (rloSh i) := by
    simp only [hs4, SymState.toState_getReg, usSymRLoHi.res, RegFile.get, E.eval, hs3_20]
  have hregsHi : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresRLoHi s3 _
  have hmemHi : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemRLoHi s3 _
  have hsh_bd : 1 ≤ rloSh i ∧ rloSh i ≤ 64 := by have := rloSh_bd i; omega
  obtain ⟨t2, k2, hk2, hgb2, ht2pc, ht2bits, hregs2, hmem2⟩ :=
    us_call_getBits hcode hgb 153 (by decide) 0xd59ff0ef#32 (BitVec.ofNat 21 0x1ffd58)
      rfl decode_jal_153 (by decide) s4 hs4pc (rloBitPos i + 64) (rloSh i) (by unfold S_BYTES at hpos_bd; omega) hsh_bd.1 hsh_bd.2 hs4_10 hs4_11
  have ht2_8 : t2.getReg .x8 = BitVec.ofNat 64 i := by rw [hregs2 .x8 (by decide), hs4_8]
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 (rloBitPos i + 64) := by rw [hregs2 .x9 (by decide), hs4_9]
  have ht2_18 : t2.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregs2 .x18 (by decide), hs4_18]
  have ht2_19 : t2.getReg .x19 = narrAddr i := by rw [hregs2 .x19 (by decide), hs4_19]
  have ht2_20 : t2.getReg .x20 = BitVec.ofNat 64 (rloSh i) := by rw [hregs2 .x20 (by decide), hs4_20]
  have ht2_21 : t2.getReg .x21 = BitVec.ofNat 64 (rloRsh i) := by rw [hregs2 .x21 (by decide), hs4_21]
  have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 154)) usBlkRLoStore := usBlkRLoStore_at hcode
  have hoblSt : usSymRLoStore.res.obligs t2 := by
    simp only [Result.obligs, usSymRLoStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht2_19]
    refine ⟨narrAddr_valid (by omega) (by decide) (by decide), narrAddr_valid (by omega) (by decide) (by decide),
      narrAddr_valid (by omega) (by decide) (by decide)⟩
  have hstSt : Steps image _ 10 10 _ := Steps.of_eq (symRun_reloc usSymRLoStore usIndepRLoStore hsubSt t2 ht2pc hoblSt) rfl rfl
  set t := usSymRLoStore.res.st.toState t2 (usSymRLoStore.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 154) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (if i + 1 < 177 then 4 * 131 else 4 * 164) := by
    simp only [ht, SymState.toState_pc, usSymRLoStore.res, E.eval, BinOp.eval, CmpOp.eval, ht2_8, ht2_18]
    rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
    by_cases hi' : i + 1 < 177
    · simp only [hi', decide_true, ↓reduceIte]; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 154)) 0xffffffffffffffa4#64
    · simp only [hi', decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 154)) (BitVec.ofNat 64 (4 * 10))
  have ht8 : t.getReg .x8 = BitVec.ofNat 64 (i + 1) := by
    simp only [ht, SymState.toState_getReg, usSymRLoStore.res, RegFile.get, E.eval, BinOp.eval, ht2_8, bv_ofNat_add]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 (rloBitPos (i + 1)) := by
    simp only [ht, SymState.toState_getReg, usSymRLoStore.res, RegFile.get, E.eval, BinOp.eval, ht2_9, ht2_20, bv_ofNat_add]
    rw [rloBitPos_step hi, Nat.add_assoc]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [ht, SymState.toState_getReg, usSymRLoStore.res, RegFile.get, E.eval, ht2_18]
  have hregsSt : RegsPreserved usBodyClob t2 t := SymState.regsPreserved usPresRLoStore t2 _
  have hmemSt : MemEqOutside [(0x2000, 0x3640)] t2 t := SymState.memEqOutside t2 _ (by
    intro kv hkv addr had
    have h1 := had (0x2000, 0x3640) List.mem_cons_self
    simp only [usSymRLoStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, ht2_19]; exact hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega)))
  have hmem01' : MemEqOutside [(0x2000, 0x3640)] s s1 := fun a _ => hmem01 a
  have hmemAll : MemEqOutside [(0x2000, 0x3640)] s t :=
    (((((hmem01'.trans (fun a _ => hmem1 a)).trans hmemBr1).trans
      (fun a _ => hmemBr a)).trans (fun a _ => hmemHi a)).trans (fun a _ => hmem2 a)).trans hmemSt
  have ht2_lo1 : ∀ j < 64, (t2.getReg .x12).getLsbD j =
      (decide (j < rloSh i) && (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD (rloBitPos i + 64 + j)) := by
    intro j hj; rw [ht2bits j hj]; by_cases hjsh : j < rloSh i
    · simp only [hjsh, decide_true, Bool.true_and]
      rw [readBuffer_sig_getLsbD s0 (by unfold S_BYTES at hpos_bd ⊢; omega)]
      exact memEq_sigBit (hmem0.trans (memEq_narr_to_body (fun a ha => by
        rw [hmemHi a, hmemBr a, hmemBr1 a ha, hmem1 a, hmem01 a]))) (by unfold S_BYTES at hpos_bd ⊢; omega)
    · simp [hjsh]
  have hk_sh : 64 < 64 + rloSh i ∧ 64 + rloSh i < 128 := by have := rloSh_bd i; omega
  have hsplit := extractLsb'_split_64 hk_sh.1 hk_sh.2 hpos_bd ht1_lo0
    (fun j hj => by simpa [show 64 + rloSh i - 64 = rloSh i by omega] using ht2_lo1 j hj)
  have hfit_parts : (if i < 5 then 141 else 67) * 2 ^ (64 + rloSh i) ≤ 2 ^ 129 := rlo_fit_parts i
  have hH_le : (if i < 5 then 141 else 67) ≤ 2 ^ 64 := rlo_hi_le i
  obtain ⟨en0, en1, en2⟩ := nodeOfParts_regs (sh := rloSh i) (rsh := rloRsh i) hfit_parts hH_le hk_sh.1
    (by omega) (by have := rloSh_add_rloRsh i; omega) hk_sh.2
    (t1.getReg .x12) (t2.getReg .x12) (by simpa using hsplit.1) hhi_lt
  have ht2_hi : t2.getMem (narrAddr i + 16#64) = BitVec.ofNat 64 hiVal := by
    rw [hmem2, hmemHi, hmemBr]
    simp only [hs2, SymState.toState_getMem, usSymRLoBr1.res, memEval, Addr.eval, E.eval, ht1_19]
    rw [if_neg (hne _ _ (by rw [BitVec.add_zero, narrAddr_off_toNat (by omega) (by decide), narrAddr_toNat (by omega)]; omega))]
    rw [hmem1, hmem01]; exact hhi_mem
  have hs2_lo0_mem : t2.getMem (narrAddr i) = t1.getReg .x12 := by
    rw [hmem2, hmemHi, hmemBr]
    simp only [hs2, SymState.toState_getMem, usSymRLoBr1.res, memEval, Addr.eval, E.eval, ht1_19,
      BitVec.add_zero, ite_true]
  have hsh_mod : (BitVec.ofNat 64 (rloSh i)).toNat % 64 = rloSh i := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hrsh_mod : (BitVec.ofNat 64 (rloRsh i)).toNat % 64 = rloRsh i := by
    have := rloRsh_bd i; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hnode : NodeAt t (narrAddr i)
      (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos i) (64 + rloSh i)) hiVal) := by
    rw [← hsplit.2]
    refine ⟨?_, ?_, ?_⟩
    · rw [en0]
      simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval, ht2_19]
      repeat' rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_toNat (by omega)]; omega))]
      exact hs2_lo0_mem
    · rw [en1]
      simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht2_19, ht2_20, ht2_hi, hsh_mod]
      repeat' rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
      rw [ite_true]
    · rw [en2]
      simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht2_19, ht2_21, ht2_hi, hrsh_mod]
      rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega)),
        ite_true]
  have hkeep : ∀ idx ≤ 177, idx ≠ i → ∀ off ≤ 24, off % 8 = 0 →
      t.getMem (narrAddr idx + BitVec.ofNat 64 off) = s.getMem (narrAddr idx + BitVec.ofNat 64 off) := by
    intro idx hidx hne_idx off hoff hal
    simp only [ht, SymState.toState_getMem, usSymRLoStore.res, memEval, Addr.eval, E.eval, BinOp.eval, ht2_19]
    repeat' rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat hidx hoff, narrAddr_off_toNat (by omega) (by decide)]; omega))]
    rw [hmem2, hmemHi, hmemBr]
    simp only [hs2, SymState.toState_getMem, usSymRLoBr1.res, memEval, Addr.eval, E.eval, ht1_19]
    rw [if_neg (hne _ _ (by rw [BitVec.add_zero, narrAddr_off_toNat hidx hoff, narrAddr_toNat (by omega)]; omega))]
    rw [hmem1, hmem01]
  have hregsAll : RegsPreserved usBodyClob s t :=
    ((((((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsBr1 (fun _ h => h) (fun _ h => h)).trans
      hregsBr (fun _ h => h) (fun _ h => h)).trans hregsHi (fun _ h => h) (fun _ h => h)).trans
      hregs2 (fun _ h => h) gb_sub_body).trans hregsSt (fun _ h => h) (fun _ h => h))
  refine ⟨t, 5 + k1 + 4 + kbr + 2 + k2 + 10, by rw [rloBudget_eq]; omega,
    Steps.of_eq ((((((hst0.trans hgb1).trans hstBr1).trans hstBr).trans hstHi).trans hgb2).trans hstSt) (by omega) (by omega),
    htpc, ht8, ht9, ht18, hnode, hregsAll, hmemAll, hkeep⟩

def rloRemBudget (i : Nat) : Nat :=
  if i < 5 then (5 - i) * 60 + 132 * 61 + 40 * 62
  else if i < 137 then (137 - i) * 61 + 40 * 62
  else (177 - i) * 62

theorem rloRemBudget_step {i : Nat} (hi : i < 177) :
    rloBudget i + rloRemBudget (i + 1) = rloRemBudget i := by
  unfold rloBudget rloRemBudget
  split_ifs with h1 h2 h3 h4 h5 h6 <;> omega

theorem ofParts_extract_congr {sig : Bytes S_BYTES} {p₁ p₂ k₁ k₂ h₁ h₂ : Nat}
    (hp : p₁ = p₂) (hk : k₁ = k₂) (hh : h₁ = h₂) :
    ofParts (sig.extractLsb' p₁ k₁) h₁ = ofParts (sig.extractLsb' p₂ k₂) h₂ := by
  subst hp; subst hk; subst hh; rfl

theorem rlo_node_eq_sig (sig : Bytes S_BYTES) (ds : List Nat) (i : Nat) (_hi : i < 177) :
    ofParts (sig.extractLsb' (rloBitPos i) (64 + rloSh i)) (ds.getD (4 + i) 0) =
      if _hi5 : i < 5 then
        slotOfParts (sig.extractLsb' (1258 + 121 * i) 121) (ds.getD (4 + i) 0)
      else if _hi137 : i < 137 then
        chainOfParts (sig.extractLsb' (1863 + 122 * (i - 5)) 122) (ds.getD (9 + (i - 5)) 0)
      else
        merkleOfParts (sig.extractLsb' (17967 + 121 * (i - 137)) 121) (ds.getD (141 + (i - 137)) 0) := by
  by_cases h5 : i < 5
  · have hb : rloBitPos i = 1258 + 121 * i := by unfold rloBitPos; rw [if_pos h5]
    have hs : 64 + rloSh i = 121 := by unfold rloSh; rw [if_pos h5]
    rw [dif_pos h5]
    exact ofParts_extract_congr hb hs rfl
  · by_cases h137 : i < 137
    · have hb : rloBitPos i = 1863 + 122 * (i - 5) := by unfold rloBitPos; rw [if_neg h5, if_pos h137]
      have hs : 64 + rloSh i = 122 := by unfold rloSh; rw [if_neg h5, if_pos h137]
      have hd : 4 + i = 9 + (i - 5) := by omega
      rw [dif_neg h5, dif_pos h137]
      exact ofParts_extract_congr hb hs (congrArg (fun k => ds.getD k 0) hd)
    · have hb : rloBitPos i = 17967 + 121 * (i - 137) := by unfold rloBitPos; rw [if_neg h5, if_neg h137]
      have hs : 64 + rloSh i = 121 := by unfold rloSh; rw [if_neg h5, if_neg h137]
      have hd : 4 + i = 141 + (i - 137) := by omega
      rw [dif_neg h5, dif_neg h137]
      exact ofParts_extract_congr hb hs (congrArg (fun k => ds.getD k 0) hd)

theorem us_rlo_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 : MachineState) (ds : List Nat)
    (hds5 : ∀ i < 5, ds.getD (4 + i) 0 < 141)
    (hds67 : ∀ i, 5 ≤ i → i < 177 → ds.getD (4 + i) 0 < 67) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 177) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 131) →
      s.getReg .x8 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 (rloBitPos i) →
      s.getReg .x18 = BitVec.ofNat 64 177 →
      MemEqOutside unpackBodyRanges s0 s →
      (∀ idx < i, NodeAt s (narrAddr idx)
        (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos idx) (64 + rloSh idx)) (ds.getD (4 + idx) 0))) →
      (∀ idx, i ≤ idx → idx < 177 →
        s.getMem (narrAddr idx + 16#64) = BitVec.ofNat 64 (ds.getD (4 + idx) 0)) →
      ∃ t : MachineState, ∃ steps, steps ≤ rloRemBudget i ∧ Steps image s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 164) ∧
        t.getReg .x9 = BitVec.ofNat 64 22807 ∧
        (∀ idx < 177, NodeAt t (narrAddr idx)
          (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos idx) (64 + rloSh idx)) (ds.getD (4 + idx) 0))) ∧
        (∀ off ≤ 24, off % 8 = 0 →
          t.getMem (narrAddr 177 + BitVec.ofNat 64 off) = s.getMem (narrAddr 177 + BitVec.ofNat 64 off)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside [(0x2000, 0x3640)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hdone hhi
    have hi : i = 176 := by omega
    subst hi
    have hhi_lt : ds.getD (4 + 176) 0 < (if 176 < 5 then 141 else 67) := by
      simpa using hds67 176 (by decide) (by decide)
    obtain ⟨t, k, hk, hst, htpc, _, ht9, _, hnode, hregs, hmem, hkeep⟩ :=
      us_rlo_step hcode hgb s0 s 176 (by decide) hpc hx8 hx9 hx18 hmem0 (ds.getD (4 + 176) 0) hhi_lt
        (hhi 176 (by decide) (by decide))
    refine ⟨t, k, by unfold rloRemBudget at *; simpa [rloBudget] using hk, hst, by simpa using htpc,
      by simpa [rloBitPos] using ht9, fun idx hidx => ?_, hkeep 177 (le_refl 177) (by decide), hregs, hmem⟩
    by_cases h176 : idx = 176
    · subst h176; exact hnode
    · have := hdone idx (by omega)
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hkeep idx (by omega) h176 0 (by decide) (by decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
        exact h0.trans this.1
      · exact (hkeep idx (by omega) h176 8 (by decide) (by decide)).trans this.2.1
      · exact (hkeep idx (by omega) h176 16 (by decide) (by decide)).trans this.2.2
  | succ rem ih =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hdone hhi
    have hi176 : i + 1 < 177 := by omega
    have hi177 : i < 177 := by omega
    have hhi_lt : ds.getD (4 + i) 0 < (if i < 5 then 141 else 67) := by
      by_cases h5 : i < 5
      · simpa [h5] using hds5 i h5
      · simpa [h5] using hds67 i (by omega) hi177
    obtain ⟨s1, k1, hk1, hst1, hs1pc, hs1_8, hs1_9, hs1_18, hnode, hregs1, hmem1, hkeep⟩ :=
      us_rlo_step hcode hgb s0 s i hi177 hpc hx8 hx9 hx18 hmem0 (ds.getD (4 + i) 0) hhi_lt (hhi i (le_refl i) hi177)
    have hs1pc' : s1.pc = base + BitVec.ofNat 64 (4 * 131) := by simpa [hi176] using hs1pc
    have hdone1 : ∀ idx < i + 1, NodeAt s1 (narrAddr idx)
        (ofParts ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' (rloBitPos idx) (64 + rloSh idx)) (ds.getD (4 + idx) 0)) := by
      intro idx hidx
      by_cases hki : idx = i
      · subst hki; exact hnode
      · have := hdone idx (by omega)
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hkeep idx (by omega) hki 0 (by decide) (by decide)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
          exact h0.trans this.1
        · exact (hkeep idx (by omega) hki 8 (by decide) (by decide)).trans this.2.1
        · exact (hkeep idx (by omega) hki 16 (by decide) (by decide)).trans this.2.2
    have hhi1 : ∀ idx, i + 1 ≤ idx → idx < 177 →
        s1.getMem (narrAddr idx + 16#64) = BitVec.ofNat 64 (ds.getD (4 + idx) 0) := fun idx h1 h2 =>
      (hkeep idx (by omega) (by omega) 16 (by decide) (by decide)).trans (hhi idx (by omega) h2)
    obtain ⟨t, ktail, hktail, hstTail, htpc, ht9, hnodes, hkeepTail177, hregsTail, hmemTail⟩ :=
      ih (i + 1) (by omega) s1 hs1pc' hs1_8 hs1_9 hs1_18 (hmem0.trans (memEq_narr_to_body hmem1)) hdone1 hhi1
    exact ⟨t, k1 + ktail, by rw [← rloRemBudget_step hi177]; omega,
      Steps.of_eq (hst1.trans hstTail) (by omega) (by omega), htpc, ht9, hnodes,
      fun off hoff hal => (hkeepTail177 off hoff hal).trans (hkeep 177 (le_refl 177) (by omega) off hoff hal),
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h), hmem1.trans hmemTail⟩

theorem us_stage8 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 164))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 22807)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s) :
    ∃ t : MachineState, ∃ k, k ≤ 23 ∧ Steps image s k k t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 171) ∧
      t.getReg .x10 = (if (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 = false then 0#64 else 1#64) ∧
      RegsPreserved usBodyClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 164)) usBlkPad0 := usBlkPad0_at hcode
  have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymPad0 usIndepPad0 hsub0 s hpc trivial) rfl rfl
  set s1 := usSymPad0.res.st.toState s (usSymPad0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 164) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 166) := by
    simp only [hs1, SymState.toState_pc, usSymPad0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 164)) (BitVec.ofNat 64 (4 * 2))
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 22807 := by
    simp only [hs1, SymState.toState_getReg, usSymPad0.res, RegFile.get, E.eval, hx9]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 1 := by
    simp only [hs1, SymState.toState_getReg, usSymPad0.res, RegFile.get, E.eval]
  have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresPad0 s _
  have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemPad0 s _
  obtain ⟨t1, k1, hk1, hgb1, ht1pc, ht1bits, hregs1, hmem1⟩ :=
    us_call_getBits hcode hgb 166 (by decide) 0xd25ff0ef#32 (BitVec.ofNat 21 0x1ffd24)
      rfl decode_jal_166 (by decide) s1 hs1pc 22807 1 (by decide) (by decide) (by decide) hs1_10 hs1_11
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 167)) usBlkPadBr := usBlkPadBr_at hcode
  have hstBr : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymPadBr usIndepPadBr hsubBr t1 ht1pc trivial) rfl rfl
  set s2 := usSymPadBr.res.st.toState t1 (usSymPadBr.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 167) - 0x1000#64)) with hs2
  have hregsBr : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresPadBr t1 _
  have hmemBr : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemPadBr t1 _
  have hpad_bit : SigBit s1 22807 = (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 := by
    rw [readBuffer_sig_getLsbD s0 (by unfold S_BYTES; decide)]
    exact memEq_sigBit (hmem0.trans (fun a _ => hmem01 a)) (by unfold S_BYTES; decide)
  by_cases hpad : (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 = false
  · have ht1_12 : t1.getReg .x12 = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [ht1bits j hj]; cases j with
      | zero => simp [hpad_bit, hpad]
      | succ j => simp
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 168) := by
      simp only [hs2, SymState.toState_pc, usSymPadBr.res, E.eval, CmpOp.eval, ht1_12]
      norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 167)) (BitVec.ofNat 64 (4 * 1))
    have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) usBlkOk := usBlkOk_at hcode
    have hstOk : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymOk usIndepOk hsubOk s2 hs2pc trivial) rfl rfl
    set t := usSymOk.res.st.toState s2 (usSymOk.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 168) - 0x1000#64)) with ht
    refine ⟨t, 2 + k1 + 1 + 2, by omega, Steps.of_eq (((hst0.trans hgb1).trans hstBr).trans hstOk) (by omega) (by omega),
      ?_, ?_,
      ((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsBr (fun _ h => h) (fun _ h => h)).trans
        (SymState.regsPreserved usPresOk s2 _) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil usMemOk s2 _ a, hmemBr a, hmem1 a, hmem01 a]⟩
    · simp only [ht, SymState.toState_pc, usSymOk.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 168)) (BitVec.ofNat 64 (4 * 3))
    · rw [if_pos hpad]; simp only [ht, SymState.toState_getReg, usSymOk.res, RegFile.get, E.eval]
  · have htrue : (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 = true := by
      cases hb : (readBuffer s0 LAYOUT_SIG S_BYTES).getLsbD 22807 <;> simp_all
    have hne0 : (t1.getReg .x12 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have hb0 := congrArg (fun w : Word => w.getLsbD 0) heq
      rw [ht1bits 0 (by decide), hpad_bit, htrue] at hb0; simp at hb0
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
      rw [hs2]; dsimp only [SymState.toState_pc, usSymPadBr.res]
      rw [show E.eval t1 (E.ite CmpOp.ne (.reg .x12) (.c 0#64) (.c 4108#64) (.c 4100#64)) = 4108#64 from by
        simp only [E.eval, CmpOp.eval, hne0, ↓reduceIte]]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 167)) (BitVec.ofNat 64 (4 * 3))
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usBlkFail := usBlkFail_at hcode
    have hstF : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFail usIndepFail hsubF s2 hs2pc trivial) rfl rfl
    set t := usSymFail.res.st.toState s2 (usSymFail.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64)) with ht
    refine ⟨t, 2 + k1 + 1 + 1, by omega, Steps.of_eq (((hst0.trans hgb1).trans hstBr).trans hstF) (by omega) (by omega),
      ?_, ?_,
      ((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregsBr (fun _ h => h) (fun _ h => h)).trans
        (SymState.regsPreserved usPresFail s2 _) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil usMemFail s2 _ a, hmemBr a, hmem1 a, hmem01 a]⟩
    · simp only [ht, SymState.toState_pc, usSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 170)) (BitVec.ofNat 64 (4 * 1))
    · rw [if_neg hpad]; simp only [ht, SymState.toState_getReg, usSymFail.res, RegFile.get, E.eval]


end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
