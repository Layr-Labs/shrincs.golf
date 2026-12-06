import ShrincsGolfCandidate.F5_2871.Machine.Pack2Nodes

/-!
# F5_2871 `sym_horner` (radix-155 top-symbol Horner accumulation, `Pack2Horner.lean`)

Proves `SG_CODE_sym_horner` (`0x29d8#64`, 17 insns): for `idx = hi` down to `lo`,
`a1 := a1 * 155 + sym(idx)`, where `sym(idx) = 5 * (hi_word >> (idx < 135 ? 57 : 56)) + quint` is the
radix-155 top symbol of NARR node `idx`. Under `NodesValid`, `sym(idx)` is `Wire.sigSym`.

Exports `p2Sym`, `symHornerClob`, `symHorner_spec`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.Pack2

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 BigOperators
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.Top39
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Images
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Machine.CommonSub
open ShrincsGolfCandidate.F5_2871.Machine.SigCodec

set_option maxRecDepth 8000
set_option exponentiation.threshold 4096
set_option linter.unusedSimpArgs false

/-- The radix-155 top symbol of flat node `k` (`0` outside `0..176`). -/
def p2Sym (s : Sig) (k : Nat) : Nat :=
  if h : k < N_NODES then (sigSym s ⟨k, h⟩).val else 0

theorem p2Sym_lt (s : Sig) (k : Nat) : p2Sym s k < 155 := by
  unfold p2Sym; split
  · exact (sigSym s _).isLt
  · decide

/-- The raw radix-160 top symbol `5 * top5 + quint` the machine computes for flat node `k`
(equal to `p2Sym` under `NodesValid`). -/
def p2SymRaw (s : Sig) (k : Nat) : Nat :=
  if h : k < N_CHAIN then topC (sigChainNode s ⟨k, h⟩)
  else if h' : k < N_NODES then
    topM (sigMerkleNode s ⟨k - N_CHAIN, by simp only [N_NODES, N_CHAIN, N_MERKLE] at *; omega⟩)
  else 0

theorem topC_le159 (n : NodeC) : topC n ≤ 159 := by
  unfold topC
  have h1 : n.2.1.toNat / 2 ^ 57 < 32 := Nat.div_lt_of_lt_mul (by have := n.2.1.isLt; omega)
  have h2 := n.2.2.isLt
  omega

theorem topM_le159 (n : NodeM) : topM n ≤ 159 := by
  unfold topM
  have h1 : n.2.1.toNat / 2 ^ 56 < 32 := Nat.div_lt_of_lt_mul (by have := n.2.1.isLt; omega)
  have h2 := n.2.2.isLt
  omega

theorem p2SymRaw_le (s : Sig) (k : Nat) : p2SymRaw s k ≤ 159 := by
  unfold p2SymRaw
  split
  · exact topC_le159 _
  · split
    · exact topM_le159 _
    · omega

theorem p2SymRaw_eq (s : Sig) (hnv : NodesValid s) (k : Nat) (hk : k < N_NODES) : p2SymRaw s k = p2Sym s k := by
  unfold p2SymRaw p2Sym sigSym
  rw [dif_pos hk]
  dsimp only
  split
  · rename_i h
    exact (Nat.mod_eq_of_lt (nodesValid_chain s hnv ⟨k, h⟩)).symm
  · exact (Nat.mod_eq_of_lt (nodesValid_merkle s hnv _)).symm

private def shBlk0 : List (BitVec 32) := SG_CODE_sym_horner.take 1
private def shBlkLoop : List (BitVec 32) := (SG_CODE_sym_horner.drop 1).take 15

shrincs_block shSym0 := symRun {} shBlk0 0x1000#64 3
shrincs_block shSymLoop := symRun {} shBlkLoop 0x1000#64 20

private theorem shIndep0 : allPcIndep shBlk0 = true := by decide
private theorem shIndepLoop : allPcIndep shBlkLoop = true := by decide
private theorem shMemNil0 : shSym0.res.st.mem = [] := rfl
private theorem shMemNilLoop : shSymLoop.res.st.mem = [] := rfl

theorem bv_succ_add_neg1' (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 n := by
  rw [show BitVec.ofNat 64 (n + 1) = BitVec.ofNat 64 n + 1#64 from (bv_ofNat_add n 1).symm,
    BitVec.add_assoc, show (1#64 : Word) + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]

theorem bv_ofNat_slt_ofNat (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).slt (BitVec.ofNat 64 b) = decide (a < b) := by
  have h1 : (BitVec.ofNat 64 a).toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
  have h2 : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, bv_ofNat_toNat_of_lt (by omega), if_pos (by omega)]
  by_cases h : a < b
  · rw [decide_eq_true h, BitVec.slt_iff_toInt_lt, h1, h2]; omega
  · rw [decide_eq_false h, Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, h1, h2]; omega

/-- After `addi a2, a2, -1` the loop exits iff `a2 < lo` (signed), i.e. iff the decremented index was `lo`. -/
theorem bv_pred_slt_self (lo : Nat) (hlo : lo < 2 ^ 63) :
    (BitVec.ofNat 64 lo + 0xffffffffffffffff#64).slt (BitVec.ofNat 64 lo) = true := by
  cases lo with
  | zero => decide
  | succ k => rw [bv_succ_add_neg1', bv_ofNat_slt_ofNat k (k + 1) (by omega) hlo]; simp

private theorem sym_word_eq (w q : Word) (k : Nat) (hk : k < 64) (hw : w.toNat < 2 ^ (k + 5)) (hq : q.toNat < 5) :
    w >>> k + (w >>> k) <<< 2 + q = BitVec.ofNat 64 (5 * (w.toNat / 2 ^ k) + q.toNat) := by
  have hd : w.toNat / 2 ^ k < 32 := Nat.div_lt_of_lt_mul (by rw [pow_add] at hw; simpa [mul_comm] using hw)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  generalize w.toNat / 2 ^ k = d at *
  omega

private theorem sh_addr (cur off : Nat) (hcur : cur < 177) (hoff : off < 32) :
    BitVec.ofNat 64 cur <<< ((5#64 : Word).toNat % 64) + BitVec.ofNat 64 (8192 + off) =
      ADDR_NARR + BitVec.ofNat 64 (32 * cur + off) := by
  rw [show (5#64 : Word).toNat % 64 = 5 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ADDR_NARR]
  omega

private theorem bv_mul155_add (acc v : Nat) (h : acc * 155 + v < 2 ^ 64) :
    BitVec.ofNat 64 acc * 155#64 + BitVec.ofNat 64 v = BitVec.ofNat 64 (acc * 155 + v) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The machine's symbol computation on NARR node `cur` (`5 * top5 + quint`) is `p2Sym` under `NodesValid`. -/
private theorem sh_sym_word (sig : Sig) (s : MachineState) (hsig : SigInMem s sig)
    (cur : Nat) (hcur : cur < 177) :
    s.getMem (BitVec.ofNat 64 cur <<< ((5#64 : Word).toNat % 64) + 8200#64) >>>
        (((if (BitVec.ofNat 64 cur).ult 135#64 = true then 1 else 0) + 56#64 : Word).toNat % 64) +
      s.getMem (BitVec.ofNat 64 cur <<< ((5#64 : Word).toNat % 64) + 8200#64) >>>
        (((if (BitVec.ofNat 64 cur).ult 135#64 = true then 1 else 0) + 56#64 : Word).toNat % 64) <<< ((2#64 : Word).toNat % 64) +
      s.getMem (BitVec.ofNat 64 cur <<< ((5#64 : Word).toNat % 64) + 8208#64) =
    BitVec.ofNat 64 (p2SymRaw sig cur) := by
  rw [show (5#64 : Word).toNat % 64 = 5 from rfl, show (2#64 : Word).toNat % 64 = 2 from rfl]
  have ha8 : BitVec.ofNat 64 cur <<< 5 + 8200#64 = ADDR_NARR + BitVec.ofNat 64 (32 * cur + 8) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ADDR_NARR]
    omega
  have ha16 : BitVec.ofNat 64 cur <<< 5 + 8208#64 = ADDR_NARR + BitVec.ofNat 64 (32 * cur + 16) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ADDR_NARR]
    omega
  have hult : (BitVec.ofNat 64 cur).ult 135#64 = decide (cur < 135) := by
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
  rw [ha8, ha16, hult]
  by_cases hc : cur < 135
  · have hn := hsig.1 ⟨cur, hc⟩
    simp only [hc, decide_true, ↓reduceIte, show ((1 : Word) + 56#64).toNat % 64 = 57 from rfl]
    set nd := sigChainNode sig ⟨cur, hc⟩ with hnd
    have hz : (nd.2.1.zeroExtend 64).toNat = nd.2.1.toNat := by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide))
    rw [hn.2.1, hn.2.2, sym_word_eq (nd.2.1.zeroExtend 64) (quint64 nd.2.2) 57 (by decide)
      (by rw [hz]; exact (BitVec.isLt _)) (by rw [quint64_toNat]; exact Fin.isLt _)]
    unfold p2SymRaw
    rw [dif_pos (show cur < N_CHAIN from hc)]
    rw [← hnd, quint64_toNat, hz]
    rfl
  · have hj : cur - 135 < N_MERKLE := by show cur - 135 < 42; omega
    have hn := hsig.2.1 ⟨cur - 135, hj⟩
    have hidx : N_CHAIN + (cur - 135) = cur := by show 135 + (cur - 135) = cur; omega
    simp only [hidx] at hn
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, show ((0 : Word) + 56#64).toNat % 64 = 56 from rfl]
    set nd := sigMerkleNode sig ⟨cur - 135, hj⟩ with hnd
    have hz : (nd.2.1.zeroExtend 64).toNat = nd.2.1.toNat := by
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide))
    rw [hn.2.1, hn.2.2, sym_word_eq (nd.2.1.zeroExtend 64) (quint64 nd.2.2) 56 (by decide)
      (by rw [hz]; exact (BitVec.isLt _)) (by rw [quint64_toNat]; exact Fin.isLt _)]
    unfold p2SymRaw
    rw [dif_neg (show ¬ cur < N_CHAIN from hc), dif_pos (show cur < N_NODES by show cur < 177; omega)]
    rw [← hnd, quint64_toNat, hz]
    rfl

private theorem sh_loop (sig : Sig) (lo : Nat) :
    ∀ (n acc : Nat) (s : MachineState), lo + n < 177 → (acc + 2) * 155 ^ (n + 1) ≤ 2 ^ 64 →
      s.pc = SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1) →
      SigInMem s sig →
      s.getReg .x11 = BitVec.ofNat 64 acc →
      s.getReg .x12 = BitVec.ofNat 64 (lo + n) →
      s.getReg .x13 = BitVec.ofNat 64 lo →
      s.getReg .x28 = 155#64 →
      ∃ t,
        Steps signImage s (15 * (n + 1)) (18 * (n + 1)) t ∧
        t.pc = SG_PC_sym_horner + BitVec.ofNat 64 (4 * 16) ∧
        t.getReg .x11 = BitVec.ofNat 64 (acc * 155 ^ (n + 1) + ∑ m : Fin (n + 1), p2SymRaw sig (lo + m.val) * 155 ^ m.val) ∧
        t.getReg .x12 = BitVec.ofNat 64 lo + 0xffffffffffffffff#64 ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x12] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro n
  induction n with
  | zero =>
    intro acc s hcur hacc hpc hsig h11 h12 h13 h28
    have hobl : shSymLoop.res.obligs s := by
      simp only [Result.obligs, shSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h12]
      rw [show (8200#64 : Word) = BitVec.ofNat 64 (8192 + 8) from rfl, show (8208#64 : Word) = BitVec.ofNat 64 (8192 + 16) from rfl,
        sh_addr _ 8 (by omega) (by decide), sh_addr _ 16 (by omega) (by decide)]
      refine ⟨?_, ?_⟩ <;> (apply accessValid_of_nat <;>
        (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have hsub : CodeAt signImage (SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1)) shBlkLoop := by
      exact CodeAt.sub codeAt_SG_sym_horner 1 15 (by decide)
    have hst := symRun_reloc shSymLoop shIndepLoop hsub s hpc hobl
    set s1 := shSymLoop.res.st.toState s (shSymLoop.res.pc.eval s + ((SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x6, .x7, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil shMemNilLoop s _
    have hsym := sh_sym_word sig s hsig lo (by omega)
    have hsym_lt := p2SymRaw_le sig lo
    have hacc' : acc * 155 + 310 ≤ 2 ^ 64 := by simpa [Nat.add_mul] using hacc
    refine ⟨s1, Steps.of_eq hst (by simp [shSymLoop.res]) (by simp [shSymLoop.res]), ?_, ?_, ?_, hreg1, hmem1⟩
    · rw [hs1, SymState.toState_pc]
      simp only [shSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13, Nat.add_zero, bv_pred_slt_self lo (by omega)]
      rfl
    · rw [hs1, SymState.toState_getReg]
      simp only [shSymLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h11, h12, h28, Nat.add_zero]
      rw [hsym, bv_mul155_add _ _ (by omega)]
      simp [Fin.sum_univ_one]
    · rw [hs1, SymState.toState_getReg]
      simp only [shSymLoop.res, RegFile.get, E.eval, BinOp.eval, h12, Nat.add_zero]
  | succ n ih =>
    intro acc s hcur hacc hpc hsig h11 h12 h13 h28
    have hobl : shSymLoop.res.obligs s := by
      simp only [Result.obligs, shSymLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h12]
      rw [show (8200#64 : Word) = BitVec.ofNat 64 (8192 + 8) from rfl, show (8208#64 : Word) = BitVec.ofNat 64 (8192 + 16) from rfl,
        sh_addr _ 8 (by omega) (by decide), sh_addr _ 16 (by omega) (by decide)]
      refine ⟨?_, ?_⟩ <;> (apply accessValid_of_nat <;>
        (simp only [ADDR_NARR, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
    have hsub : CodeAt signImage (SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1)) shBlkLoop := by
      exact CodeAt.sub codeAt_SG_sym_horner 1 15 (by decide)
    have hst := symRun_reloc shSymLoop shIndepLoop hsub s hpc hobl
    set s1 := shSymLoop.res.st.toState s (shSymLoop.res.pc.eval s + ((SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1)) - 0x1000#64)) with hs1
    have hreg1 : RegsPreserved [.x5, .x6, .x7, .x11, .x12] s s1 := SymState.regsPreserved (by decide) s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil shMemNilLoop s _
    have hsym := sh_sym_word sig s hsig (lo + (n + 1)) (by omega)
    have hsym_lt := p2SymRaw_le sig (lo + (n + 1))
    set acc' := acc * 155 + p2SymRaw sig (lo + (n + 1)) with hacc'_def
    have hpow : 155 ^ (n + 1 + 1) = 155 * 155 ^ (n + 1) := by rw [pow_succ']
    have hacc1 : (acc' + 2) * 155 ^ (n + 1) ≤ 2 ^ 64 := by
      have h1 : acc' + 2 ≤ (acc + 2) * 155 := by rw [hacc'_def]; omega
      calc (acc' + 2) * 155 ^ (n + 1) ≤ (acc + 2) * 155 * 155 ^ (n + 1) := Nat.mul_le_mul_right _ h1
        _ = (acc + 2) * 155 ^ (n + 1 + 1) := by rw [hpow]; ring
        _ ≤ 2 ^ 64 := hacc
    have hacc_lt : acc * 155 + 310 ≤ 2 ^ 64 := by
      have h1 : 155 ≤ 155 ^ (n + 1) := Nat.le_self_pow (by omega) _
      have h2 : (acc + 2) * 155 ≤ (acc + 2) * 155 ^ (n + 1) := Nat.mul_le_mul_left _ h1
      have h3 : (acc + 2) * 155 ^ (n + 1) ≤ (acc + 2) * 155 ^ (n + 1 + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      have h4 := le_trans h2 (le_trans h3 hacc)
      omega
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 acc' := by
      rw [hs1, SymState.toState_getReg]
      simp only [shSymLoop.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, h11, h12, h28]
      rw [hsym, bv_mul155_add _ _ (by omega)]
    have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 (lo + n) := by
      rw [hs1, SymState.toState_getReg]
      simp only [shSymLoop.res, RegFile.get, E.eval, BinOp.eval, h12]
      rw [show lo + (n + 1) = (lo + n) + 1 by omega, bv_succ_add_neg1']
    have hs1_pc : s1.pc = SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1) := by
      rw [hs1, SymState.toState_pc]
      simp only [shSymLoop.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13]
      rw [show lo + (n + 1) = (lo + n) + 1 by omega, bv_succ_add_neg1',
        bv_ofNat_slt_ofNat (lo + n) lo (by omega) (by omega), decide_eq_false (by omega)]
      rfl
    have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmem1 a) (fun _ h => by cases h)
    obtain ⟨t, hstT, htpc, ht11, ht12, hregT, hmemT⟩ :=
      ih acc' s1 (by omega) hacc1 hs1_pc hsig1 hs1_11 hs1_12
        (by rw [hreg1 .x13 (by decide), h13]) (by rw [hreg1 .x28 (by decide), h28])
    refine ⟨t, Steps.of_eq (hst.trans hstT) (by simp [shSymLoop.res]; omega) (by simp [shSymLoop.res]; omega),
      htpc, ?_, ht12, hreg1.trans hregT (fun _ h => h) (fun _ h => h), fun a => (hmemT a).trans (hmem1 a)⟩
    rw [ht11]; apply congrArg (BitVec.ofNat 64)
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hacc'_def]
    rw [hpow]
    ring

def symHornerClob : List Reg := [.x5, .x6, .x7, .x11, .x12, .x28]

/-- Full specification of `sym_horner` (`SG_CODE_sym_horner`, 17 insns): Horner accumulation of the radix-155
top symbols of NARR nodes `hi` down to `lo` into `a1` (raw symbols; `p2SymRaw = p2Sym` under `NodesValid`). -/
theorem symHorner_spec (sig : Sig) (s : MachineState) (hpc : s.pc = SG_PC_sym_horner)
    (hsig : SigInMem s sig) (acc hi lo : Nat) (hlo : lo ≤ hi) (hhi : hi < 177)
    (hacc : (acc + 2) * 155 ^ (hi - lo + 1) ≤ 2 ^ 64)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 acc) (h12 : s.getReg .x12 = BitVec.ofNat 64 hi)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 lo) :
    ∃ t,
      Steps signImage s (2 + 15 * (hi - lo + 1)) (2 + 18 * (hi - lo + 1)) t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (acc * 155 ^ (hi - lo + 1) +
        ∑ m : Fin (hi - lo + 1), p2SymRaw sig (lo + m.val) * 155 ^ m.val) ∧
      t.getReg .x12 = BitVec.ofNat 64 lo + 0xffffffffffffffff#64 ∧
      RegsPreserved symHornerClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt signImage SG_PC_sym_horner shBlk0 := by
    exact CodeAt.sub codeAt_SG_sym_horner 0 1 (by decide)
  have hst0 := symRun_reloc shSym0 shIndep0 hsub0 s hpc (by simp [Result.obligs, shSym0.res, Oblig.all])
  set s1 := shSym0.res.st.toState s (shSym0.res.pc.eval s + (SG_PC_sym_horner - 0x1000#64)) with hs1
  have hs1_pc : s1.pc = SG_PC_sym_horner + BitVec.ofNat 64 (4 * 1) := by
    rw [hs1, SymState.toState_pc]; simp only [shSym0.res, E.eval]; decide
  have hreg0 : RegsPreserved [.x28] s s1 := SymState.regsPreserved (by decide) s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil shMemNil0 s _
  have hsig1 : SigInMem s1 sig := SigInMem.of_memEqOutside (ranges := []) hsig (fun a _ => hmem0 a) (fun _ h => by cases h)
  obtain ⟨s2, hstL, hs2_pc, hs2_11, hs2_12, hregL, hmemL⟩ :=
    sh_loop sig lo (hi - lo) acc s1 (by omega) hacc hs1_pc hsig1
      (by rw [hreg0 .x11 (by decide), h11])
      (by rw [hreg0 .x12 (by decide), h12, show lo + (hi - lo) = hi by omega])
      (by rw [hreg0 .x13 (by decide), h13])
      (by rw [hs1, SymState.toState_getReg]; simp [shSym0.res, RegFile.get, E.eval])
  have hret := Steps.of_ret codeAt_SG_sym_horner 16 rfl s2 hs2_pc
  refine ⟨s2.setPC (s2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hst0.trans hstL).trans hret) (by simp [shSym0.res]; omega) (by simp [shSym0.res]; omega),
    ?_, by rw [MachineState.getReg_setPC]; exact hs2_11, by rw [MachineState.getReg_setPC]; exact hs2_12, ?_,
    fun a => by rw [MachineState.getMem_setPC, hmemL, hmem0]⟩
  · change s2.getReg .x1 &&& ~~~1#64 = _
    rw [hregL .x1 (by decide), hreg0 .x1 (by decide)]
  · intro r hr
    rw [MachineState.getReg_setPC, hregL r (fun hm => hr (reg_mem_of_subset rfl hm)),
      hreg0 r (fun hm => hr (reg_mem_of_subset rfl hm))]

end ShrincsGolfCandidate.F5_2871.Machine.Pack2
