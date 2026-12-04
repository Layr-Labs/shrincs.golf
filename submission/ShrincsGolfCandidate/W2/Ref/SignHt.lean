import ShrincsGolfCandidate.W2.Ref.SignBlocks
import ShrincsGolfCandidate.W2.Spec.Xmss

/-!
# Wave 2 Sign Hypertree Subroutines Refinement (`SignHt`)

Exact trace refinement and cycle bounds for `signImage`'s hypertree subroutines:
1. `exec_wotsChainSign` (`idx 585..626`) matching `wotsChainHarvest` / `wotsChain`
2. `exec_wotsLeafSign` (`idx 500..584`) matching `wotsLeafGen`
3. `exec_xmssTreeSign` (`idx 440..499`) matching `xmssTree`
-/

namespace ShrincsGolfCandidate.W2.Ref.SignHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.W2.Asm
open ShrincsGolfCandidate.W2.Spec
open ShrincsGolfCandidate.W2.Prog.Sign
open ShrincsGolfCandidate.W2.Ref.KeygenBlocks
open ShrincsGolfCandidate.W2.Ref.SignBlocks

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-! ### Shared lightweight helpers -/

theorem map_execute_steps {α : Type} {image : Image} {s t : MachineState} {steps cyc : Nat}
    (h : Steps image s steps cyc t) (fuel : Nat) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + steps) s =
      (fun r => k (r.charge cyc 0)) <$> Riscv.execute image fuel t := by
  rw [Steps.execute h fuel, Functor.map_map]

theorem map_execute_hash {α : Type} {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) (k : Execution → α) :
    k <$> Riscv.execute image (fuel + 1) s = (do
      let a ← HashSpec.query (hashInput s)
      (fun r => k (r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks)) <$>
        Riscv.execute image fuel (writeHash s a)) := by
  rw [execute_hash fuel hf ht0 hv, map_bind]
  refine bind_congr fun a => ?_
  rw [Functor.map_map]

theorem getMem_writeHash_2180 (s : MachineState) (ans : BitVec 256)
    (hdst : s.getReg a2 = 0x2180#64) :
    (writeHash s ans).getMem 0x2180#64 = ans.extractLsb' 0 64 ∧
    (writeHash s ans).getMem 0x2188#64 = ans.extractLsb' 64 64 ∧
    (writeHash s ans).getMem 0x2190#64 = ans.extractLsb' 128 64 ∧
    (writeHash s ans).getMem 0x2198#64 = ans.extractLsb' 192 64 := by
  have h := getMem_writeHash_word s ans (by rw [hdst]; decide)
  simpa only [hdst,
    show (0x2180#64 + 8#64 : Word) = 0x2188#64 by decide,
    show (0x2180#64 + 16#64 : Word) = 0x2190#64 by decide,
    show (0x2180#64 + 24#64 : Word) = 0x2198#64 by decide] using h

theorem getMem_writeHash_2180_frame (s : MachineState) (ans : BitVec 256) (a : Word)
    (hdst : s.getReg a2 = 0x2180#64) (hout : a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) :
    (writeHash s ans).getMem a = s.getMem a := by
  apply getMem_writeHash_frame s ans a <;> rw [hdst] <;>
  · intro h; subst h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hout; omega

theorem mask_even_ra (x : Word) (hx : x.toNat % 2 = 0) :
    (x + signExtend12 0#12) &&& ~~~1#64 = x := by
  have h0 : signExtend12 0#12 = 0#64 := by decide
  rw [h0, BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h1 : (1#64).getLsbD 0 = true := rfl
    have hx0 : x.getLsbD 0 = false := by simp [BitVec.getLsbD, Nat.testBit_zero, hx]
    rw [h1, hx0]; rfl
  | succ k =>
    have h1f : (1#64).getLsbD (k + 1) = false := by
      simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
      exact Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
    rw [h1f]; simp

theorem toNat_ofInt_neg (m : Nat) (hm : 0 < m) (hlt : m < 2 ^ 64) :
    (BitVec.ofInt 64 (-(m : Int))).toNat = 2 ^ 64 - m := by
  rw [BitVec.toNat_ofInt]
  have h1 : (-(m : Int)) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - m : Nat) : Int) := by
    have h2 : (-(m : Int)) = (-1 : Int) * ((2 ^ 64 : Nat) : Int) + ((2 ^ 64 - m : Nat) : Int) := by omega
    rw [h2, Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]; exact Int.toNat_natCast _

theorem sp_add_neg_toNat (spv c : Word) (m : Nat) (hc : c.toNat = 2 ^ 64 - m)
    (hlo : m ≤ spv.toNat) (hm : 0 < m) : (spv + c).toNat = spv.toNat - m := by
  rw [BitVec.toNat_add, hc]; have := spv.isLt; omega

theorem Result_toState_getMem (r : Result) (s : MachineState) (a : Word) :
    (r.toState s).getMem a = memEval s r.st.mem a := rfl

theorem memEval_cons_ne (s : MachineState) (p : Addr) (v : E) (rest : List (Addr × E))
    (a : Word) (hne : a.toNat ≠ (p.eval s).toNat) :
    memEval s ((p, v) :: rest) a = memEval s rest a := by
  simp only [memEval]; exact if_neg (fun h => hne (congrArg BitVec.toNat h))

theorem memEval_cons_eq (s : MachineState) (p : Addr) (v : E) (rest : List (Addr × E))
    (a : Word) (heq : a.toNat = (p.eval s).toNat) :
    memEval s ((p, v) :: rest) a = v.eval s := by
  simp only [memEval]; exact if_pos (BitVec.eq_of_toNat_eq heq)

theorem memEval_const_ne (s : MachineState) (c : Word) (v : E) (rest : List (Addr × E))
    (a : Word) (hne : a ≠ c) :
    memEval s (({ base := none, off := c }, v) :: rest) a = memEval s rest a := by
  simp only [memEval, Addr.eval]; exact if_neg hne

theorem memEval_const_eq (s : MachineState) (c : Word) (v : E) (rest : List (Addr × E))
    (a : Word) (heq : a = c) :
    memEval s (({ base := none, off := c }, v) :: rest) a = v.eval s := by
  simp only [memEval, Addr.eval]; exact if_pos heq

theorem readWords_eq_of_getElem (s : MachineState) (ws : List Word) (base : Word)
    (h : ∀ i (hi : i < ws.length), s.getMem (base + BitVec.ofNat 64 (8 * i)) = ws[i]) :
    s.readWords base ws.length = ws := by
  induction ws generalizing base with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, MachineState.readWords]
    have h0 := h 0 (Nat.zero_lt_succ _)
    simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h0
    rw [h0]
    congr 1
    apply ih (base + 8#64)
    intro i hi
    have haddr : base + 8#64 + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    rw [haddr]
    exact h (i + 1) (Nat.succ_lt_succ hi)

theorem calleeSaved_trans {s1 s2 s3 : MachineState}
    (h1 : CalleeSavedEq s1 s2) (h2 : CalleeSavedEq s2 s3) : CalleeSavedEq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem getElem_append3_mid {α : Type} (a b c : List α) (i : Nat)
    (h1 : a.length ≤ i) (h2 : i < a.length + b.length)
    (h : i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[i]'h = b[i - a.length]'(by omega) := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right h1]

theorem getElem_append3_right {α : Type} (a b c : List α) (i : Nat)
    (h1 : a.length + b.length ≤ i) (h : i < ((a ++ b) ++ c).length) :
    ((a ++ b) ++ c)[i]'h = c[i - (a.length + b.length)]'(by simp at h; omega) := by
  rw [List.getElem_append_right (by simp; omega)]; simp [List.length_append]

/-! ### Memory invariants for `SignHt` -/

/-- The 20 unpacked 6-bit WOTS digits stored at `WOTS_DIGITS = 0x2400..0x2413`. -/
def WotsDigitsMem (digs : Fin 20 → BitVec 6) (s : MachineState) : Prop :=
  ∀ j : Fin 20, s.getByte (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + j.val)) = (digs j).zeroExtend 8

/-- First `n` WOTS chain endpoints in `WOTS_PK = 0x2280..0x23BF`. -/
def WotsPkMemS (pks : Fin 20 → Bytes 16) (n : Nat) (s : MachineState) : Prop :=
  ∀ j : Fin 20, j.val < n →
    s.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val)) = lo64 (pks j) ∧
    s.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val + 8)) = hi64 (pks j)

/-- First `n` harvested WOTS signature elements in `SIGN_WOTS_SIG = 0x3000..0x313F`. -/
def WotsSigMem (wsig : Fin 20 → Bytes 16) (n : Nat) (s : MachineState) : Prop :=
  ∀ j : Fin 20, j.val < n →
    s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)) = lo64 (wsig j) ∧
    s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)) = hi64 (wsig j)

/-- Harvested XMSS auth path nodes `0 .. hp - 1` in `SIGN_XMSS_AUTH = 0x3140..`. -/
def XmssAuthMem {hp : Nat} (auth : Fin hp → Bytes 16) (s : MachineState) : Prop :=
  ∀ j : Fin hp,
    s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val)) = lo64 (auth j) ∧
    s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 0x140 + 16 * j.val + 8)) = hi64 (auth j)

/-- Addresses untouched by `procWotsChainSign` (except optionally `SIGN_WOTS_SIG[chainIdx]`). -/
def OutsideChainSign (chainIdx : Nat) (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) ∧
  (a.toNat < 0x2180 ∨ 0x21A0 ≤ a.toNat) ∧
  a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) ∧
  a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)

/-- Addresses untouched by `procXmssTreeSign` (preserving `msg`, `sk`, `sig`, `WOTS_DIGITS`,
`SIGN_FORS_TREE`, `SIGN_R..SIGN_TARGET_LEAF`, and caller stack `≥ spNat`). -/
def OutsideXmssSign (spNat : Nat) (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) ∧
  (a.toNat < 0x3000 ∨ 0x31D0 ≤ a.toNat) ∧
  a ≠ 0x3378#64 ∧
  (a.toNat < 0xF00000 ∨ spNat ≤ a.toNat)

/-- Stricter frame when `targetLeaf` is NOT in this XMSS subtree: also preserves
`SIGN_WOTS_SIG` (`0x3000..0x313F`) and `SIGN_XMSS_AUTH` (`0x3140..0x31CF`)! -/
def OutsideXmssNoHarv (spNat : Nat) (a : Word) : Prop :=
  (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) ∧
  a ≠ 0x3378#64 ∧
  (a.toNat < 0xF00000 ∨ spNat ≤ a.toNat)

theorem WotsDigitsMem_of_mem_eq {digs : Fin 20 → BitVec 6} {s1 s2 : MachineState}
    (hd : WotsDigitsMem digs s1)
    (heq : ∀ a : Word, 0x2400 ≤ a.toNat → a.toNat < 0x2420 → s2.getMem a = s1.getMem a) :
    WotsDigitsMem digs s2 := by
  intro j
  unfold MachineState.getByte
  have ha : alignToDword (BitVec.ofNat 64 (ADDR_WOTS_DIGITS + j.val)) =
      BitVec.ofNat 64 ((ADDR_WOTS_DIGITS + j.val) / 8 * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat]
    have hj := j.isLt
    simp only [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS, BitVec.toNat_ofNat]
    omega
  rw [heq _ (by rw [ha]; have := j.isLt; simp only [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS, BitVec.toNat_ofNat]; omega)
            (by rw [ha]; have := j.isLt; simp only [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS, BitVec.toNat_ofNat]; omega)]
  exact hd j

/-! ### Top-level block accessor lemmas (0.01s kernel checks!) -/

private theorem blkChainSPreHash_regs (s : MachineState) :
    (blkChainSPreHash.res.toState s).pc = pcAt IDX_hashEcall ∧
    (blkChainSPreHash.res.toState s).getReg .x5 = 0 ∧
    (blkChainSPreHash.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkChainSPreHash.res.toState s).getReg .x11 = 64#64 ∧
    (blkChainSPreHash.res.toState s).getReg .x12 = 0x2180#64 ∧
    (blkChainSPreHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkChainSPreHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkChainSPreHash.res.toState s).getReg t1 = s.getReg t1 ∧
    (blkChainSPreHash.res.toState s).getReg t2 = s.getReg t2 ∧
    (blkChainSPreHash.res.toState s).getReg t3 = s.getReg t3 ∧
    (blkChainSPreHash.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkChainSPreHash.res.toState s).getReg a4 = s.getReg a4 ∧
    (blkChainSPreHash.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkChainSPreHash_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkChainSPreHash.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkChainSPostHash_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkChainSPostHash.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkChainSPostHash_regs (s : MachineState) :
    (blkChainSPostHash.res.toState s).pc = pcAt IDX_chainLoop ∧
    (blkChainSPostHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkChainSPostHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkChainSPostHash.res.toState s).getReg t1 = s.getReg t1 ∧
    (blkChainSPostHash.res.toState s).getReg t2 = s.getReg t2 + 1#64 ∧
    (blkChainSPostHash.res.toState s).getReg t3 = s.getReg t3 ∧
    (blkChainSPostHash.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkChainSPostHash.res.toState s).getReg a4 = s.getReg a4 ∧
    (blkChainSPostHash.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkChainSPostHash_mem (s : MachineState) :
    (blkChainSPostHash.res.toState s).getMem 0x2000#64 = s.getMem 0x2000#64 ∧
    (blkChainSPostHash.res.toState s).getMem 0x2010#64 = s.getMem 0x2180#64 ∧
    (blkChainSPostHash.res.toState s).getMem 0x2018#64 = s.getMem 0x2188#64 ∧
    (blkChainSPostHash.res.toState s).getMem 0x2020#64 = s.getMem 0x2020#64 ∧
    (blkChainSPostHash.res.toState s).getMem 0x2028#64 = s.getMem 0x2028#64 ∧
    (blkChainSPostHash.res.toState s).getMem 0x2030#64 = s.getMem 0x2030#64 ∧
    (blkChainSPostHash.res.toState s).getMem 0x2038#64 = s.getMem 0x2038#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Result_toState_getMem]; dsimp only [blkChainSPostHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    first | (rw [memEval_const_eq _ _ _ _ _ rfl]; rfl) | rfl

private theorem blkChainSSetup_mem (s : MachineState) :
    (blkChainSSetup.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 4#64) ∧
    (blkChainSSetup.res.toState s).getMem 0x2010#64 = s.getReg a2 ∧
    (blkChainSSetup.res.toState s).getMem 0x2018#64 = s.getReg a3 ∧
    (blkChainSSetup.res.toState s).getMem 0x2020#64 = 0#64 ∧
    (blkChainSSetup.res.toState s).getMem 0x2028#64 = 0#64 ∧
    (blkChainSSetup.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkChainSSetup.res.toState s).getMem 0x2038#64 = 0#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Result_toState_getMem]; dsimp only [blkChainSSetup.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl

private theorem blkChainSSetup_regs (s : MachineState) :
    (blkChainSSetup.res.toState s).pc = pcAt 524 ∧
    (blkChainSSetup.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkChainSSetup.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkChainSSetup.res.toState s).getReg t1 = ((s.getReg a1 <<< 16) ||| s.getReg a0) ∧
    (blkChainSSetup.res.toState s).getReg a4 = (s.getReg a1 <<< 4) + BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkChainSSetup.res.toState s).getReg t6 = 64#64 ∧
    (blkChainSSetup.res.toState s).getReg t0 = s.getMem 0x3378#64 ∧
    (blkChainSSetup.res.toState s).getReg a1 = s.getReg a1 ∧
    (blkChainSSetup.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkChainSStart_regs (s : MachineState) :
    (blkChainSStart.res.toState s).pc = pcAt IDX_chainLoop ∧
    (blkChainSStart.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkChainSStart.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkChainSStart.res.toState s).getReg t1 = s.getReg t1 ∧
    (blkChainSStart.res.toState s).getReg t2 = 0#64 ∧
    (blkChainSStart.res.toState s).getReg t3 = 63#64 ∧
    (blkChainSStart.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkChainSStart.res.toState s).getReg a4 = s.getReg a4 ∧
    (blkChainSStart.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkChainSExit_regs (s : MachineState) :
    (blkChainSExit.res.toState s).pc = pcAt 547 ∧
    (blkChainSExit.res.toState s).getReg a0 = s.getMem 0x2010#64 ∧
    (blkChainSExit.res.toState s).getReg a1 = s.getMem 0x2018#64 ∧
    (blkChainSExit.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem blkChainSHarv_regs (s : MachineState) :
    (blkChainSHarv.res.toState s).pc = pcAt IDX_chainSkipHarv ∧
    (blkChainSHarv.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkChainSHarv.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkChainSHarv.res.toState s).getReg t1 = s.getReg t1 ∧
    (blkChainSHarv.res.toState s).getReg t2 = s.getReg t2 ∧
    (blkChainSHarv.res.toState s).getReg t3 = s.getReg t3 ∧
    (blkChainSHarv.res.toState s).getReg t6 = s.getReg t6 ∧
    (blkChainSHarv.res.toState s).getReg a4 = s.getReg a4 ∧
    (blkChainSHarv.res.toState s).getReg ra = s.getReg ra :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Level 1: `procWotsChainSign` (`idx 585..626`) -/

def S_CHAIN_S_ITER : Nat :=
  1 + blkChainSHarv.res.steps + 1 + blkChainSPreHash.res.steps + 1 + blkChainSPostHash.res.steps
def C_CHAIN_S_ITER : Nat :=
  1 + blkChainSHarv.res.cycles + 1 + blkChainSPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkChainSPostHash.res.cycles
def S_CHAIN_S_EXIT : Nat :=
  1 + blkChainSHarv.res.steps + 1 + blkChainSExit.res.steps + 1
def C_CHAIN_S_EXIT : Nat :=
  1 + blkChainSHarv.res.cycles + 1 + blkChainSExit.res.cycles + 1

def S_CHAIN_S_MAX : Nat :=
  blkChainSSetup.res.steps + 1 + blkChainSLoadDig.res.steps + blkChainSStart.res.steps +
    WOTS_MAX_STEP * S_CHAIN_S_ITER + S_CHAIN_S_EXIT
def C_CHAIN_S_MAX : Nat :=
  blkChainSSetup.res.cycles + 1 + blkChainSLoadDig.res.cycles + blkChainSStart.res.cycles +
    WOTS_MAX_STEP * C_CHAIN_S_ITER + C_CHAIN_S_EXIT

/-- Helper: running `wotsChainHarvest` with `target = 64` (out of range `> 63`) is identical to
`wotsChain` paired with `saved`. -/
theorem wotsChainHarvest_64 (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat) :
    ∀ (rem step : Nat) (node saved : Bytes 16),
      step + rem = WOTS_MAX_STEP →
      wotsChainHarvest layer treeIdx leafIdx chainIdx 64 step rem node saved =
        (fun ep => (ep, saved)) <$> wotsChain layer treeIdx leafIdx chainIdx step rem node
  | 0, step, node, saved, hsum => by
      have hne : (step == 64) = false := beq_false_of_ne (by unfold WOTS_MAX_STEP at hsum; omega)
      simp [wotsChainHarvest, wotsChain, hne]
  | rem + 1, step, node, saved, hsum => by
      have hne : (step == 64) = false := beq_false_of_ne (by unfold WOTS_MAX_STEP at hsum; omega)
      simp only [wotsChainHarvest, wotsChain, hne, Bool.false_eq_true, ite_false, map_bind]
      refine bind_congr fun nxt => ?_
      exact wotsChainHarvest_64 layer treeIdx leafIdx chainIdx rem (step + 1) nxt saved (by omega)

/-- Helper: one harvest-check step at `IDX_chainLoop` (`idx 604 -> 609`). -/
private theorem steps_chainHarvCheck (chainIdx step target : Nat)
    (hchain : chainIdx < 20) (hstep : step ≤ 63) (htgt : target ≤ 64)
    (node saved : Bytes 16) (s : MachineState)
    (hpc : s.pc = pcAt IDX_chainLoop)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (ht2 : s.getReg t2 = BitVec.ofNat 64 step)
    (ht6 : s.getReg t6 = BitVec.ofNat 64 target)
    (ha4 : s.getReg a4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx))
    (hm2 : s.getMem 0x2010#64 = lo64 node)
    (hm3 : s.getMem 0x2018#64 = hi64 node)
    (hsaved : target < step →
      s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 saved ∧
      s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 saved) :
    ∃ (d c : Nat) (s' : MachineState),
      d ≤ 1 + blkChainSHarv.res.steps ∧ c ≤ 1 + blkChainSHarv.res.cycles ∧
      Steps signImage s d c s' ∧
      s'.pc = pcAt IDX_chainSkipHarv ∧
      s'.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      s'.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      s'.getReg t1 = s.getReg t1 ∧
      s'.getReg t2 = s.getReg t2 ∧
      s'.getReg t3 = s.getReg t3 ∧
      s'.getReg t6 = s.getReg t6 ∧
      s'.getReg a4 = s.getReg a4 ∧
      s'.getReg ra = s.getReg ra ∧
      CalleeSavedEq s s' ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) →
        a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8) → s'.getMem a = s.getMem a) ∧
      (step ≠ target → ∀ a : Word, s'.getMem a = s.getMem a) ∧
      (target ≤ step →
        let sv' := if step == target then node else saved
        s'.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 sv' ∧
        s'.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 sv') := by
  have hf_bne : fetch signImage s = some (.base (.BNE t2 t6 0x14#13)) :=
    fetch_sign (i := IDX_chainLoop) hpc rfl
  by_cases heq : step = target
  · subst heq
    have hreg_eq : s.getReg t2 = s.getReg t6 := by rw [ht2, ht6]
    have hbne : Steps signImage s 1 1 (s.setPC (pcAt 530)) :=
      (step_bne_not_taken hf_bne hreg_eq).of_state_eq (by rw [hpc]; rfl)
    set st1 := s.setPC (pcAt 530)
    have ha4_0 : accessValid (st1.getReg a4) 8 = true := by
      change accessValid (s.getReg a4) 8 = true; rw [ha4]
      exact accessValid_8_of_bounds (by simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
        (by simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    have ha4_8 : accessValid (st1.getReg a4 + 8#64) 8 = true := by
      change accessValid (s.getReg a4 + 8#64) 8 = true; rw [ha4]
      have hadd : (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) + 8#64 : Word).toNat =
          SIGN_SCRATCH_BASE + 16 * chainIdx + 8 := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SIGN_SCRATCH_BASE]; omega
      exact accessValid_8_of_bounds (by rw [hadd]; unfold SIGN_SCRATCH_BASE; omega)
        (by rw [hadd]; unfold SIGN_SCRATCH_BASE MEMORY_BYTES; omega)
    have hobl : ∀ o ∈ blkChainSHarv.res.st.obl, o.holds st1 := by
      intro o ho; simp only [blkChainSHarv.res, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact ha4_8
      · change accessValid (st1.getReg a4 + 0#64) 8 = true; rw [BitVec.add_zero]; exact ha4_0
    have hblk := (pathRun_sound cfgNA signImage (pcAt IDX_chainSkipHarv) st1 10
      (pcAt 530) stGpS11 blkChainSHarv.res blkChainSHarv hobl).1
    rw [stGpS11_toState_eq st1 (pcAt 530) rfl hgp hs11] at hblk
    set st2 := blkChainSHarv.res.toState st1
    have hr := blkChainSHarv_regs st1
    have ha4_8_eq : s.getReg a4 + 8#64 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8) := by
      rw [ha4]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, SIGN_SCRATCH_BASE]; omega
    have h2_frame : ∀ a : Word, a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) →
        a ≠ BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8) → st2.getMem a = s.getMem a := by
      intro a hne0 hne8
      refine Result.toState_getMem_frame blkChainSHarv.res st1 a ?_
      intro p hp; simp only [blkChainSHarv.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · intro he; dsimp only [Addr.eval, E.eval] at he; change a = s.getReg a4 + 8#64 at he; rw [ha4_8_eq] at he; exact hne8 he
      · intro he; dsimp only [Addr.eval, E.eval] at he; change a = s.getReg a4 + 0#64 at he; rw [BitVec.add_zero, ha4] at he; exact hne0 he
    have h2_lo : st2.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 node := by
      dsimp only [st2]; rw [Result_toState_getMem]; dsimp only [blkChainSHarv.res]
      rw [memEval_cons_ne _ _ _ _ _ (by
            dsimp only [Addr.eval, E.eval]; change (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)).toNat ≠ (s.getReg a4 + 8#64).toNat
            rw [ha4_8_eq]; simp only [BitVec.toNat_ofNat, SIGN_SCRATCH_BASE]; omega),
          memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; change _ = (s.getReg a4 + 0#64).toNat; rw [BitVec.add_zero, ha4])]
      exact hm2
    have h2_hi : st2.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 node := by
      dsimp only [st2]; rw [Result_toState_getMem]; dsimp only [blkChainSHarv.res]
      rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; change _ = (s.getReg a4 + 8#64).toNat; rw [ha4_8_eq])]
      exact hm3
    refine ⟨1 + blkChainSHarv.res.steps, 1 + blkChainSHarv.res.cycles, st2, le_rfl, le_rfl,
      Steps.trans hbne hblk, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2,
      ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩,
      h2_frame, fun h => absurd rfl h, fun _ => by simp only [beq_self_eq_true, ite_true]; exact ⟨h2_lo, h2_hi⟩⟩
  · have hreg_ne : s.getReg t2 ≠ s.getReg t6 := by
      rw [ht2, ht6]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show step < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show target < 2 ^ 64 by omega)] at this; exact heq this
    have hbne : Steps signImage s 1 1 (s.setPC (pcAt IDX_chainSkipHarv)) :=
      (step_bne_taken hf_bne hreg_ne).of_state_eq (by rw [hpc]; rfl)
    refine ⟨1, 1, s.setPC (pcAt IDX_chainSkipHarv), by omega, by omega, hbne, rfl,
      hgp, hs11, rfl, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ _ => rfl, fun _ _ => rfl, fun hle => by
        have hbf : (step == target) = false := beq_false_of_ne heq
        simp only [hbf, Bool.false_eq_true, ite_false]
        exact hsaved (by omega)⟩

/-- Core loop induction for `procWotsChainSign` at `IDX_chainLoop` (`idx 604`). -/
theorem exec_wotsChainSignLoop {α : Type} (layer : Fin 5) (treeIdx leafIdx chainIdx target : Nat)
    (hleaf : leafIdx < 2 ^ 16) (hchain : chainIdx < 20) (htgt : target ≤ 64)
    (rem : Nat) :
    ∀ (step : Nat) (node saved : Bytes 16) (s : MachineState) (fuel : Nat)
      (k : Execution → α) (cont : Bytes 16 × Bytes 16 → OracleComp HashSpec α),
      step + rem = WOTS_MAX_STEP →
      rem * S_CHAIN_S_ITER + S_CHAIN_S_EXIT ≤ fuel →
      s.pc = pcAt IDX_chainLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg t1 = ((BitVec.ofNat 64 chainIdx <<< 16) ||| BitVec.ofNat 64 leafIdx) →
      s.getReg t2 = BitVec.ofNat 64 step →
      s.getReg t3 = 63#64 →
      s.getReg t6 = BitVec.ofNat 64 target →
      s.getReg a4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) →
      (s.getReg ra).toNat % 2 = 0 →
      s.getMem 0x2000#64 = hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) →
      s.getMem 0x2010#64 = lo64 node →
      s.getMem 0x2018#64 = hi64 node →
      s.getMem 0x2020#64 = 0#64 →
      s.getMem 0x2028#64 = 0#64 →
      s.getMem 0x2030#64 = 0#64 →
      s.getMem 0x2038#64 = 0#64 →
      (target < step →
        s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 saved ∧
        s.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 saved) →
      (∀ (ep sv : Bytes 16) (s' : MachineState) (steps cyc : Nat),
        steps ≤ rem * S_CHAIN_S_ITER + S_CHAIN_S_EXIT →
        cyc ≤ rem * C_CHAIN_S_ITER + C_CHAIN_S_EXIT →
        s'.pc = s.getReg ra →
        s'.getReg a0 = lo64 ep →
        s'.getReg a1 = hi64 ep →
        CalleeSavedEq s s' →
        (target ≤ 63 →
          s'.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 sv ∧
          s'.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 sv) →
        (∀ a : Word, OutsideChainSign chainIdx a → s'.getMem a = s.getMem a) →
        (target = 64 → ∀ a : Word, OutsideChainScratch a → s'.getMem a = s.getMem a) →
        (fun r => k (r.charge cyc rem)) <$> Riscv.execute signImage (fuel - steps) s' =
          cont (ep, sv)) →
      k <$> Riscv.execute signImage fuel s =
        (wotsChainHarvest layer treeIdx leafIdx chainIdx target step rem node saved >>= cont) := by
  induction rem with
  | zero =>
    intro step node saved s fuel k cont hsum hfuel hpc hgp hs11 ht1 ht2 ht3 ht6 ha4 hra
      hm0 hm2 hm3 hm4 hm5 hm6 hm7 hsaved hcont
    have hstep : step = 63 := by unfold WOTS_MAX_STEP at hsum; omega
    subst hstep
    obtain ⟨d1, c1, st1, hd1, hc1, hst1, h1_pc, h1_gp, h1_s11, _, h1_t2, h1_t3, _, _, h1_ra, h1_cs,
      h1_fr, h1_no, h1_sv⟩ :=
      steps_chainHarvCheck chainIdx 63 target hchain le_rfl htgt node saved s
        hpc hgp hs11 ht2 ht6 ha4 hm2 hm3 hsaved
    have hf_beq : fetch signImage st1 = some (.base (.BEQ t2 t3 0x2C#13)) :=
      fetch_sign (i := IDX_chainSkipHarv) h1_pc rfl
    have hbeq : Steps signImage st1 1 1 (st1.setPC (pcAt IDX_chainDone)) :=
      (step_beq_taken hf_beq (by rw [h1_t2, h1_t3, ht2, ht3])).of_state_eq (by rw [h1_pc]; rfl)
    set st2 := st1.setPC (pcAt IDX_chainDone)
    have hblk := (pathRun_sound cfgNA signImage (pcAt 547) st2 10
      (pcAt IDX_chainDone) stGpS11 blkChainSExit.res blkChainSExit (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st2 (pcAt IDX_chainDone) rfl h1_gp h1_s11] at hblk
    set st3 := blkChainSExit.res.toState st2
    have hr3 := blkChainSExit_regs st2
    have hf_ret : fetch signImage st3 = some (.base (.JALR zero ra 0#12)) :=
      fetch_sign (i := 547) hr3.1 rfl
    have hret : Steps signImage st3 1 1 (st3.setPC (s.getReg ra)) :=
      (step_jalr hf_ret).of_state_eq (by
        have h3_ra : st3.getReg ra = s.getReg ra := hr3.2.2.2.trans h1_ra
        simp only [setReg_zero, h3_ra, mask_even_ra _ hra])
    have hall := Steps.trans hst1 (Steps.trans hbeq (Steps.trans hblk hret))
    have hdtot : d1 + (1 + (blkChainSExit.res.steps + 1)) ≤ S_CHAIN_S_EXIT := by
      unfold S_CHAIN_S_EXIT; omega
    have hctot : c1 + (1 + (blkChainSExit.res.cycles + 1)) ≤ C_CHAIN_S_EXIT := by
      unfold C_CHAIN_S_EXIT; omega
    have hfuel_split : fuel = (fuel - (d1 + (1 + (blkChainSExit.res.steps + 1)))) +
        (d1 + (1 + (blkChainSExit.res.steps + 1))) := by
      simp only [Nat.zero_mul, Nat.zero_add] at hfuel; omega
    rw [hfuel_split, map_execute_steps hall]
    conv_rhs => simp only [wotsChainHarvest, pure_bind]
    have h2_m2 : st2.getMem 0x2010#64 = lo64 node := by
      change st1.getMem 0x2010#64 = _
      rw [h1_fr _ (by intro h; have := congrArg BitVec.toNat h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)
                  (by intro h; have := congrArg BitVec.toNat h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)]
      exact hm2
    have h2_m3 : st2.getMem 0x2018#64 = hi64 node := by
      change st1.getMem 0x2018#64 = _
      rw [h1_fr _ (by intro h; have := congrArg BitVec.toNat h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)
                  (by intro h; have := congrArg BitVec.toNat h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)]
      exact hm3
    have h3_cs : CalleeSavedEq s (st3.setPC (s.getReg ra)) :=
      calleeSaved_trans h1_cs ⟨rfl, h1_gp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1_s11.symm⟩
    exact hcont node (if 63 == target then node else saved) (st3.setPC (s.getReg ra))
      (d1 + (1 + (blkChainSExit.res.steps + 1))) (c1 + (1 + (blkChainSExit.res.cycles + 1)))
      (by simp only [Nat.zero_mul, Nat.zero_add]; exact hdtot)
      (by simp only [Nat.zero_mul, Nat.zero_add]; exact hctot)
      rfl (hr3.2.1.trans h2_m2) (hr3.2.2.1.trans h2_m3) h3_cs
      (fun hle => h1_sv hle)
      (fun a ha => h1_fr a ha.2.2.1 ha.2.2.2)
      (fun ht64 a _ => h1_no (by omega) a)
  | succ rem ih =>
    intro step node saved s fuel k cont hsum hfuel hpc hgp hs11 ht1 ht2 ht3 ht6 ha4 hra
      hm0 hm2 hm3 hm4 hm5 hm6 hm7 hsaved hcont
    have hstep_lt : step < 63 := by unfold WOTS_MAX_STEP at hsum; omega
    obtain ⟨d1, c1, st1, hd1, hc1, hst1, h1_pc, h1_gp, h1_s11, h1_t1, h1_t2, h1_t3, h1_t6, h1_a4, h1_ra, h1_cs,
      h1_fr, h1_no, h1_sv⟩ :=
      steps_chainHarvCheck chainIdx step target hchain (by omega) htgt node saved s
        hpc hgp hs11 ht2 ht6 ha4 hm2 hm3 hsaved
    have h1_mem_2000 : ∀ a : Word, 0x2000 ≤ a.toNat → a.toNat < 0x2040 → st1.getMem a = s.getMem a := by
      intro a ha1 ha2
      exact h1_fr a
        (by intro h; have := congrArg BitVec.toNat h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)
        (by intro h; have := congrArg BitVec.toNat h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega)
    have hf_beq : fetch signImage st1 = some (.base (.BEQ t2 t3 0x2C#13)) :=
      fetch_sign (i := IDX_chainSkipHarv) h1_pc rfl
    have hne : st1.getReg t2 ≠ st1.getReg t3 := by
      rw [h1_t2, h1_t3, ht2, ht3]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hbeq : Steps signImage st1 1 1 (st1.setPC (pcAt 535)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by rw [h1_pc]; rfl)
    set st2 := st1.setPC (pcAt 535)
    have hblkPre := (pathRun_sound cfgNA signImage (pcAt IDX_hashEcall) st2 15
      (pcAt 535) stGpS11 blkChainSPreHash.res blkChainSPreHash (by intro _ h; cases h)).1
    rw [stGpS11_toState_eq st2 (pcAt 535) rfl h1_gp h1_s11] at hblkPre
    set st3 := blkChainSPreHash.res.toState st2
    have hr3 := blkChainSPreHash_regs st2
    have hf_ec : fetch signImage st3 = some (.base .ECALL) := fetch_sign (i := IDX_hashEcall) hr3.1 rfl
    have hv : hashArgumentsValid st3 = true := by
      dsimp only [st3]; simp only [hashArgumentsValid, hr3.2.2.1, hr3.2.2.2.1, hr3.2.2.2.2.1]; decide
    have h3_frame : ∀ a : Word, a ≠ 0x2008#64 → st3.getMem a = st1.getMem a := by
      intro a hne8
      refine Result.toState_getMem_frame blkChainSPreHash.res st2 a ?_
      intro p hp; simp only [blkChainSPreHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl; intro he; dsimp only [Addr.eval] at he; exact hne8 he
    have hq_eq : hashInput st3 = qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx)
        (addr16 chainIdx) (addr16 step) node := by
      have h10 : (st3.getReg .x10).toNat % 8 = 0 := by dsimp only [st3]; rw [hr3.2.2.1]; decide
      rw [hashInput_eq_words st3 0 (by dsimp only [st3]; exact hr3.2.2.2.1) (by decide) h10]
      dsimp only [st3]; rw [hr3.2.2.1]
      have hw1 : st3.getMem 0x2008#64 = hdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 step) 0 := by
        change ((st2.getReg t2 <<< 32) ||| st2.getReg t1) = _
        change ((st1.getReg t2 <<< 32) ||| st1.getReg t1) = _
        rw [h1_t2, h1_t1, ht2, ht1]
        exact w1_3_eq leafIdx chainIdx step hleaf (by omega) (by omega)
      have hrw : st3.readWords 0x2000#64 8 =
          [ hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) (addr16 chainIdx) (addr16 step) 0,
            lo64 node, hi64 node, 0#64, 0#64, 0#64, 0#64 ] := by
        simp only [MachineState.readWords,
          show (0x2000#64 + 8 : Word) = 0x2008#64 by decide,
          show (0x2008#64 + 8 : Word) = 0x2010#64 by decide,
          show (0x2010#64 + 8 : Word) = 0x2018#64 by decide,
          show (0x2018#64 + 8 : Word) = 0x2020#64 by decide,
          show (0x2020#64 + 8 : Word) = 0x2028#64 by decide,
          show (0x2028#64 + 8 : Word) = 0x2030#64 by decide,
          show (0x2030#64 + 8 : Word) = 0x2038#64 by decide]
        rw [h3_frame 0x2000#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm0, hw1,
          h3_frame 0x2010#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm2,
          h3_frame 0x2018#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm3,
          h3_frame 0x2020#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm4,
          h3_frame 0x2028#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm5,
          h3_frame 0x2030#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm6,
          h3_frame 0x2038#64 (by decide), h1_mem_2000 _ (by decide) (by decide), hm7]
      rw [hrw]
      exact queryOfWords_qChain (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) (addr16 chainIdx) (addr16 step) node
    have hpre := Steps.trans hst1 (Steps.trans hbeq hblkPre)
    have hstep_pre : d1 + (1 + blkChainSPreHash.res.steps) + 1 + blkChainSPostHash.res.steps ≤ S_CHAIN_S_ITER := by
      unfold S_CHAIN_S_ITER; omega
    have hfuel1 : fuel = (fuel - (d1 + (1 + blkChainSPreHash.res.steps)) - 1) + 1 +
        (d1 + (1 + blkChainSPreHash.res.steps)) := by
      have hmul : (rem + 1) * S_CHAIN_S_ITER = rem * S_CHAIN_S_ITER + S_CHAIN_S_ITER := by ring
      omega
    rw [hfuel1, map_execute_steps hpre, map_execute_hash _ hf_ec hr3.2.1 hv, hq_eq, blocks_qChain, Nat.mul_one]
    conv_rhs => simp only [wotsChainHarvest, hashChain, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun ans => ?_
    set st4 := writeHash st3 ans
    have hwh := getMem_writeHash_2180 st3 ans hr3.2.2.2.2.1
    have hblkPost := (pathRun_sound cfgNA signImage (pcAt IDX_chainLoop) st4 15
      (pcAt IDX_hashRet) (stRet (pcAt 539)) blkChainSPostHash.res blkChainSPostHash (by intro _ h; cases h)).1
    rw [stRet_toState_eq st4 (pcAt IDX_hashRet) (pcAt 539)
      (by rw [show st4 = writeHash st3 ans from rfl, pc_writeHash, hr3.1]; rfl)
      (by rw [show st4 = writeHash st3 ans from rfl, getReg_writeHash]; exact hr3.2.2.2.2.2.1)
      (by rw [show st4 = writeHash st3 ans from rfl, getReg_writeHash]; exact hr3.2.2.2.2.2.2.1)
      (getReg_a5_writeHash st3 ans _ rfl)] at hblkPost
    set st5 := blkChainSPostHash.res.toState st4
    have hr5 := blkChainSPostHash_regs st4
    have hm5_eq := blkChainSPostHash_mem st4
    have hfuel2 : fuel - (d1 + (1 + blkChainSPreHash.res.steps)) - 1 =
        (fuel - (d1 + (1 + blkChainSPreHash.res.steps) + 1 + blkChainSPostHash.res.steps)) +
          blkChainSPostHash.res.steps := by
      have hmul : (rem + 1) * S_CHAIN_S_ITER = rem * S_CHAIN_S_ITER + S_CHAIN_S_ITER := by ring
      omega
    rw [hfuel2, map_execute_steps hblkPost]
    have h4_reg_eq : ∀ r : Reg, st4.getReg r = st3.getReg r := fun r => getReg_writeHash st3 ans r
    have h5_t1 : st5.getReg t1 = ((BitVec.ofNat 64 chainIdx <<< 16) ||| BitVec.ofNat 64 leafIdx) := by
      rw [hr5.2.2.2.1, h4_reg_eq, hr3.2.2.2.2.2.2.2.1]; exact h1_t1.trans ht1
    have h5_t2 : st5.getReg t2 = BitVec.ofNat 64 (step + 1) := by
      rw [hr5.2.2.2.2.1, h4_reg_eq, hr3.2.2.2.2.2.2.2.2.1]
      change st1.getReg t2 + 1#64 = _; rw [h1_t2, ht2]
      apply BitVec.eq_of_toNat_eq; simp
    have h5_t3 : st5.getReg t3 = 63#64 := by
      rw [hr5.2.2.2.2.2.1, h4_reg_eq, hr3.2.2.2.2.2.2.2.2.2.1]; exact h1_t3.trans ht3
    have h5_t6 : st5.getReg t6 = BitVec.ofNat 64 target := by
      rw [hr5.2.2.2.2.2.2.1, h4_reg_eq, hr3.2.2.2.2.2.2.2.2.2.2.1]; exact h1_t6.trans ht6
    have h5_a4 : st5.getReg a4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) := by
      rw [hr5.2.2.2.2.2.2.2.1, h4_reg_eq, hr3.2.2.2.2.2.2.2.2.2.2.2.1]; exact h1_a4.trans ha4
    have h5_ra : st5.getReg ra = s.getReg ra := by
      rw [hr5.2.2.2.2.2.2.2.2, h4_reg_eq, hr3.2.2.2.2.2.2.2.2.2.2.2.2]; exact h1_ra
    have h5_frame_post : ∀ a : Word, a ≠ 0x2010#64 → a ≠ 0x2018#64 → st5.getMem a = st4.getMem a := by
      intro a hne0 hne8
      refine Result.toState_getMem_frame blkChainSPostHash.res st4 a ?_
      intro p hp; simp only [blkChainSPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · intro he; dsimp only [Addr.eval] at he; exact hne8 he
      · intro he; dsimp only [Addr.eval] at he; exact hne0 he
    have h5_out : ∀ a : Word, OutsideChainScratch a → st5.getMem a = st1.getMem a := by
      intro a ha; unfold OutsideChainScratch at ha
      rw [h5_frame_post a (by intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega) (by intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega),
        getMem_writeHash_2180_frame st3 ans a hr3.2.2.2.2.1 (by omega),
        h3_frame a (by intro h; subst h; simp only [BitVec.toNat_ofNat] at ha; omega)]
    have h5_cs : CalleeSavedEq s st5 := by
      have hc3 := blkChainSPreHash_cs st2 h1_gp h1_s11
      have hc4 : CalleeSavedEq st3 st4 :=
        ⟨h4_reg_eq _, h4_reg_eq _, h4_reg_eq _, h4_reg_eq _, h4_reg_eq _, h4_reg_eq _,
         h4_reg_eq _, h4_reg_eq _, h4_reg_eq _, h4_reg_eq _, h4_reg_eq _, h4_reg_eq _,
         h4_reg_eq _, h4_reg_eq _⟩
      have hc5 := blkChainSPostHash_cs st4 (by rw [h4_reg_eq]; exact hr3.2.2.2.2.2.1)
        (by rw [h4_reg_eq]; exact hr3.2.2.2.2.2.2.1)
      exact calleeSaved_trans h1_cs (calleeSaved_trans hc3 (calleeSaved_trans hc4 hc5))
    have h5_saved : target < step + 1 →
        st5.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 (if step == target then node else saved) ∧
        st5.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 (if step == target then node else saved) := by
      intro hlt
      have hlo := h5_out (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx))
        (by unfold OutsideChainScratch; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
      have hhi := h5_out (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8))
        (by unfold OutsideChainScratch; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
      rw [hlo, hhi]
      exact h1_sv (by omega)
    have h5_m0 : st5.getMem 0x2000#64 = hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) := by
      rw [hm5_eq.1, getMem_writeHash_2180_frame st3 ans _ hr3.2.2.2.2.1 (by decide),
        h3_frame _ (by decide), h1_mem_2000 _ (by decide) (by decide), hm0]
    have h5_m2 : st5.getMem 0x2010#64 = lo64 (trunc128 ans) := by
      rw [hm5_eq.2.1, lo64_trunc128]; exact hwh.1
    have h5_m3 : st5.getMem 0x2018#64 = hi64 (trunc128 ans) := by
      rw [hm5_eq.2.2.1, hi64_trunc128]; exact hwh.2.1
    have h5_m4 : st5.getMem 0x2020#64 = 0#64 := by
      rw [hm5_eq.2.2.2.1, getMem_writeHash_2180_frame st3 ans _ hr3.2.2.2.2.1 (by decide),
        h3_frame _ (by decide), h1_mem_2000 _ (by decide) (by decide), hm4]
    have h5_m5 : st5.getMem 0x2028#64 = 0#64 := by
      rw [hm5_eq.2.2.2.2.1, getMem_writeHash_2180_frame st3 ans _ hr3.2.2.2.2.1 (by decide),
        h3_frame _ (by decide), h1_mem_2000 _ (by decide) (by decide), hm5]
    have h5_m6 : st5.getMem 0x2030#64 = 0#64 := by
      rw [hm5_eq.2.2.2.2.2.1, getMem_writeHash_2180_frame st3 ans _ hr3.2.2.2.2.1 (by decide),
        h3_frame _ (by decide), h1_mem_2000 _ (by decide) (by decide), hm6]
    have h5_m7 : st5.getMem 0x2038#64 = 0#64 := by
      rw [hm5_eq.2.2.2.2.2.2, getMem_writeHash_2180_frame st3 ans _ hr3.2.2.2.2.1 (by decide),
        h3_frame _ (by decide), h1_mem_2000 _ (by decide) (by decide), hm7]
    exact ih (step + 1) (trunc128 ans) (if step == target then node else saved) st5
      (fuel - (d1 + (1 + blkChainSPreHash.res.steps) + 1 + blkChainSPostHash.res.steps))
      _ cont (by omega)
      (by rw [Nat.succ_mul] at hfuel; omega)
      hr5.1 hr5.2.1 hr5.2.2.1 h5_t1 h5_t2 h5_t3 h5_t6 h5_a4 (by rw [h5_ra]; exact hra)
      h5_m0 h5_m2 h5_m3 h5_m4 h5_m5 h5_m6 h5_m7 h5_saved
      (fun ep sv s' steps' cyc' hst' hcy' hpc' ha0' ha1' hcs' hsv' hfr' hno' => by
        set dstep := d1 + (1 + blkChainSPreHash.res.steps) + 1 + blkChainSPostHash.res.steps
        set cstep := c1 + (1 + blkChainSPreHash.res.cycles) + ORACLE_QUERY_RISCV_CYCLES + blkChainSPostHash.res.cycles
        have hsub_eq : fuel - dstep - steps' = fuel - (dstep + steps') := by omega
        have hch : (fun r : Execution =>
            k (((((r.charge cyc' rem).charge blkChainSPostHash.res.cycles 0).charge
              ORACLE_QUERY_RISCV_CYCLES 1).charge (c1 + (1 + blkChainSPreHash.res.cycles)) 0))) =
            (fun r : Execution => k (r.charge (cyc' + cstep) (rem + 1))) := by
          funext r; simp only [charge_charge]
          exact congrArg k (congr (congrArg r.charge (by dsimp only [cstep]; ring)) (by omega))
        rw [hsub_eq, hch]
        exact hcont ep sv s' (dstep + steps') (cyc' + cstep)
          (by rw [Nat.succ_mul]; omega)
          (by have hmul : (rem + 1) * C_CHAIN_S_ITER = rem * C_CHAIN_S_ITER + C_CHAIN_S_ITER := by ring
              have hcstep : cstep ≤ C_CHAIN_S_ITER := by dsimp only [cstep]; unfold C_CHAIN_S_ITER; omega
              omega)
          (hpc'.trans h5_ra) ha0' ha1' (calleeSaved_trans h5_cs hcs') hsv'
          (fun a ha => (hfr' a ha).trans ((h5_out a ⟨ha.1, ha.2.1⟩).trans (h1_fr a ha.2.2.1 ha.2.2.2)))
          (fun ht64 a ha => (hno' ht64 a ha).trans ((h5_out a ha).trans (h1_no (by omega) a))))

/-- Full `procWotsChainSign` refinement (both harvest and no-harvest modes). -/
theorem exec_wotsChainSign {α : Type} (layer : Fin 5) (treeIdx leafIdx chainIdx : Nat)
    (hleaf : leafIdx < 2 ^ 16) (hchain : chainIdx < 20)
    (digsOpt : Option (Fin 20 → BitVec 6))
    (node : Bytes 16) (s : MachineState) (fuel : Nat)
    (k : Execution → α) (cont : Bytes 16 × Bytes 16 → OracleComp HashSpec α)
    (hfuel : S_CHAIN_S_MAX ≤ fuel)
    (hpc : s.pc = pcAt IDX_procWotsChainSign)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = w0Base layer treeIdx)
    (ha0 : s.getReg a0 = BitVec.ofNat 64 leafIdx)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 chainIdx)
    (ha2 : s.getReg a2 = lo64 node)
    (ha3 : s.getReg a3 = hi64 node)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hharv : s.getMem 0x3378#64 = if digsOpt.isSome then 1#64 else 0#64)
    (hdigs : ∀ digs, digsOpt = some digs → WotsDigitsMem digs s)
    (hcont : ∀ (ep sv : Bytes 16) (s' : MachineState) (steps cyc : Nat),
      steps ≤ S_CHAIN_S_MAX → cyc ≤ C_CHAIN_S_MAX →
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 ep →
      s'.getReg a1 = hi64 ep →
      CalleeSavedEq s s' →
      (digsOpt.isSome →
        s'.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx)) = lo64 sv ∧
        s'.getMem (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx + 8)) = hi64 sv) →
      (∀ a : Word, OutsideChainSign chainIdx a → s'.getMem a = s.getMem a) →
      (digsOpt.isNone → ∀ a : Word, OutsideChainScratch a → s'.getMem a = s.getMem a) →
      (fun r => k (r.charge cyc WOTS_MAX_STEP)) <$> Riscv.execute signImage (fuel - steps) s' =
        cont (ep, sv)) :
    k <$> Riscv.execute signImage fuel s =
      (digsOpt.elim
        ((fun ep => (ep, 0#128)) <$> wotsChain layer treeIdx leafIdx chainIdx 0 WOTS_MAX_STEP node)
        (fun digs => wotsChainHarvest layer treeIdx leafIdx chainIdx
            (digs ⟨chainIdx, hchain⟩).toNat 0 WOTS_MAX_STEP node 0#128) >>= cont) := by
  have hblkS := (pathRun_sound cfgNA signImage (pcAt 524) s 25
    (pcAt IDX_procWotsChainSign) stGpS11 blkChainSSetup.res blkChainSSetup (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq s (pcAt IDX_procWotsChainSign) hpc hgp hs11] at hblkS
  set st1 := blkChainSSetup.res.toState s
  have hr1 := blkChainSSetup_regs s
  have hm1 := blkChainSSetup_mem s
  have h1_frame : ∀ a : Word, OutsideChainScratch a → st1.getMem a = s.getMem a := by
    intro a ha; unfold OutsideChainScratch at ha
    refine Result.toState_getMem_frame blkChainSSetup.res s a ?_
    intro p hp; simp only [blkChainSSetup.res, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · intro he; dsimp only [Addr.eval] at he; subst he; simp only [BitVec.toNat_ofNat] at ha; omega
  have h1_cs : CalleeSavedEq s st1 :=
    ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩
  have h1_a4 : st1.getReg a4 = BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * chainIdx) := by
    rw [hr1.2.2.2.2.1, ha1]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, SIGN_SCRATCH_BASE]; omega
  have h1_t1 : st1.getReg t1 = ((BitVec.ofNat 64 chainIdx <<< 16) ||| BitVec.ofNat 64 leafIdx) := by
    rw [hr1.2.2.2.1, ha0, ha1]
  have hf_beq : fetch signImage st1 = some (.base (.BEQ t0 zero 0xC#13)) :=
    fetch_sign (i := 524) hr1.1 rfl
  let target : Nat := digsOpt.elim 64 (fun digs => (digs ⟨chainIdx, hchain⟩).toNat)
  have htgt_le : target ≤ 64 := by
    cases digsOpt with
    | none => simp [target]
    | some digs => simp only [target, Option.elim_some]; have := (digs ⟨chainIdx, hchain⟩).isLt; omega
  have hmid : ∃ (d1 c1 : Nat) (st2 : MachineState),
      d1 ≤ 1 + blkChainSLoadDig.res.steps ∧ c1 ≤ 1 + blkChainSLoadDig.res.cycles ∧
      Steps signImage st1 d1 c1 st2 ∧
      st2.pc = pcAt IDX_chainStart ∧
      st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
      st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
      st2.getReg t1 = st1.getReg t1 ∧
      st2.getReg t6 = BitVec.ofNat 64 target ∧
      st2.getReg a4 = st1.getReg a4 ∧
      st2.getReg ra = st1.getReg ra ∧
      CalleeSavedEq st1 st2 ∧
      (∀ a : Word, st2.getMem a = st1.getMem a) := by
    cases digsOpt with
    | none =>
      have ht0_0 : st1.getReg t0 = 0#64 := by rw [hr1.2.2.2.2.2.2.1, hharv]; rfl
      have hbeq : Steps signImage st1 1 1 (st1.setPC (pcAt IDX_chainStart)) :=
        (step_beq_taken hf_beq ht0_0).of_state_eq (by rw [hr1.1]; rfl)
      refine ⟨1, 1, st1.setPC (pcAt IDX_chainStart), by omega, by omega, hbeq, rfl,
        hr1.2.1, hr1.2.2.1, rfl, hr1.2.2.2.2.2.1,
        rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
    | some digs =>
      have ht0_1 : st1.getReg t0 ≠ 0#64 := by
        rw [hr1.2.2.2.2.2.2.1, hharv]; simp only [Option.isSome_some, ite_true]; decide
      have hbeq : Steps signImage st1 1 1 (st1.setPC (pcAt 525)) :=
        (step_beq_not_taken hf_beq ht0_1).of_state_eq (by rw [hr1.1]; rfl)
      set st1b := st1.setPC (pcAt 525)
      have hf_add : fetch signImage st1b = some (.base (.ADD t0 gp a1)) := fetch_sign (i := 525) rfl rfl
      have hadd_step : Steps signImage st1b 1 1
          ((st1b.setReg t0 (BitVec.ofNat 64 (SCRATCH_BASE + chainIdx))).setPC (pcAt 526)) :=
        (step_add hf_add).of_state_eq (by
          have hsum : st1b.getReg gp + st1b.getReg a1 = BitVec.ofNat 64 (SCRATCH_BASE + chainIdx) := by
            change st1.getReg gp + st1.getReg a1 = _; rw [hr1.2.1, hr1.2.2.2.2.2.2.2.1, ha1]
            apply BitVec.eq_of_toNat_eq; simp only [SCRATCH_BASE, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hsum]; rfl)
      set st1c := (st1b.setReg t0 (BitVec.ofNat 64 (SCRATCH_BASE + chainIdx))).setPC (pcAt 526)
      have hf_lbu : fetch signImage st1c = some (.base (.LBU t6 t0 0x400#12)) := fetch_sign (i := 526) rfl rfl
      have haddr_dig : st1c.getReg t0 + signExtend12 0x400#12 = BitVec.ofNat 64 (ADDR_WOTS_DIGITS + chainIdx) := by
        change BitVec.ofNat 64 (SCRATCH_BASE + chainIdx) + signExtend12 0x400#12 = _
        have hsx : signExtend12 0x400#12 = 0x400#64 := by decide
        rw [hsx]; apply BitVec.eq_of_toNat_eq
        simp only [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hv_dig : (st1c.getReg t0 + signExtend12 0x400#12).toNat < MEMORY_BYTES := by
        rw [haddr_dig]; simp only [ADDR_WOTS_DIGITS, SCRATCH_BASE, OFF_WOTS_DIGITS, BitVec.toNat_ofNat, MEMORY_BYTES]; omega
      have hd_st1c : WotsDigitsMem digs st1c :=
        WotsDigitsMem_of_mem_eq (hdigs digs rfl) (fun a h1 h2 => h1_frame a (by unfold OutsideChainScratch; omega))
      have hbyte_dig : (st1c.getByte (st1c.getReg t0 + signExtend12 0x400#12)).zeroExtend 64 = BitVec.ofNat 64 target := by
        rw [haddr_dig, hd_st1c ⟨chainIdx, hchain⟩]
        simp only [target, Option.elim_some]
        apply BitVec.eq_of_toNat_eq
        have hlt := (digs ⟨chainIdx, hchain⟩).isLt
        simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show (digs ⟨chainIdx, hchain⟩).toNat < 2 ^ 8 by omega),
          Nat.mod_eq_of_lt (show (digs ⟨chainIdx, hchain⟩).toNat < 2 ^ 64 by omega)]
      have hlbu : Steps signImage st1c 1 1 ((st1c.setReg t6 (BitVec.ofNat 64 target)).setPC (pcAt IDX_chainStart)) :=
        (step_lbu hf_lbu hv_dig).of_state_eq (by rw [hbyte_dig]; rfl)
      set st2 := (st1c.setReg t6 (BitVec.ofNat 64 target)).setPC (pcAt IDX_chainStart)
      have hblkLD_ge : 2 ≤ blkChainSLoadDig.res.steps ∧ 2 ≤ blkChainSLoadDig.res.cycles := by decide
      refine ⟨3, 3, st2, by omega, by omega, Steps.trans hbeq (Steps.trans hadd_step hlbu), rfl,
        hr1.2.1, hr1.2.2.1, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ => rfl⟩
  obtain ⟨d1, c1, st2, hd1, hc1, hst2, h2_pc, h2_gp, h2_s11, h2_t1, h2_t6, h2_a4, h2_ra, h2_cs, h2_mem⟩ := hmid
  have hblkSt := (pathRun_sound cfgNA signImage (pcAt IDX_chainLoop) st2 10
    (pcAt IDX_chainStart) stGpS11 blkChainSStart.res blkChainSStart (by intro _ h; cases h)).1
  rw [stGpS11_toState_eq st2 (pcAt IDX_chainStart) h2_pc h2_gp h2_s11] at hblkSt
  set st3 := blkChainSStart.res.toState st2
  have hr3 := blkChainSStart_regs st2
  have hpre := Steps.trans hblkS (Steps.trans hst2 hblkSt)
  set dpre := blkChainSSetup.res.steps + (d1 + blkChainSStart.res.steps)
  set cpre := blkChainSSetup.res.cycles + (c1 + blkChainSStart.res.cycles)
  have hdpre_le : dpre ≤ blkChainSSetup.res.steps + 1 + blkChainSLoadDig.res.steps + blkChainSStart.res.steps := by
    dsimp only [dpre]; omega
  have hcpre_le : cpre ≤ blkChainSSetup.res.cycles + 1 + blkChainSLoadDig.res.cycles + blkChainSStart.res.cycles := by
    dsimp only [cpre]; omega
  have hfuel_split : fuel = (fuel - dpre) + dpre := by unfold S_CHAIN_S_MAX at hfuel; omega
  rw [hfuel_split, map_execute_steps hpre (fuel - dpre) k]
  have hspec_eq : digsOpt.elim
      ((fun ep => (ep, 0#128)) <$> wotsChain layer treeIdx leafIdx chainIdx 0 WOTS_MAX_STEP node)
      (fun digs => wotsChainHarvest layer treeIdx leafIdx chainIdx
          (digs ⟨chainIdx, hchain⟩).toNat 0 WOTS_MAX_STEP node 0#128) =
      wotsChainHarvest layer treeIdx leafIdx chainIdx target 0 WOTS_MAX_STEP node 0#128 := by
    cases digsOpt with
    | none =>
      exact (wotsChainHarvest_64 layer treeIdx leafIdx chainIdx WOTS_MAX_STEP 0 node 0#128 (by simp)).symm
    | some digs => rfl
  rw [hspec_eq]
  have h3_cs : CalleeSavedEq s st3 :=
    calleeSaved_trans (calleeSaved_trans h1_cs h2_cs)
      ⟨rfl, h2_gp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2_s11.symm⟩
  have h3_m0 : st3.getMem 0x2000#64 = hdrW0 TAG_CHAIN (layerByte layer) (addr48 treeIdx) := by
    change st2.getMem 0x2000#64 = _; rw [h2_mem, hm1.1, hs10]; exact w0Base_or_tag layer treeIdx TAG_CHAIN
  have h3_m2 : st3.getMem 0x2010#64 = lo64 node := by
    change st2.getMem 0x2010#64 = _; rw [h2_mem, hm1.2.1, ha2]
  have h3_m3 : st3.getMem 0x2018#64 = hi64 node := by
    change st2.getMem 0x2018#64 = _; rw [h2_mem, hm1.2.2.1, ha3]
  have h3_m4 : st3.getMem 0x2020#64 = 0#64 := by change st2.getMem 0x2020#64 = _; rw [h2_mem, hm1.2.2.2.1]
  have h3_m5 : st3.getMem 0x2028#64 = 0#64 := by change st2.getMem 0x2028#64 = _; rw [h2_mem, hm1.2.2.2.2.1]
  have h3_m6 : st3.getMem 0x2030#64 = 0#64 := by change st2.getMem 0x2030#64 = _; rw [h2_mem, hm1.2.2.2.2.2.1]
  have h3_m7 : st3.getMem 0x2038#64 = 0#64 := by change st2.getMem 0x2038#64 = _; rw [h2_mem, hm1.2.2.2.2.2.2]
  have h3_ra : st3.getReg ra = s.getReg ra := hr3.2.2.2.2.2.2.2.2.trans (h2_ra.trans hr1.2.2.2.2.2.2.2.2)
  exact exec_wotsChainSignLoop layer treeIdx leafIdx chainIdx target hleaf hchain htgt_le
    WOTS_MAX_STEP 0 node 0#128 st3 (fuel - dpre) _ cont (by simp)
    (by unfold S_CHAIN_S_MAX at hfuel; omega)
    hr3.1 hr3.2.1 hr3.2.2.1 (hr3.2.2.2.1.trans (h2_t1.trans h1_t1))
    hr3.2.2.2.2.1 hr3.2.2.2.2.2.1 (hr3.2.2.2.2.2.2.1.trans h2_t6)
    (hr3.2.2.2.2.2.2.2.1.trans (h2_a4.trans h1_a4)) (by rw [h3_ra]; exact hra)
    h3_m0 h3_m2 h3_m3 h3_m4 h3_m5 h3_m6 h3_m7 (fun h => by omega)
    (fun ep sv s' steps' cyc' hst' hcy' hpc' ha0' ha1' hcs' hsv' hfr' hno' => by
      have hsub_eq : fuel - dpre - steps' = fuel - (dpre + steps') := by omega
      have hch : (fun r : Execution => k ((r.charge cyc' WOTS_MAX_STEP).charge cpre 0)) =
          (fun r : Execution => k (r.charge (cyc' + cpre) WOTS_MAX_STEP)) := by
        funext r; simp only [charge_charge, Nat.add_comm, Nat.add_zero]
      rw [hsub_eq, hch]
      exact hcont ep sv s' (dpre + steps') (cyc' + cpre)
        (by unfold S_CHAIN_S_MAX; omega) (by unfold C_CHAIN_S_MAX; omega)
        (hpc'.trans h3_ra) ha0' ha1' (calleeSaved_trans h3_cs hcs')
        (fun hsome => hsv' (by cases digsOpt with | none => simp at hsome | some digs => simp only [target, Option.elim_some]; have := (digs ⟨chainIdx, hchain⟩).isLt; omega))
        (fun a ha => (hfr' a ha).trans ((h2_mem a).trans (h1_frame a ⟨ha.1, ha.2.1⟩)))
        (fun hnone a ha => (hno' (by cases digsOpt with | none => rfl | some _ => simp at hnone) a ha).trans ((h2_mem a).trans (h1_frame a ha))))


/-! ### Level 2: `procWotsLeafSign` (`idx 500..584`) -/

def S_LEAF_PAIR_S_ITER : Nat :=
  1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps +
  S_CHAIN_S_MAX + blkLeafSPairMid1.res.steps + S_CHAIN_S_MAX + blkLeafSPairEnd.res.steps

def C_LEAF_PAIR_S_ITER : Nat :=
  1 + blkLeafSPairPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES + blkLeafSPairMid0.res.cycles +
  C_CHAIN_S_MAX + blkLeafSPairMid1.res.cycles + C_CHAIN_S_MAX + blkLeafSPairEnd.res.cycles

def COMP_LEAF_PAIR : Nat := 1 + WOTS_MAX_STEP + WOTS_MAX_STEP

def S_LEAF_S_MAX : Nat :=
  blkLeafSEnter.res.steps + 2 + blkLeafSHarvInit.res.steps +
  (WOTS_PAIRS * S_LEAF_PAIR_S_ITER + 1) +
  blkLeafSPkSetup.res.steps + (7 * 40 + 2) + blkLeafSPkTail.res.steps + 1 +
  blkLeafSPkPostHash.res.steps + 1

def C_LEAF_S_MAX : Nat :=
  blkLeafSEnter.res.cycles + 2 + blkLeafSHarvInit.res.cycles +
  (WOTS_PAIRS * C_LEAF_PAIR_S_ITER + 1) +
  blkLeafSPkSetup.res.cycles + (7 * 40 + 2) + blkLeafSPkTail.res.cycles +
  ORACLE_QUERY_RISCV_CYCLES * 6 + blkLeafSPkPostHash.res.cycles + 1

/-- Spec-side unified WOTS leaf pair loop matching both harvest (`some digs`) and no-harvest (`none`). -/
def wotsLeafPairsOpt (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (digsOpt : Option (Fin 20 → BitVec 6)) (rem pairIdx : Nat)
    (pks sig : Fin 20 → Bytes 16) :
    OracleComp HashSpec ((Fin 20 → Bytes 16) × (Fin 20 → Bytes 16)) :=
  digsOpt.elim
    ((fun pks' => (pks', fun _ => 0#128)) <$> wotsLeafPairsPure layer treeIdx leafIdx sk rem pairIdx pks)
    (fun digs => wotsLeafPairs layer treeIdx leafIdx sk (some digs) rem pairIdx pks sig)

theorem wotsLeafPairsOpt_zero (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (digsOpt : Option (Fin 20 → BitVec 6)) (pairIdx : Nat) (pks sig : Fin 20 → Bytes 16) :
    wotsLeafPairsOpt layer treeIdx leafIdx sk digsOpt 0 pairIdx pks sig =
      pure (pks, digsOpt.elim (fun _ => 0#128) (fun _ => sig)) := by
  cases digsOpt <;> simp [wotsLeafPairsOpt, wotsLeafPairsPure, wotsLeafPairs]

theorem wotsLeafPairsOpt_succ (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (digsOpt : Option (Fin 20 → BitVec 6)) (rem pairIdx : Nat) (hp : pairIdx < 10)
    (pks sig : Fin 20 → Bytes 16) :
    wotsLeafPairsOpt layer treeIdx leafIdx sk digsOpt (rem + 1) pairIdx pks sig = (do
      let (s0, s1) ← hashPrf2Wots layer treeIdx leafIdx pairIdx sk
      let (ep0, hv0) ← digsOpt.elim
        ((fun ep => (ep, 0#128)) <$> wotsChain layer treeIdx leafIdx (2 * pairIdx) 0 WOTS_MAX_STEP s0)
        (fun digs => wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx)
          (digs ⟨2 * pairIdx, by omega⟩).toNat 0 WOTS_MAX_STEP s0 0#128)
      let (ep1, hv1) ← digsOpt.elim
        ((fun ep => (ep, 0#128)) <$> wotsChain layer treeIdx leafIdx (2 * pairIdx + 1) 0 WOTS_MAX_STEP s1)
        (fun digs => wotsChainHarvest layer treeIdx leafIdx (2 * pairIdx + 1)
          (digs ⟨2 * pairIdx + 1, by omega⟩).toNat 0 WOTS_MAX_STEP s1 0#128)
      let pks' : Fin 20 → Bytes 16 := fun j =>
        if j.val == 2 * pairIdx then ep0 else if j.val == 2 * pairIdx + 1 then ep1 else pks j
      let sig' : Fin 20 → Bytes 16 := fun j =>
        if j.val == 2 * pairIdx then hv0 else if j.val == 2 * pairIdx + 1 then hv1 else sig j
      wotsLeafPairsOpt layer treeIdx leafIdx sk digsOpt rem (pairIdx + 1) pks' sig') := by
  cases digsOpt with
  | none =>
    simp only [wotsLeafPairsOpt, Option.elim_none, wotsLeafPairsPure, map_bind]
    refine bind_congr fun p => ?_
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun ep0 => ?_
    simp only [Function.comp_def, pure_bind]
    rw [map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr fun ep1 => ?_
    simp only [Function.comp_def, pure_bind]
  | some digs =>
    simp only [wotsLeafPairsOpt, Option.elim_some, wotsLeafPairs, harvestDigit]
    have h0 : 2 * pairIdx < 20 := by omega
    have h1 : 2 * pairIdx + 1 < 20 := by omega
    simp only [h0, h1, ↓reduceDIte]

theorem wotsLeafGen_eq_opt (layer : Fin 5) (treeIdx leafIdx : Nat) (sk : SecretKey)
    (digsOpt : Option (Fin 20 → BitVec 6)) :
    wotsLeafGen layer treeIdx leafIdx sk digsOpt = (do
      let (pks, sig) ← wotsLeafPairsOpt layer treeIdx leafIdx sk digsOpt WOTS_PAIRS 0
        (fun _ => 0#128) (fun _ => 0#128)
      let pk ← hashWotsPk layer treeIdx leafIdx pks
      pure (pk, digsOpt.map fun _ => sig)) := by
  cases digsOpt with
  | some digs => rfl
  | none =>
    simp only [wotsLeafGen, wotsLeafPairsOpt, Option.elim_none, Option.map_none]
    have hf := wotsLeafPairs_fst_eq_pure layer treeIdx leafIdx sk none WOTS_PAIRS 0
      (fun _ => 0#128) (fun _ => 0#128)
    rw [← hf, map_eq_bind_pure_comp, map_eq_bind_pure_comp, bind_assoc, bind_assoc]
    refine bind_congr fun p => ?_
    simp only [Function.comp_def, pure_bind]

/-- Registers preserved by `wotsLeafPairs` (all callee-saved except `s1`). -/
def LeafPairsRegsEq (st1 st2 : MachineState) : Prop :=
  st2.getReg sp = st1.getReg sp ∧
  st2.getReg gp = st1.getReg gp ∧
  st2.getReg s0 = st1.getReg s0 ∧
  st2.getReg s2 = st1.getReg s2 ∧
  st2.getReg s3 = st1.getReg s3 ∧
  st2.getReg s4 = st1.getReg s4 ∧
  st2.getReg s5 = st1.getReg s5 ∧
  st2.getReg s6 = st1.getReg s6 ∧
  st2.getReg s7 = st1.getReg s7 ∧
  st2.getReg s8 = st1.getReg s8 ∧
  st2.getReg s9 = st1.getReg s9 ∧
  st2.getReg s10 = st1.getReg s10 ∧
  st2.getReg s11 = st1.getReg s11

private theorem leafPairsRegs_trans {s1 s2 s3 : MachineState}
    (h1 : LeafPairsRegsEq s1 s2) (h2 : LeafPairsRegsEq s2 s3) : LeafPairsRegsEq s1 s3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem leafPairsRegs_of_cs {s1 s2 : MachineState} (h : CalleeSavedEq s1 s2) :
    LeafPairsRegsEq s1 s2 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1,
   h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! #### Top-level block accessor lemmas for `procWotsLeafSign` -/

private theorem blkLeafSPairPreHash_regs (s : MachineState) :
    (blkLeafSPairPreHash.res.toState s).pc = pcAt IDX_hashEcall ∧
    (blkLeafSPairPreHash.res.toState s).getReg .x5 = 0 ∧
    (blkLeafSPairPreHash.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkLeafSPairPreHash.res.toState s).getReg .x11 = 64#64 ∧
    (blkLeafSPairPreHash.res.toState s).getReg .x12 = 0x2180#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem blkLeafSPairPreHash_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkLeafSPairPreHash.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkLeafSPairPreHash_mem (s : MachineState) :
    (blkLeafSPairPreHash.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 3#64) ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2008#64 = ((s.getReg s1 <<< 16) ||| s.getReg s0) ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2010#64 = s.getMem 0x20#64 ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2018#64 = s.getMem 0x28#64 ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2020#64 = s.getMem 0x30#64 ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2028#64 = s.getMem 0x38#64 ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2030#64 = 0#64 ∧
    (blkLeafSPairPreHash.res.toState s).getMem 0x2038#64 = 0#64 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPairPreHash.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl

private theorem blkLeafSPairPreHash_frame (s : MachineState) (a : Word)
    (h : a.toNat < 0x2000 ∨ 0x2040 ≤ a.toNat) :
    (blkLeafSPairPreHash.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; dsimp only [blkLeafSPairPreHash.res]
  repeat rw [memEval_const_ne _ _ _ _ _ (by intro heq; subst heq; simp only [BitVec.toNat_ofNat] at h; omega)]
  rfl

private theorem blkLeafSPairMid0_regs (s : MachineState) :
    (blkLeafSPairMid0.res.toState s).pc = pcAt IDX_procWotsChainSign ∧
    (blkLeafSPairMid0.res.toState s).getReg ra = pcAt 473 ∧
    (blkLeafSPairMid0.res.toState s).getReg a0 = s.getReg s0 ∧
    (blkLeafSPairMid0.res.toState s).getReg a1 = (s.getReg s1 <<< 1) ∧
    (blkLeafSPairMid0.res.toState s).getReg a2 = s.getMem 0x2180#64 ∧
    (blkLeafSPairMid0.res.toState s).getReg a3 = s.getMem 0x2188#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkLeafSPairMid0_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkLeafSPairMid0.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkLeafSPairMid0_mem (s : MachineState) :
    (blkLeafSPairMid0.res.toState s).getMem 0x21E0#64 = s.getMem 0x2190#64 ∧
    (blkLeafSPairMid0.res.toState s).getMem 0x21E8#64 = s.getMem 0x2198#64 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPairMid0.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl

private theorem blkLeafSPairMid0_frame (s : MachineState) (a : Word)
    (h0 : a ≠ 0x21E0#64) (h1 : a ≠ 0x21E8#64) :
    (blkLeafSPairMid0.res.toState s).getMem a = s.getMem a := by
  rw [Result_toState_getMem]; dsimp only [blkLeafSPairMid0.res]
  rw [memEval_const_ne _ _ _ _ _ h1, memEval_const_ne _ _ _ _ _ h0]; rfl

private theorem blkLeafSPairMid1_regs (s : MachineState) :
    (blkLeafSPairMid1.res.toState s).pc = pcAt IDX_procWotsChainSign ∧
    (blkLeafSPairMid1.res.toState s).getReg ra = pcAt 483 ∧
    (blkLeafSPairMid1.res.toState s).getReg a0 = s.getReg s0 ∧
    (blkLeafSPairMid1.res.toState s).getReg a1 = (s.getReg s1 <<< 1) + 1#64 ∧
    (blkLeafSPairMid1.res.toState s).getReg a2 = s.getMem 0x21E0#64 ∧
    (blkLeafSPairMid1.res.toState s).getReg a3 = s.getMem 0x21E8#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkLeafSPairMid1_cs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    CalleeSavedEq s (blkLeafSPairMid1.res.toState s) :=
  ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩

private theorem blkLeafSPairMid1_mem (s : MachineState) (pairIdx : Nat) (hp : pairIdx < 10)
    (hs1 : s.getReg s1 = BitVec.ofNat 64 pairIdx) :
    (blkLeafSPairMid1.res.toState s).getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx)) = s.getReg a0 ∧
    (blkLeafSPairMid1.res.toState s).getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8)) = s.getReg a1 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx) →
      a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8) →
      (blkLeafSPairMid1.res.toState s).getMem a = s.getMem a) := by
  have haddr : ∀ off : Nat, off ≤ 24 →
      ((s.getReg s1 <<< 5) + BitVec.ofNat 64 (0x2280 + off) : Word).toNat = ADDR_WOTS_PK + 32 * pairIdx + off := by
    intro off hoff; rw [hs1]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPairMid1.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2288#64 : Word) = BitVec.ofNat 64 (0x2280 + 8) from rfl, haddr 8 (by omega)]
          simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
      memEval_cons_eq _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2280#64 : Word) = BitVec.ofNat 64 (0x2280 + 0) from rfl, haddr 0 (by omega)]
          simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPairMid1.res]
    rw [memEval_cons_eq _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2288#64 : Word) = BitVec.ofNat 64 (0x2280 + 8) from rfl, haddr 8 (by omega)]
          simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)]; rfl
  · intro a hne0 hne1
    rw [Result_toState_getMem]; dsimp only [blkLeafSPairMid1.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2288#64 : Word) = BitVec.ofNat 64 (0x2280 + 8) from rfl, haddr 8 (by omega)]
          intro h; exact hne1 (BitVec.eq_of_toNat_eq (by rw [h]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega))),
      memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2280#64 : Word) = BitVec.ofNat 64 (0x2280 + 0) from rfl, haddr 0 (by omega)]
          intro h; exact hne0 (BitVec.eq_of_toNat_eq (by rw [h]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)))]
    rfl

private theorem blkLeafSPairEnd_regs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkLeafSPairEnd.res.toState s).pc = pcAt IDX_leafPairLoop ∧
    (blkLeafSPairEnd.res.toState s).getReg s1 = s.getReg s1 + 1#64 ∧
    LeafPairsRegsEq s (blkLeafSPairEnd.res.toState s) :=
  ⟨rfl, rfl, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩⟩

private theorem blkLeafSPairEnd_mem (s : MachineState) (pairIdx : Nat) (hp : pairIdx < 10)
    (hs1 : s.getReg s1 = BitVec.ofNat 64 pairIdx) :
    (blkLeafSPairEnd.res.toState s).getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 16)) = s.getReg a0 ∧
    (blkLeafSPairEnd.res.toState s).getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 24)) = s.getReg a1 ∧
    (∀ a : Word, a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 16) →
      a ≠ BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 24) →
      (blkLeafSPairEnd.res.toState s).getMem a = s.getMem a) := by
  have haddr : ∀ off : Nat, off ≤ 24 →
      ((s.getReg s1 <<< 5) + BitVec.ofNat 64 (0x2280 + off) : Word).toNat = ADDR_WOTS_PK + 32 * pairIdx + off := by
    intro off hoff; rw [hs1]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPairEnd.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2298#64 : Word) = BitVec.ofNat 64 (0x2280 + 24) from rfl, haddr 24 (by omega)]
          simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega),
      memEval_cons_eq _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2290#64 : Word) = BitVec.ofNat 64 (0x2280 + 16) from rfl, haddr 16 (by omega)]
          simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPairEnd.res]
    rw [memEval_cons_eq _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2298#64 : Word) = BitVec.ofNat 64 (0x2280 + 24) from rfl, haddr 24 (by omega)]
          simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)]; rfl
  · intro a hne0 hne1
    rw [Result_toState_getMem]; dsimp only [blkLeafSPairEnd.res]
    rw [memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2298#64 : Word) = BitVec.ofNat 64 (0x2280 + 24) from rfl, haddr 24 (by omega)]
          intro h; exact hne1 (BitVec.eq_of_toNat_eq (by rw [h]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega))),
      memEval_cons_ne _ _ _ _ _ (by
          dsimp only [Addr.eval, E.eval, BinOp.eval]; rw [show Reg.x9 = s1 from rfl, show ((5#64 : Word).toNat % 64) = 5 from rfl, show (0x2290#64 : Word) = BitVec.ofNat 64 (0x2280 + 16) from rfl, haddr 16 (by omega)]
          intro h; exact hne0 (BitVec.eq_of_toNat_eq (by rw [h]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega)))]
    rfl

private theorem blkLeafSEnter_regs (s : MachineState) :
    (blkLeafSEnter.res.toState s).pc = pcAt 442 ∧
    (blkLeafSEnter.res.toState s).getReg sp = s.getReg sp + BitVec.ofInt 64 (-32) ∧
    (blkLeafSEnter.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkLeafSEnter.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkLeafSEnter.res.toState s).getReg s0 = s.getReg a1 ∧
    (blkLeafSEnter.res.toState s).getReg t0 = s.getMem 0x3368#64 ∧
    (blkLeafSEnter.res.toState s).getReg t1 = 0#64 ∧
    (blkLeafSEnter.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkLeafSEnter.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkLeafSEnter.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkLeafSEnter.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkLeafSEnter.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkLeafSEnter.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkLeafSEnter.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkLeafSEnter.res.toState s).getReg s10 = s.getReg s10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkLeafSEnter_stack (s : MachineState) (hsp_lo : 0xF00000 + 32 ≤ (s.getReg sp).toNat) :
    (blkLeafSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-32)) = s.getReg ra ∧
    (blkLeafSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-24)) = s.getReg s0 ∧
    (blkLeafSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-16)) = s.getReg s1 ∧
    (blkLeafSEnter.res.toState s).getMem (s.getReg sp + BitVec.ofInt 64 (-8)) = s.getReg s2 ∧
    (∀ a : Word, (a.toNat < (s.getReg sp).toNat - 32 ∨ (s.getReg sp).toNat ≤ a.toNat) →
      (blkLeafSEnter.res.toState s).getMem a = s.getMem a) := by
  have h32 : (s.getReg sp + BitVec.ofInt 64 (-32)).toNat = (s.getReg sp).toNat - 32 :=
    sp_add_neg_toNat _ _ 32 (toNat_ofInt_neg 32 (by omega) (by omega)) (by omega) (by omega)
  have h24 : (s.getReg sp + BitVec.ofInt 64 (-24)).toNat = (s.getReg sp).toNat - 24 :=
    sp_add_neg_toNat _ _ 24 (toNat_ofInt_neg 24 (by omega) (by omega)) (by omega) (by omega)
  have h16 : (s.getReg sp + BitVec.ofInt 64 (-16)).toNat = (s.getReg sp).toNat - 16 :=
    sp_add_neg_toNat _ _ 16 (toNat_ofInt_neg 16 (by omega) (by omega)) (by omega) (by omega)
  have h8 : (s.getReg sp + BitVec.ofInt 64 (-8)).toNat = (s.getReg sp).toNat - 8 :=
    sp_add_neg_toNat _ _ 8 (toNat_ofInt_neg 8 (by omega) (by omega)) (by omega) (by omega)
  have h32' : (0xffffffffffffffe0#64 : Word) = BitVec.ofInt 64 (-32) := by decide
  have h24' : (0xffffffffffffffe8#64 : Word) = BitVec.ofInt 64 (-24) := by decide
  have h16' : (0xfffffffffffffff0#64 : Word) = BitVec.ofInt 64 (-16) := by decide
  have h8' : (0xfffffffffffffff8#64 : Word) = BitVec.ofInt 64 (-8) := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkLeafSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h8', h32, h8]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h16', h32, h16]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h24', h32, h24]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h8', h24, h8]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h16', h24, h16]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h24'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h8', h16, h8]; omega),
      memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h16'])]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSEnter.res]
    rw [memEval_cons_eq _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h8'])]; rfl
  · intro a ha
    rw [Result_toState_getMem]; dsimp only [blkLeafSEnter.res]
    rw [memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h8', h8]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h16', h16]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h24', h24]; omega),
      memEval_cons_ne _ _ _ _ _ (by dsimp only [Addr.eval, E.eval]; rw [show Reg.x2 = sp from rfl, h32', h32]; omega)]
    rfl

private theorem blkLeafSHarvInit_regs (s : MachineState) :
    (blkLeafSHarvInit.res.toState s).pc = pcAt IDX_leafPairLoop ∧
    (blkLeafSHarvInit.res.toState s).getReg sp = s.getReg sp ∧
    (blkLeafSHarvInit.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkLeafSHarvInit.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkLeafSHarvInit.res.toState s).getReg s0 = s.getReg s0 ∧
    (blkLeafSHarvInit.res.toState s).getReg s1 = 0#64 ∧
    (blkLeafSHarvInit.res.toState s).getReg s2 = 10#64 ∧
    (blkLeafSHarvInit.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkLeafSHarvInit.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkLeafSHarvInit.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkLeafSHarvInit.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkLeafSHarvInit.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkLeafSHarvInit.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkLeafSHarvInit.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkLeafSHarvInit.res.toState s).getReg s10 = s.getReg s10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkLeafSHarvInit_mem (s : MachineState) :
    (blkLeafSHarvInit.res.toState s).getMem 0x3378#64 = s.getReg t1 ∧
    (∀ a : Word, a ≠ 0x3378#64 → (blkLeafSHarvInit.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkLeafSHarvInit.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a hne; rw [Result_toState_getMem]; dsimp only [blkLeafSHarvInit.res]
    rw [memEval_const_ne _ _ _ _ _ hne]; rfl

private theorem blkLeafSPkSetup_regs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkLeafSPkSetup.res.toState s).pc = pcAt IDX_procMemcpyWords ∧
    (blkLeafSPkSetup.res.toState s).getReg ra = pcAt 496 ∧
    (blkLeafSPkSetup.res.toState s).getReg a0 = 0x2010#64 ∧
    (blkLeafSPkSetup.res.toState s).getReg a1 = 0x2280#64 ∧
    (blkLeafSPkSetup.res.toState s).getReg a2 = 40#64 ∧
    LeafPairsRegsEq s (blkLeafSPkSetup.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩⟩

private theorem blkLeafSPkSetup_mem (s : MachineState) :
    (blkLeafSPkSetup.res.toState s).getMem 0x2000#64 = (s.getReg s10 ||| 5#64) ∧
    (blkLeafSPkSetup.res.toState s).getMem 0x2008#64 = s.getReg s0 ∧
    (∀ a : Word, a ≠ 0x2000#64 → a ≠ 0x2008#64 → (blkLeafSPkSetup.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkSetup.res]
    rw [memEval_const_ne _ _ _ _ _ (by decide), memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkSetup.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a h0 h1; rw [Result_toState_getMem]; dsimp only [blkLeafSPkSetup.res]
    rw [memEval_const_ne _ _ _ _ _ h1, memEval_const_ne _ _ _ _ _ h0]; rfl

private theorem blkLeafSPkTail_regs (s : MachineState)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE) :
    (blkLeafSPkTail.res.toState s).pc = pcAt IDX_hashEcall ∧
    (blkLeafSPkTail.res.toState s).getReg .x5 = 0 ∧
    (blkLeafSPkTail.res.toState s).getReg .x10 = 0x2000#64 ∧
    (blkLeafSPkTail.res.toState s).getReg .x11 = 384#64 ∧
    (blkLeafSPkTail.res.toState s).getReg .x12 = 0x2180#64 ∧
    LeafPairsRegsEq s (blkLeafSPkTail.res.toState s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, hgp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs11.symm⟩⟩

private theorem blkLeafSPkTail_mem (s : MachineState) :
    (blkLeafSPkTail.res.toState s).getMem 0x2150#64 = 0#64 ∧
    (blkLeafSPkTail.res.toState s).getMem 0x2158#64 = 0#64 ∧
    (blkLeafSPkTail.res.toState s).getMem 0x2160#64 = 0#64 ∧
    (blkLeafSPkTail.res.toState s).getMem 0x2168#64 = 0#64 ∧
    (blkLeafSPkTail.res.toState s).getMem 0x2170#64 = 0#64 ∧
    (blkLeafSPkTail.res.toState s).getMem 0x2178#64 = 0#64 ∧
    (∀ a : Word, (a.toNat < 0x2150 ∨ 0x2180 ≤ a.toNat) → (blkLeafSPkTail.res.toState s).getMem a = s.getMem a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by decide)]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    rw [memEval_const_eq _ _ _ _ _ rfl]; rfl
  · intro a ha; rw [Result_toState_getMem]; dsimp only [blkLeafSPkTail.res]
    repeat rw [memEval_const_ne _ _ _ _ _ (by intro heq; subst heq; simp only [BitVec.toNat_ofNat] at ha; omega)]
    rfl

private theorem blkLeafSPkPostHash_regs (s : MachineState) :
    (blkLeafSPkPostHash.res.toState s).pc = pcAt 509 ∧
    (blkLeafSPkPostHash.res.toState s).getReg a0 = s.getMem 0x2180#64 ∧
    (blkLeafSPkPostHash.res.toState s).getReg a1 = s.getMem 0x2188#64 ∧
    (blkLeafSPkPostHash.res.toState s).getReg ra = s.getMem (s.getReg sp) ∧
    (blkLeafSPkPostHash.res.toState s).getReg s0 = s.getMem (s.getReg sp + 8#64) ∧
    (blkLeafSPkPostHash.res.toState s).getReg s1 = s.getMem (s.getReg sp + 16#64) ∧
    (blkLeafSPkPostHash.res.toState s).getReg s2 = s.getMem (s.getReg sp + 24#64) ∧
    (blkLeafSPkPostHash.res.toState s).getReg sp = s.getReg sp + 32#64 ∧
    (blkLeafSPkPostHash.res.toState s).getReg gp = BitVec.ofNat 64 SCRATCH_BASE ∧
    (blkLeafSPkPostHash.res.toState s).getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE ∧
    (blkLeafSPkPostHash.res.toState s).getReg s3 = s.getReg s3 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s4 = s.getReg s4 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s5 = s.getReg s5 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s6 = s.getReg s6 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s7 = s.getReg s7 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s8 = s.getReg s8 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s9 = s.getReg s9 ∧
    (blkLeafSPkPostHash.res.toState s).getReg s10 = s.getReg s10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem blkLeafSPkPostHash_mem (s : MachineState) (a : Word) :
    (blkLeafSPkPostHash.res.toState s).getMem a = s.getMem a := rfl

/-! #### `exec_wotsLeafPairsSign` (`idx 513..558`) -/

theorem exec_wotsLeafPairsSign {α : Type} (layer : Fin 5) (treeIdx leafIdx : Nat)
    (sk : SecretKey) (hleaf : leafIdx < 2 ^ 16)
    (digsOpt : Option (Fin 20 → BitVec 6)) (rem : Nat) :
    ∀ (pairIdx : Nat) (pks sig : Fin 20 → Bytes 16) (s : MachineState) (fuel : Nat)
      (k : Execution → α)
      (cont : ((Fin 20 → Bytes 16) × (Fin 20 → Bytes 16)) → OracleComp HashSpec α),
      pairIdx + rem = WOTS_PAIRS →
      rem * S_LEAF_PAIR_S_ITER + 1 ≤ fuel →
      s.pc = pcAt IDX_leafPairLoop →
      s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE →
      s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE →
      s.getReg s0 = BitVec.ofNat 64 leafIdx →
      s.getReg s1 = BitVec.ofNat 64 pairIdx →
      s.getReg s2 = 10#64 →
      s.getReg s10 = w0Base layer treeIdx →
      SkLoaded sk s →
      s.getMem 0x3378#64 = digsOpt.elim 0#64 (fun _ => 1#64) →
      (∀ digs, digsOpt = some digs → WotsDigitsMem digs s) →
      WotsPkMemS pks (2 * pairIdx) s →
      (∀ digs, digsOpt = some digs → WotsSigMem sig (2 * pairIdx) s) →
      (∀ pks' sig' s' steps cyc,
        steps ≤ rem * S_LEAF_PAIR_S_ITER + 1 →
        cyc ≤ rem * C_LEAF_PAIR_S_ITER + 1 →
        s'.pc = pcAt IDX_leafPairDone →
        LeafPairsRegsEq s s' →
        WotsPkMemS pks' 20 s' →
        (∀ digs, digsOpt = some digs → WotsSigMem sig' 20 s') →
        (∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) →
          (a.toNat < 0x3000 ∨ 0x3140 ≤ a.toNat) → s'.getMem a = s.getMem a) →
        (digsOpt = none → ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) →
          s'.getMem a = s.getMem a) →
        (fun r => k (r.charge cyc (rem * COMP_LEAF_PAIR))) <$>
          Riscv.execute signImage (fuel - steps) s' = cont (pks', sig')) →
      k <$> Riscv.execute signImage fuel s =
        wotsLeafPairsOpt layer treeIdx leafIdx sk digsOpt rem pairIdx pks sig >>= cont := by
  induction rem with
  | zero =>
    intro pairIdx pks sig s fuel k cont hsum hfuel hpc hgp hs11 hs0 hs1 hs2 hs10 hsk hharv hdigs hpks hsig hcont
    have hp10 : pairIdx = 10 := by unfold WOTS_PAIRS at hsum; omega
    have hf_beq : fetch signImage s = some (.base (.BEQ s1 s2 0xA8#13)) :=
      fetch_sign (i := IDX_leafPairLoop) hpc rfl
    have heq : s.getReg s1 = s.getReg s2 := by rw [hs1, hs2, hp10]
    have hstep : Steps signImage s 1 1 (s.setPC (pcAt IDX_leafPairDone)) :=
      (step_beq_taken hf_beq heq).of_state_eq (by congr 1; rw [hpc]; decide)
    have hfuel' : fuel = (fuel - 1) + 1 := by omega
    rw [hfuel', map_execute_steps hstep, wotsLeafPairsOpt_zero, pure_bind]
    have hch : (fun r : Execution => k (r.charge 1 0)) =
        (fun r : Execution => k (r.charge 1 (0 * COMP_LEAF_PAIR))) := by simp
    rw [hch]
    exact hcont pks (digsOpt.elim (fun _ => 0#128) (fun _ => sig))
      (s.setPC (pcAt IDX_leafPairDone)) 1 1 (by omega) (by omega) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun j hj => by simpa [hp10] using hpks j (by omega))
      (fun digs hsome j hj => by subst hsome; simpa [hp10] using hsig digs rfl j (by omega))
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  | succ rem ih =>
    intro pairIdx pks sig s fuel k cont hsum hfuel hpc hgp hs11 hs0 hs1 hs2 hs10 hsk hharv hdigs hpks hsig hcont
    have hp10 : pairIdx < 10 := by unfold WOTS_PAIRS at hsum; omega
    have hf_beq : fetch signImage s = some (.base (.BEQ s1 s2 0xA8#13)) :=
      fetch_sign (i := IDX_leafPairLoop) hpc rfl
    have hne : s.getReg s1 ≠ s.getReg s2 := by
      rw [hs1, hs2]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hstep0 : Steps signImage s 1 1 (s.setPC (pcAt 448)) :=
      (step_beq_not_taken hf_beq hne).of_state_eq (by congr 1; rw [hpc]; decide)
    set st1 := s.setPC (pcAt 448)
    have hblkPre := (pathRun_sound cfgNA signImage (pcAt IDX_hashEcall) st1 25 (pcAt 448) stGpS11
      blkLeafSPairPreHash.res blkLeafSPairPreHash (fun _ h => nomatch h)).1
    rw [stGpS11_toState_eq st1 (pcAt 448) rfl hgp hs11] at hblkPre
    set st2 := blkLeafSPairPreHash.res.toState st1
    have hr2 := blkLeafSPairPreHash_regs st1
    have h2_cs := blkLeafSPairPreHash_cs st1 hgp hs11
    have hm2 := blkLeafSPairPreHash_mem st1
    have h2_fr := blkLeafSPairPreHash_frame st1
    have hsteps_pre : Steps signImage s (1 + blkLeafSPairPreHash.res.steps)
        (1 + blkLeafSPairPreHash.res.cycles) st2 := Steps.trans hstep0 hblkPre
    have hfuel_iter : S_LEAF_PAIR_S_ITER + rem * S_LEAF_PAIR_S_ITER + 1 ≤ fuel := by
      rw [Nat.succ_mul] at hfuel; omega
    have hfuel1 : fuel = (fuel - (1 + blkLeafSPairPreHash.res.steps) - 1) + 1 +
        (1 + blkLeafSPairPreHash.res.steps) := by
      unfold S_LEAF_PAIR_S_ITER at hfuel_iter; omega
    have hf_ec : fetch signImage st2 = some (.base .ECALL) := fetch_sign (i := IDX_hashEcall) hr2.1 rfl
    have h2_a0 : st2.getReg .x10 = 0x2000#64 := hr2.2.2.1
    have h2_a1 : st2.getReg .x11 = 64#64 := hr2.2.2.2.1
    have h2_a2 : st2.getReg .x12 = 0x2180#64 := hr2.2.2.2.2
    have hv : hashArgumentsValid st2 = true := by
      simp only [hashArgumentsValid, h2_a0, h2_a1, h2_a2]; decide
    have hq_eq : hashInput st2 = qPrf2Wots (layerByte layer) (addr48 treeIdx)
        (addr16 leafIdx) (addr16 pairIdx) sk := by
      rw [hashInput_eq_words st2 0 h2_a1 (by decide) (by rw [h2_a0]; decide), h2_a0]
      have hw : st2.readWords 0x2000#64 8 =
          [ hdrW0 TAG_PRF2_WOTS (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) (addr16 pairIdx) 0 0,
            sk.extractLsb' 0 64, sk.extractLsb' 64 64,
            sk.extractLsb' 128 64, sk.extractLsb' 192 64,
            0#64, 0#64 ] := by
        refine readWords_eq_of_getElem st2
          [ hdrW0 TAG_PRF2_WOTS (layerByte layer) (addr48 treeIdx),
            hdrW1 (addr16 leafIdx) (addr16 pairIdx) 0 0,
            sk.extractLsb' 0 64, sk.extractLsb' 64 64,
            sk.extractLsb' 128 64, sk.extractLsb' 192 64,
            0#64, 0#64 ] 0x2000#64 ?_; intro i hi
        have hlt : i < 8 := hi
        match i with
        | 0 => exact hm2.1.trans (by rw [show st1.getReg s10 = w0Base layer treeIdx from hs10]; exact w0Base_or_tag layer treeIdx TAG_PRF2_WOTS)
        | 1 =>
          exact hm2.2.1.trans (by
            change (s.getReg s1 <<< 16 ||| s.getReg s0) = _
            rw [hs1, hs0]; exact w1_2_eq leafIdx pairIdx hleaf (by omega))
        | 2 => exact hm2.2.2.1.trans hsk.1
        | 3 => exact hm2.2.2.2.1.trans hsk.2.1
        | 4 => exact hm2.2.2.2.2.1.trans hsk.2.2.1
        | 5 => exact hm2.2.2.2.2.2.1.trans hsk.2.2.2
        | 6 => exact hm2.2.2.2.2.2.2.1
        | 7 => exact hm2.2.2.2.2.2.2.2
      rw [hw]; exact queryOfWords_qPrf2Wots ..
    rw [hfuel1, map_execute_steps hsteps_pre, map_execute_hash _ hf_ec hr2.2.1 hv,
      hq_eq, blocks_qPrf2Wots, Nat.mul_one]
    conv_rhs =>
      rw [wotsLeafPairsOpt_succ layer treeIdx leafIdx sk digsOpt rem pairIdx hp10 pks sig]
      simp only [hashPrf2Wots, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
    refine bind_congr fun prfAns => ?_
    set st3 := writeHash st2 prfAns
    have hwh := getMem_writeHash_2180 st2 prfAns hr2.2.2.2.2
    have h3_gp : st3.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
      rw [show st3 = writeHash st2 prfAns from rfl, getReg_writeHash]; exact h2_cs.2.1.trans hgp
    have h3_s11 : st3.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := by
      rw [show st3 = writeHash st2 prfAns from rfl, getReg_writeHash]; exact h2_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11
    have h3_pc : st3.pc = pcAt IDX_hashRet := by
      rw [show st3 = writeHash st2 prfAns from rfl, pc_writeHash, hr2.1]
      apply BitVec.eq_of_toNat_eq; decide
    have h3_cs : CalleeSavedEq s st3 :=
      calleeSaved_trans h2_cs ⟨getReg_writeHash .., getReg_writeHash .., getReg_writeHash ..,
        getReg_writeHash .., getReg_writeHash .., getReg_writeHash .., getReg_writeHash ..,
        getReg_writeHash .., getReg_writeHash .., getReg_writeHash .., getReg_writeHash ..,
        getReg_writeHash .., getReg_writeHash .., getReg_writeHash ..⟩
    have hblkMid0 := (pathRun_sound cfgNA signImage (pcAt IDX_procWotsChainSign) st3 15 (pcAt IDX_hashRet) (stRet (pcAt 464))
      blkLeafSPairMid0.res blkLeafSPairMid0 (fun _ h => nomatch h)).1
    rw [stRet_toState_eq st3 (pcAt IDX_hashRet) (pcAt 464) h3_pc h3_gp h3_s11
      (getReg_a5_writeHash st2 prfAns _ rfl)] at hblkMid0
    set st4 := blkLeafSPairMid0.res.toState st3
    have hr4 := blkLeafSPairMid0_regs st3
    have h4_cs := calleeSaved_trans h3_cs (blkLeafSPairMid0_cs st3 h3_gp h3_s11)
    have hm4 := blkLeafSPairMid0_mem st3
    have h4_fr := blkLeafSPairMid0_frame st3
    have h3_out : ∀ a : Word, OutsideChainScratch a → st3.getMem a = s.getMem a := fun a ha => by
      rw [getMem_writeHash_2180_frame st2 prfAns a hr2.2.2.2.2 ha.2, h2_fr a ha.1]; rfl
    have h4_out : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x21F0 ≤ a.toNat) → st4.getMem a = s.getMem a := fun a ha => by
      rw [h4_fr a (by intro h; subst h; simp at ha) (by intro h; subst h; simp at ha)]
      exact h3_out a ⟨by omega, by omega⟩
    have h4_aux0 : st4.getMem 0x21E0#64 = lo64 (splitPrf2 prfAns).2 := by
      rw [hm4.1, hwh.2.2.1, lo64_splitPrf2_snd]
    have h4_aux1 : st4.getMem 0x21E8#64 = hi64 (splitPrf2 prfAns).2 := by
      rw [hm4.2, hwh.2.2.2, hi64_splitPrf2_snd]
    have hfuel2 : fuel - (1 + blkLeafSPairPreHash.res.steps) - 1 =
        (fuel - (1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps)) +
        blkLeafSPairMid0.res.steps := by
      unfold S_LEAF_PAIR_S_ITER at hfuel_iter; omega
    rw [hfuel2, map_execute_steps hblkMid0]
    have h4_a0 : st4.getReg a0 = BitVec.ofNat 64 leafIdx := hr4.2.2.1.trans (h3_cs.2.2.1.trans hs0)
    have h4_a1 : st4.getReg a1 = BitVec.ofNat 64 (2 * pairIdx) := by
      rw [hr4.2.2.2.1, h3_cs.2.2.2.1, hs1]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h4_a2 : st4.getReg a2 = lo64 (splitPrf2 prfAns).1 := by rw [hr4.2.2.2.2.1, hwh.1, lo64_splitPrf2_fst]
    have h4_a3 : st4.getReg a3 = hi64 (splitPrf2 prfAns).1 := by rw [hr4.2.2.2.2.2, hwh.2.1, hi64_splitPrf2_fst]
    -- Call 1: procWotsChainSign for chain 2 * pairIdx
    exact exec_wotsChainSign layer treeIdx leafIdx (2 * pairIdx) hleaf (by omega) digsOpt
      (splitPrf2 prfAns).1 st4
      (fuel - (1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps))
      _ _
      (by unfold S_LEAF_PAIR_S_ITER at hfuel_iter; omega)
      hr4.1 (h4_cs.2.1.trans hgp) (h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11)
      (h4_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs10)
      h4_a0 h4_a1 h4_a2 h4_a3 (by rw [hr4.2.1]; decide)
      ((h4_out 0x3378#64 (by decide)).trans (by cases digsOpt <;> simpa using hharv))
      (fun digs hsome => WotsDigitsMem_of_mem_eq (hdigs digs hsome) (fun a hlo _ => h4_out a (Or.inr (by omega))))
      (fun ep0 hv0 st5 steps0 cyc0 hst0 hcy0 h5_pc h5_a0 h5_a1 h5_cs' h5_hv0 h5_fr0 h5_no0 => by
        have h5_cs := calleeSaved_trans h4_cs h5_cs'
        have h5_gp : st5.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h5_cs.2.1.trans hgp
        have h5_s11 : st5.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h5_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11
        have h5_s1 : st5.getReg s1 = BitVec.ofNat 64 pairIdx := h5_cs.2.2.2.1.trans hs1
        have h5_pc' : st5.pc = pcAt 473 := h5_pc.trans hr4.2.1
        have haddr_pk : ∀ off : Nat, off ≤ 24 →
            ((st5.getReg s1 <<< 5) + BitVec.ofNat 64 (0x2280 + off) : Word).toNat =
              ADDR_WOTS_PK + 32 * pairIdx + off := by
          intro off hoff; rw [h5_s1]
          simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
            ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega
        have hobl1 : ∀ o ∈ blkLeafSPairMid1.res.st.obl, o.holds st5 := by
          intro o ho; simp only [blkLeafSPairMid1.res, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
          · change (0x21E8#64 : Word) ≠ (st5.getReg s1 <<< 5) + 0x2280#64
            intro h; have := congrArg BitVec.toNat h; rw [haddr_pk 0 (by omega)] at this
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change (0x21E8#64 : Word) ≠ (st5.getReg s1 <<< 5) + 0x2288#64
            intro h; have := congrArg BitVec.toNat h; rw [haddr_pk 8 (by omega)] at this
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change (0x21E0#64 : Word) ≠ (st5.getReg s1 <<< 5) + 0x2280#64
            intro h; have := congrArg BitVec.toNat h; rw [haddr_pk 0 (by omega)] at this
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change (0x21E0#64 : Word) ≠ (st5.getReg s1 <<< 5) + 0x2288#64
            intro h; have := congrArg BitVec.toNat h; rw [haddr_pk 8 (by omega)] at this
            simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this; omega
          · change accessValid ((st5.getReg s1 <<< 5) + 0x2288#64) 8 = true
            exact accessValid_8_of_bounds
              (by rw [haddr_pk 8 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega)
              (by rw [haddr_pk 8 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, MEMORY_BYTES]; omega)
          · change accessValid ((st5.getReg s1 <<< 5) + 0x2280#64) 8 = true
            exact accessValid_8_of_bounds
              (by rw [haddr_pk 0 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega)
              (by rw [haddr_pk 0 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, MEMORY_BYTES]; omega)
        have hblkMid1 := (pathRun_sound cfgNA signImage (pcAt IDX_procWotsChainSign) st5 15 (pcAt 473) stGpS11
          blkLeafSPairMid1.res blkLeafSPairMid1 hobl1).1
        rw [stGpS11_toState_eq st5 (pcAt 473) h5_pc' h5_gp h5_s11] at hblkMid1
        set st6 := blkLeafSPairMid1.res.toState st5
        have hr6 := blkLeafSPairMid1_regs st5
        have h6_cs := calleeSaved_trans h5_cs (blkLeafSPairMid1_cs st5 h5_gp h5_s11)
        have hm6 := blkLeafSPairMid1_mem st5 pairIdx hp10 h5_s1
        have hfuel3 : fuel - (1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps) - steps0 =
            (fuel - (1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps + steps0 + blkLeafSPairMid1.res.steps)) +
            blkLeafSPairMid1.res.steps := by
          unfold S_LEAF_PAIR_S_ITER at hfuel_iter; omega
        rw [hfuel3, map_execute_steps hblkMid1]
        have h6_a0 : st6.getReg a0 = BitVec.ofNat 64 leafIdx := hr6.2.2.1.trans (h5_cs.2.2.1.trans hs0)
        have h6_a1 : st6.getReg a1 = BitVec.ofNat 64 (2 * pairIdx + 1) := by
          rw [hr6.2.2.2.1, h5_s1]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        have h6_a2 : st6.getReg a2 = lo64 (splitPrf2 prfAns).2 := by
          rw [hr6.2.2.2.2.1, h5_fr0 0x21E0#64 ⟨by decide, by decide,
            by intro h; have := congrArg BitVec.toNat h; simp [SIGN_SCRATCH_BASE] at this; omega,
            by intro h; have := congrArg BitVec.toNat h; simp [SIGN_SCRATCH_BASE] at this; omega⟩, h4_aux0]
        have h6_a3 : st6.getReg a3 = hi64 (splitPrf2 prfAns).2 := by
          rw [hr6.2.2.2.2.2, h5_fr0 0x21E8#64 ⟨by decide, by decide,
            by intro h; have := congrArg BitVec.toNat h; simp [SIGN_SCRATCH_BASE] at this; omega,
            by intro h; have := congrArg BitVec.toNat h; simp [SIGN_SCRATCH_BASE] at this; omega⟩, h4_aux1]
        have h6_out_pk : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) → st6.getMem a = st5.getMem a := fun a ha =>
          hm6.2.2 a
            (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)
            (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)
        have h5_out_sign : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) →
            (a.toNat < 0x3000 ∨ 0x3140 ≤ a.toNat) → st5.getMem a = s.getMem a := fun a ha hs => by
          rw [h5_fr0 a ⟨by omega, by omega,
            by intro h; subst h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at hs; omega,
            by intro h; subst h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at hs; omega⟩]
          exact h4_out a (by omega)
        -- Call 2: procWotsChainSign for chain 2 * pairIdx + 1
        exact exec_wotsChainSign layer treeIdx leafIdx (2 * pairIdx + 1) hleaf (by omega) digsOpt
          (splitPrf2 prfAns).2 st6
          (fuel - (1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps + steps0 + blkLeafSPairMid1.res.steps))
          _ _
          (by unfold S_LEAF_PAIR_S_ITER at hfuel_iter; omega)
          hr6.1 (h6_cs.2.1.trans hgp) (h6_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11)
          (h6_cs.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hs10)
          h6_a0 h6_a1 h6_a2 h6_a3 (by rw [hr6.2.1]; decide)
          ((h6_out_pk 0x3378#64 (by decide)).trans ((h5_out_sign 0x3378#64 (by decide) (by decide)).trans (by cases digsOpt <;> simpa using hharv)))
          (fun digs hsome => WotsDigitsMem_of_mem_eq (hdigs digs hsome) (fun a hlo hhi =>
            (h6_out_pk a (Or.inr (by omega))).trans (h5_out_sign a (Or.inr (by omega)) (Or.inl (by omega)))))
          (fun ep1 hv1 st7 steps1 cyc1 hst1 hcy1 h7_pc h7_a0 h7_a1 h7_cs' h7_hv1 h7_fr1 h7_no1 => by
            have h7_cs := calleeSaved_trans h6_cs h7_cs'
            have h7_gp : st7.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h7_cs.2.1.trans hgp
            have h7_s11 : st7.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h7_cs.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11
            have h7_s1 : st7.getReg s1 = BitVec.ofNat 64 pairIdx := h7_cs.2.2.2.1.trans hs1
            have h7_pc' : st7.pc = pcAt 483 := h7_pc.trans hr6.2.1
            have haddr_pk7 : ∀ off : Nat, off ≤ 24 →
                ((st7.getReg s1 <<< 5) + BitVec.ofNat 64 (0x2280 + off) : Word).toNat =
                  ADDR_WOTS_PK + 32 * pairIdx + off := by
              intro off hoff; rw [h7_s1]
              simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
                ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega
            have hobl2 : ∀ o ∈ blkLeafSPairEnd.res.st.obl, o.holds st7 := by
              intro o ho; simp only [blkLeafSPairEnd.res, List.mem_cons, List.not_mem_nil, or_false] at ho
              rcases ho with rfl | rfl
              · change accessValid ((st7.getReg s1 <<< 5) + 0x2298#64) 8 = true
                exact accessValid_8_of_bounds
                  (by rw [haddr_pk7 24 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega)
                  (by rw [haddr_pk7 24 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, MEMORY_BYTES]; omega)
              · change accessValid ((st7.getReg s1 <<< 5) + 0x2290#64) 8 = true
                exact accessValid_8_of_bounds
                  (by rw [haddr_pk7 16 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK]; omega)
                  (by rw [haddr_pk7 16 (by omega)]; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, MEMORY_BYTES]; omega)
            have hblkEnd := (pathRun_sound cfgNA signImage (pcAt IDX_leafPairLoop) st7 15 (pcAt 483) stGpS11
              blkLeafSPairEnd.res blkLeafSPairEnd hobl2).1
            rw [stGpS11_toState_eq st7 (pcAt 483) h7_pc' h7_gp h7_s11] at hblkEnd
            set st8 := blkLeafSPairEnd.res.toState st7
            have hr8 := blkLeafSPairEnd_regs st7 h7_gp h7_s11
            have hm8 := blkLeafSPairEnd_mem st7 pairIdx hp10 h7_s1
            have h8_regs := leafPairsRegs_trans (leafPairsRegs_of_cs h7_cs) hr8.2.2
            set d_iter := 1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps +
              steps0 + blkLeafSPairMid1.res.steps + steps1 + blkLeafSPairEnd.res.steps
            set c_iter := 1 + blkLeafSPairPreHash.res.cycles + ORACLE_QUERY_RISCV_CYCLES +
              blkLeafSPairMid0.res.cycles + cyc0 + blkLeafSPairMid1.res.cycles + cyc1 + blkLeafSPairEnd.res.cycles
            have hd_le : d_iter ≤ S_LEAF_PAIR_S_ITER := by
              dsimp only [d_iter]; unfold S_LEAF_PAIR_S_ITER; omega
            have hc_le : c_iter ≤ C_LEAF_PAIR_S_ITER := by
              dsimp only [c_iter]; unfold C_LEAF_PAIR_S_ITER; omega
            have hfuel4 : fuel - (1 + blkLeafSPairPreHash.res.steps + 1 + blkLeafSPairMid0.res.steps +
                steps0 + blkLeafSPairMid1.res.steps) - steps1 =
                (fuel - d_iter) + blkLeafSPairEnd.res.steps := by
              dsimp only [d_iter]; unfold S_LEAF_PAIR_S_ITER at hfuel_iter; omega
            rw [hfuel4, map_execute_steps hblkEnd]
            have h8_s1 : st8.getReg s1 = BitVec.ofNat 64 (pairIdx + 1) := by
              rw [hr8.2.1, h7_s1]; apply BitVec.eq_of_toNat_eq; simp
            have h8_out_sign : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) →
                (a.toNat < 0x3000 ∨ 0x3140 ≤ a.toNat) → st8.getMem a = s.getMem a := fun a ha hs => by
              rw [hm8.2.2 a
                (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)
                (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)]
              rw [h7_fr1 a ⟨by omega, by omega,
                by intro h; subst h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at hs; omega,
                by intro h; subst h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at hs; omega⟩]
              exact (h6_out_pk a ha).trans (h5_out_sign a ha hs)
            have h8_no : digsOpt = none → ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) →
                st8.getMem a = s.getMem a := fun hnone a ha => by
              rw [hm8.2.2 a
                (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)
                (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at ha; omega)]
              rw [h7_no1 (by simp [hnone]) a ⟨by omega, by omega⟩, h6_out_pk a ha,
                h5_no0 (by simp [hnone]) a ⟨by omega, by omega⟩, h4_out a (by omega)]
            have h8_pks : WotsPkMemS (fun j : Fin 20 =>
                if j.val == 2 * pairIdx then ep0 else if j.val == 2 * pairIdx + 1 then ep1 else pks j)
                (2 * (pairIdx + 1)) st8 := by
              intro j hj
              have hlt : j.val < 2 * pairIdx ∨ j.val = 2 * pairIdx ∨ j.val = 2 * pairIdx + 1 := by omega
              have hchain_pk_fr : ∀ (c : Nat), c < 20 → ∀ (a : Word), 0x2280 ≤ a.toNat → a.toNat < 0x23C0 →
                  OutsideChainSign c a := fun c hc a hlo hhi =>
                ⟨Or.inr (by omega), Or.inr (by omega),
                  by intro h; subst h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at hhi; omega,
                  by intro h; subst h; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at hhi; omega⟩
              rcases hlt with hprev | heq0 | heq1
              · have hne0 : (j.val == 2 * pairIdx) = false := by simp; omega
                have hne1 : (j.val == 2 * pairIdx + 1) = false := by simp; omega
                simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
                have hlo0 : 0x2280 ≤ (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val)).toNat := by
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hhi0 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val)).toNat < 0x23C0 := by
                  have := j.isLt; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hlo1 : 0x2280 ≤ (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val + 8)).toNat := by
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hhi1 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val + 8)).toNat < 0x23C0 := by
                  have := j.isLt; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hne_pk : ∀ off1 off2 : Nat, off1 ∈ [0, 8] → off2 ∈ [0, 8, 16, 24] →
                    BitVec.ofNat 64 (ADDR_WOTS_PK + 16 * j.val + off1) ≠
                    BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + off2) := by
                  intro off1 off2 h1 h2 heq; have := congrArg BitVec.toNat heq
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at this
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2; omega
                constructor
                · rw [hm8.2.2 _ (by simpa using hne_pk 0 16 (by simp) (by simp)) (by simpa using hne_pk 0 24 (by simp) (by simp)),
                    h7_fr1 _ (hchain_pk_fr _ (by omega) _ hlo0 hhi0),
                    hm6.2.2 _ (by simpa using hne_pk 0 0 (by simp) (by simp)) (by simpa using hne_pk 0 8 (by simp) (by simp)),
                    h5_fr0 _ (hchain_pk_fr _ (by omega) _ hlo0 hhi0), h4_out _ (Or.inr (by omega))]
                  exact (hpks j hprev).1
                · rw [hm8.2.2 _ (hne_pk 8 16 (by simp) (by simp)) (hne_pk 8 24 (by simp) (by simp)),
                    h7_fr1 _ (hchain_pk_fr _ (by omega) _ hlo1 hhi1),
                    hm6.2.2 _ (by simpa using hne_pk 8 0 (by simp) (by simp)) (hne_pk 8 8 (by simp) (by simp)),
                    h5_fr0 _ (hchain_pk_fr _ (by omega) _ hlo1 hhi1), h4_out _ (Or.inr (by omega))]
                  exact (hpks j hprev).2
              · simp only [heq0, beq_self_eq_true, ↓reduceIte, show 16 * (2 * pairIdx) = 32 * pairIdx by omega]
                have hlo0 : 0x2280 ≤ (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx)).toNat := by
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hhi0 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx)).toNat < 0x23C0 := by
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hlo1 : 0x2280 ≤ (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8)).toNat := by
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                have hhi1 : (BitVec.ofNat 64 (ADDR_WOTS_PK + 32 * pairIdx + 8)).toNat < 0x23C0 := by
                  simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat]; omega
                constructor
                · rw [hm8.2.2 _ (by intro h; have := congrArg BitVec.toNat h; simp [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; simp [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK] at this; omega),
                    h7_fr1 _ (hchain_pk_fr _ (by omega) _ hlo0 hhi0), hm6.1, h5_a0]
                · rw [hm8.2.2 _ (by intro h; have := congrArg BitVec.toNat h; simp [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK] at this; omega)
                      (by intro h; have := congrArg BitVec.toNat h; simp [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK] at this; omega),
                    h7_fr1 _ (hchain_pk_fr _ (by omega) _ hlo1 hhi1), hm6.2.1, h5_a1]
              · have hne0' : (2 * pairIdx + 1 == 2 * pairIdx) = false := beq_false_of_ne (by omega)
                simp only [heq1, hne0', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                  show ADDR_WOTS_PK + 16 * (2 * pairIdx + 1) = ADDR_WOTS_PK + 32 * pairIdx + 16 by omega,
                  show ADDR_WOTS_PK + 32 * pairIdx + 16 + 8 = ADDR_WOTS_PK + 32 * pairIdx + 24 by omega]
                exact ⟨hm8.1.trans h7_a0, hm8.2.1.trans h7_a1⟩
            have h8_sig : ∀ digs, digsOpt = some digs →
                WotsSigMem (fun j : Fin 20 =>
                  if j.val == 2 * pairIdx then hv0 else if j.val == 2 * pairIdx + 1 then hv1 else sig j)
                  (2 * (pairIdx + 1)) st8 := fun digs hsome j hj => by
              have hlt : j.val < 2 * pairIdx ∨ j.val = 2 * pairIdx ∨ j.val = 2 * pairIdx + 1 := by omega
              have hpk_not_sig : ∀ a : Word, 0x3000 ≤ a.toNat →
                  st8.getMem a = st7.getMem a ∧ st6.getMem a = st5.getMem a ∧ st4.getMem a = s.getMem a := fun a hlo =>
                ⟨hm8.2.2 a
                  (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at hlo; omega)
                  (by intro h; subst h; simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_ofNat] at hlo; omega),
                 h6_out_pk a (Or.inr (by omega)), h4_out a (Or.inr (by omega))⟩
              have hne_sig : ∀ (c1 c2 off1 off2 : Nat), c1 ≠ c2 → c1 < 20 → c2 < 20 → off1 < 16 → off2 < 16 →
                  BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * c1 + off1) ≠
                  BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * c2 + off2) := by
                intro c1 c2 off1 off2 hne hc1 hc2 ho1 ho2 heq
                have := congrArg BitVec.toNat heq; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat] at this; omega
              have hlo0 : 0x3000 ≤ (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val)).toNat := by
                have := j.isLt; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega
              have hlo1 : 0x3000 ≤ (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * j.val + 8)).toNat := by
                have := j.isLt; simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega
              rcases hlt with hprev | heq0 | heq1
              · have hne0 : (j.val == 2 * pairIdx) = false := by simp; omega
                have hne1 : (j.val == 2 * pairIdx + 1) = false := by simp; omega
                simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
                have hps0 := hpk_not_sig _ hlo0
                have hps1 := hpk_not_sig _ hlo1
                constructor
                · rw [hps0.1, h7_fr1 _ ⟨Or.inr (by omega), Or.inr (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx + 1) 0 0 (by omega) j.isLt (by omega) (by omega) (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx + 1) 0 8 (by omega) j.isLt (by omega) (by omega) (by omega)⟩,
                    hps0.2.1, h5_fr0 _ ⟨Or.inr (by omega), Or.inr (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx) 0 0 (by omega) j.isLt (by omega) (by omega) (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx) 0 8 (by omega) j.isLt (by omega) (by omega) (by omega)⟩,
                    hps0.2.2]
                  exact (hsig digs hsome j hprev).1
                · rw [hps1.1, h7_fr1 _ ⟨Or.inr (by omega), Or.inr (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx + 1) 8 0 (by omega) j.isLt (by omega) (by omega) (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx + 1) 8 8 (by omega) j.isLt (by omega) (by omega) (by omega)⟩,
                    hps1.2.1, h5_fr0 _ ⟨Or.inr (by omega), Or.inr (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx) 8 0 (by omega) j.isLt (by omega) (by omega) (by omega),
                      by simpa using hne_sig j.val (2 * pairIdx) 8 8 (by omega) j.isLt (by omega) (by omega) (by omega)⟩,
                    hps1.2.2]
                  exact (hsig digs hsome j hprev).2
              · simp only [heq0, beq_self_eq_true, ↓reduceIte]
                have hps0 := hpk_not_sig (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * (2 * pairIdx))) (by simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
                have hps1 := hpk_not_sig (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * (2 * pairIdx) + 8)) (by simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
                have hv0_eq := h5_hv0 (by simp [hsome])
                constructor
                · rw [hps0.1, h7_fr1 _ ⟨Or.inr (by rw [← heq0]; omega), Or.inr (by rw [← heq0]; omega),
                      by simpa using hne_sig (2 * pairIdx) (2 * pairIdx + 1) 0 0 (by omega) (by omega) (by omega) (by omega) (by omega),
                      by simpa using hne_sig (2 * pairIdx) (2 * pairIdx + 1) 0 8 (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
                    hps0.2.1]
                  exact hv0_eq.1
                · rw [hps1.1, h7_fr1 _ ⟨Or.inr (by rw [← heq0]; omega), Or.inr (by rw [← heq0]; omega),
                      by simpa using hne_sig (2 * pairIdx) (2 * pairIdx + 1) 8 0 (by omega) (by omega) (by omega) (by omega) (by omega),
                      by simpa using hne_sig (2 * pairIdx) (2 * pairIdx + 1) 8 8 (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
                    hps1.2.1]
                  exact hv0_eq.2
              · have hne0' : (2 * pairIdx + 1 == 2 * pairIdx) = false := beq_false_of_ne (by omega)
                simp only [heq1, hne0', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
                have hps0 := hpk_not_sig (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * (2 * pairIdx + 1))) (by simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
                have hps1 := hpk_not_sig (BitVec.ofNat 64 (SIGN_SCRATCH_BASE + 16 * (2 * pairIdx + 1) + 8)) (by simp only [SIGN_SCRATCH_BASE, BitVec.toNat_ofNat]; omega)
                have hv1_eq := h7_hv1 (by simp [hsome])
                exact ⟨hps0.1.trans hv1_eq.1, hps1.1.trans hv1_eq.2⟩
            exact ih (pairIdx + 1)
              (fun j => if j.val == 2 * pairIdx then ep0 else if j.val == 2 * pairIdx + 1 then ep1 else pks j)
              (fun j => if j.val == 2 * pairIdx then hv0 else if j.val == 2 * pairIdx + 1 then hv1 else sig j)
              st8 (fuel - d_iter) _ cont (by omega) (by omega)
              hr8.1 (h8_regs.2.1.trans hgp) (h8_regs.2.2.2.2.2.2.2.2.2.2.2.2.trans hs11)
              (h8_regs.2.2.1.trans hs0) h8_s1 (h8_regs.2.2.2.1.trans hs2)
              (h8_regs.2.2.2.2.2.2.2.2.2.2.2.1.trans hs10)
              ⟨(h8_out_sign _ (by decide) (by decide)).trans hsk.1,
               (h8_out_sign _ (by decide) (by decide)).trans hsk.2.1,
               (h8_out_sign _ (by decide) (by decide)).trans hsk.2.2.1,
               (h8_out_sign _ (by decide) (by decide)).trans hsk.2.2.2⟩
              ((h8_out_sign 0x3378#64 (by decide) (by decide)).trans hharv)
              (fun digs hsome => WotsDigitsMem_of_mem_eq (hdigs digs hsome)
                (fun a hlo hhi => h8_out_sign a (Or.inr (by omega)) (Or.inl (by omega))))
              h8_pks h8_sig
              (fun pks' sig' s' steps' cyc' hst' hcy' hpc' hregs' hpks' hsig' hfr' hno' => by
                have hsub : fuel - d_iter - steps' = fuel - (d_iter + steps') := by omega
                have hch : (fun r : Execution =>
                    k ((((((((r.charge cyc' (rem * COMP_LEAF_PAIR)).charge blkLeafSPairEnd.res.cycles 0).charge
                      cyc1 WOTS_MAX_STEP).charge blkLeafSPairMid1.res.cycles 0).charge
                      cyc0 WOTS_MAX_STEP).charge blkLeafSPairMid0.res.cycles 0).charge
                      ORACLE_QUERY_RISCV_CYCLES 1).charge (1 + blkLeafSPairPreHash.res.cycles) 0)) =
                    (fun r : Execution => k (r.charge (cyc' + c_iter) ((rem + 1) * COMP_LEAF_PAIR))) := by
                  funext r; simp only [charge_charge]
                  exact congrArg k (congr (congrArg r.charge (by dsimp only [c_iter]; ring))
                    (by unfold COMP_LEAF_PAIR; ring))
                rw [hsub, hch]
                exact hcont pks' sig' s' (d_iter + steps') (cyc' + c_iter)
                  (by rw [Nat.succ_mul]; omega)
                  (by rw [Nat.succ_mul]; omega)
                  hpc' (leafPairsRegs_trans h8_regs hregs') hpks' hsig'
                  (fun a ha hs => (hfr' a ha hs).trans (h8_out_sign a ha hs))
                  (fun hnone a ha => (hno' hnone a ha).trans (h8_no hnone a ha)))))

/-! #### `exec_wotsLeafSign` (`idx 500..584`) -/

theorem exec_wotsLeafSign {α : Type} (layer : Fin 5) (treeIdx leafIdx targetLeaf : Nat)
    (sk : SecretKey) (digs : Fin 20 → BitVec 6)
    (hleaf : leafIdx < 2 ^ 16) (htgt : targetLeaf < 2 ^ 16)
    (s : MachineState) (fuel : Nat) (k : Execution → α)
    (cont : (Bytes 16 × Option (Fin 20 → Bytes 16)) → OracleComp HashSpec α)
    (hfuel : S_LEAF_S_MAX ≤ fuel)
    (hpc : s.pc = pcAt IDX_procWotsLeafSign)
    (hsp_lo : 0xF00000 + 32 ≤ (s.getReg sp).toNat)
    (hsp_hi : (s.getReg sp).toNat ≤ MEMORY_BYTES)
    (hsp_al : (s.getReg sp).toNat % 8 = 0)
    (hgp : s.getReg gp = BitVec.ofNat 64 SCRATCH_BASE)
    (hs11 : s.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE)
    (hs10 : s.getReg s10 = w0Base layer treeIdx)
    (ha1 : s.getReg a1 = BitVec.ofNat 64 leafIdx)
    (hra : (s.getReg ra).toNat % 2 = 0)
    (hsk : SkLoaded sk s)
    (htgt_mem : s.getMem 0x3368#64 = BitVec.ofNat 64 targetLeaf)
    (hdigs : WotsDigitsMem digs s)
    (hcont : ∀ pk sigOpt s' steps cyc,
      steps ≤ S_LEAF_S_MAX →
      cyc ≤ C_LEAF_S_MAX →
      s'.pc = s.getReg ra →
      s'.getReg a0 = lo64 pk →
      s'.getReg a1 = hi64 pk →
      CalleeSavedEq s s' →
      (leafIdx = targetLeaf → ∃ wsig, sigOpt = some wsig ∧ WotsSigMem wsig 20 s') →
      (∀ a : Word, OutsideXmssSign (s.getReg sp).toNat a → s'.getMem a = s.getMem a) →
      (leafIdx ≠ targetLeaf → ∀ a : Word, OutsideXmssNoHarv (s.getReg sp).toNat a →
        s'.getMem a = s.getMem a) →
      (fun r => k (r.charge cyc WOTS_LEAF_COMPRESSIONS)) <$>
        Riscv.execute signImage (fuel - steps) s' = cont (pk, sigOpt)) :
    k <$> Riscv.execute signImage fuel s =
      wotsLeafGen layer treeIdx leafIdx sk (if leafIdx == targetLeaf then some digs else none) >>= cont := by
  have hsp_off : ∀ m : Nat, 0 < m → m ≤ 32 → m % 8 = 0 →
      (s.getReg sp + BitVec.ofInt 64 (-(m : Int))).toNat = (s.getReg sp).toNat - m ∧
      accessValid (s.getReg sp + BitVec.ofInt 64 (-(m : Int))) 8 = true := by
    intro m hm hle hal
    have hnat := sp_add_neg_toNat (s.getReg sp) (BitVec.ofInt 64 (-(m : Int))) m
      (toNat_ofInt_neg m hm (by omega)) (by omega) hm
    refine ⟨hnat, accessValid_8_of_bounds (by rw [hnat]; omega) (by rw [hnat]; omega)⟩
  have h32' : (0xffffffffffffffe0#64 : Word) = BitVec.ofInt 64 (-((32 : Nat) : Int)) := by decide
  have h24' : (0xffffffffffffffe8#64 : Word) = BitVec.ofInt 64 (-((24 : Nat) : Int)) := by decide
  have h16' : (0xfffffffffffffff0#64 : Word) = BitVec.ofInt 64 (-((16 : Nat) : Int)) := by decide
  have h8' : (0xfffffffffffffff8#64 : Word) = BitVec.ofInt 64 (-((8 : Nat) : Int)) := by decide
  have hoblE : ∀ o ∈ blkLeafSEnter.res.st.obl, o.holds s := by
    intro o ho; simp only [blkLeafSEnter.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (0x3368#64 : Word) ≠ s.getReg sp + 0xffffffffffffffe0#64
      rw [h32']; intro h; have := congrArg BitVec.toNat h; rw [(hsp_off 32 (by omega) (by omega) (by omega)).1] at this; simp at this; omega
    · change (0x3368#64 : Word) ≠ s.getReg sp + 0xffffffffffffffe8#64
      rw [h24']; intro h; have := congrArg BitVec.toNat h; rw [(hsp_off 24 (by omega) (by omega) (by omega)).1] at this; simp at this; omega
    · change (0x3368#64 : Word) ≠ s.getReg sp + 0xfffffffffffffff0#64
      rw [h16']; intro h; have := congrArg BitVec.toNat h; rw [(hsp_off 16 (by omega) (by omega) (by omega)).1] at this; simp at this; omega
    · change (0x3368#64 : Word) ≠ s.getReg sp + 0xfffffffffffffff8#64
      rw [h8']; intro h; have := congrArg BitVec.toNat h; rw [(hsp_off 8 (by omega) (by omega) (by omega)).1] at this; simp at this; omega
    · change accessValid (s.getReg sp + 0xfffffffffffffff8#64) 8 = true; rw [h8']; exact (hsp_off 8 (by omega) (by omega) (by omega)).2
    · change accessValid (s.getReg sp + 0xfffffffffffffff0#64) 8 = true; rw [h16']; exact (hsp_off 16 (by omega) (by omega) (by omega)).2
    · change accessValid (s.getReg sp + 0xffffffffffffffe8#64) 8 = true; rw [h24']; exact (hsp_off 24 (by omega) (by omega) (by omega)).2
    · change accessValid (s.getReg sp + 0xffffffffffffffe0#64) 8 = true; rw [h32']; exact (hsp_off 32 (by omega) (by omega) (by omega)).2
  have hblkE := (pathRun_sound cfgNA signImage (pcAt 442) s 15 (pcAt IDX_procWotsLeafSign) stGpS11
    blkLeafSEnter.res blkLeafSEnter hoblE).1
  rw [stGpS11_toState_eq s (pcAt IDX_procWotsLeafSign) hpc hgp hs11] at hblkE
  set st1 := blkLeafSEnter.res.toState s
  have hr1 := blkLeafSEnter_regs s
  have hst1_stack := blkLeafSEnter_stack s hsp_lo
  set digsOpt : Option (Fin 20 → BitVec 6) := if leafIdx == targetLeaf then some digs else none
  -- Step 508..510: bne s0 t0 +8; addi t1 zero 1
  have h1_s0 : st1.getReg s0 = BitVec.ofNat 64 leafIdx := hr1.2.2.2.2.1.trans ha1
  have h1_t0 : st1.getReg t0 = BitVec.ofNat 64 targetLeaf := hr1.2.2.2.2.2.1.trans htgt_mem
  have hf_bne : fetch signImage st1 = some (.base (.BNE s0 t0 0x8#13)) :=
    fetch_sign (i := 442) hr1.1 rfl
  have hbranch : ∃ (d1 c1 : Nat) (st2 : MachineState),
      d1 ≤ 2 ∧ c1 ≤ 2 ∧ Steps signImage st1 d1 c1 st2 ∧
      st2.pc = pcAt IDX_leafHarvStore ∧
      st2.getReg t1 = digsOpt.elim 0#64 (fun _ => 1#64) ∧
      (∀ r : Reg, r ≠ t1 → st2.getReg r = st1.getReg r) ∧
      (∀ a : Word, st2.getMem a = st1.getMem a) := by
    by_cases hhit : leafIdx = targetLeaf
    · have heq : st1.getReg s0 = st1.getReg t0 := by rw [h1_s0, h1_t0, hhit]
      have h508 : Steps signImage st1 1 1 (st1.setPC (pcAt 443)) :=
        (step_bne_not_taken hf_bne heq).of_state_eq (by rfl)
      have hf_addi : fetch signImage (st1.setPC (pcAt 443)) = some (.base (.ADDI t1 zero 1#12)) :=
        fetch_sign (i := 443) rfl rfl
      have h509 : Steps signImage (st1.setPC (pcAt 443)) 1 1 ((st1.setReg t1 1#64).setPC (pcAt IDX_leafHarvStore)) :=
        (step_addi hf_addi).of_state_eq (by
          have hval : (st1.setPC (pcAt 443)).getReg zero + signExtend12 1#12 = 1#64 := by
            rw [getReg_zero]; decide
          have hpc' : (st1.setPC (pcAt 443)).pc + 4#64 = pcAt IDX_leafHarvStore := by change pcAt 443 + 4#64 = _; decide
          rw [hval, hpc']; rfl)
      refine ⟨2, 2, (st1.setReg t1 1#64).setPC (pcAt IDX_leafHarvStore), by omega, by omega,
        Steps.trans h508 h509, rfl, ?_, fun r hr => by simp [MachineState.setPC, MachineState.setReg, MachineState.getReg, hr], fun _ => rfl⟩
      have hdo : digsOpt = some digs := by simp [digsOpt, hhit]
      rw [hdo]; rfl
    · have hne : st1.getReg s0 ≠ st1.getReg t0 := by
        rw [h1_s0, h1_t0]; intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have h508 : Steps signImage st1 1 1 (st1.setPC (pcAt IDX_leafHarvStore)) :=
        (step_bne_taken hf_bne hne).of_state_eq (by rfl)
      refine ⟨1, 1, _, by omega, by omega, h508, rfl, ?_, fun _ _ => rfl, fun _ => rfl⟩
      have hdo : digsOpt = none := by simp [digsOpt, hhit]
      rw [hdo]; exact hr1.2.2.2.2.2.2.1
  rcases hbranch with ⟨d1, c1, st2, hd1, hc1, hst2, h2_pc, h2_t1, h2_reg, h2_mem⟩
  have h2_gp : st2.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := (h2_reg gp (by decide)).trans hr1.2.2.1
  have h2_s11 : st2.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := (h2_reg s11 (by decide)).trans hr1.2.2.2.1
  have hblkHI := (pathRun_sound cfgNA signImage (pcAt IDX_leafPairLoop) st2 10 (pcAt IDX_leafHarvStore) stGpS11
    blkLeafSHarvInit.res blkLeafSHarvInit (fun _ h => nomatch h)).1
  rw [stGpS11_toState_eq st2 (pcAt IDX_leafHarvStore) h2_pc h2_gp h2_s11] at hblkHI
  set st3 := blkLeafSHarvInit.res.toState st2
  have hr3 := blkLeafSHarvInit_regs st2
  have hm3 := blkLeafSHarvInit_mem st2
  set dpre := blkLeafSEnter.res.steps + d1 + blkLeafSHarvInit.res.steps
  set cpre := blkLeafSEnter.res.cycles + c1 + blkLeafSHarvInit.res.cycles
  have hpre : Steps signImage s dpre cpre st3 :=
    Steps.of_eq (Steps.trans hblkE (Steps.trans hst2 hblkHI)) (by dsimp only [dpre]; omega) (by dsimp only [cpre]; omega)
  have hfuel1 : fuel = (fuel - dpre) + dpre := by
    dsimp only [dpre]; unfold S_LEAF_S_MAX at hfuel; omega
  have h3_sp_eq : st3.getReg sp = s.getReg sp + BitVec.ofInt 64 (-32) :=
    hr3.2.1.trans ((h2_reg sp (by decide)).trans hr1.2.1)
  have h3_s0 : st3.getReg s0 = BitVec.ofNat 64 leafIdx :=
    hr3.2.2.2.2.1.trans ((h2_reg s0 (by decide)).trans h1_s0)
  have h3_s10 : st3.getReg s10 = w0Base layer treeIdx :=
    hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans ((h2_reg s10 (by decide)).trans (hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hs10))
  have h3_mem_ne : ∀ a : Word, a ≠ 0x3378#64 → (a.toNat < (s.getReg sp).toNat - 32 ∨ (s.getReg sp).toNat ≤ a.toNat) →
      st3.getMem a = s.getMem a := fun a hne hsp =>
    (hm3.2 a hne).trans ((h2_mem a).trans (hst1_stack.2.2.2.2 a hsp))
  rw [hfuel1, map_execute_steps hpre]
  conv_rhs =>
    rw [wotsLeafGen_eq_opt layer treeIdx leafIdx sk digsOpt]
    simp only [bind_assoc]
  exact exec_wotsLeafPairsSign layer treeIdx leafIdx sk hleaf digsOpt WOTS_PAIRS 0
    (fun _ => 0#128) (fun _ => 0#128) st3 (fuel - dpre) _ _
    (by simp) (by dsimp only [dpre]; unfold S_LEAF_S_MAX at hfuel; omega)
    hr3.1 hr3.2.2.1 hr3.2.2.2.1 h3_s0 hr3.2.2.2.2.2.1 hr3.2.2.2.2.2.2.1 h3_s10
    ⟨(h3_mem_ne _ (by decide) (Or.inl (by simp; omega))).trans hsk.1,
     (h3_mem_ne _ (by decide) (Or.inl (by simp; omega))).trans hsk.2.1,
     (h3_mem_ne _ (by decide) (Or.inl (by simp; omega))).trans hsk.2.2.1,
     (h3_mem_ne _ (by decide) (Or.inl (by simp; omega))).trans hsk.2.2.2⟩
    (hm3.1.trans h2_t1)
    (fun d hsome => by
      have hd : d = digs := by
        by_cases hhit : leafIdx == targetLeaf
        · simp [digsOpt, hhit] at hsome; exact hsome.symm
        · simp [digsOpt, hhit] at hsome
      subst hd
      exact WotsDigitsMem_of_mem_eq hdigs (fun a hlo hhi =>
        h3_mem_ne a (by intro h; subst h; simp at hhi) (Or.inl (by omega))))
    (fun _ h => by omega) (fun _ _ _ h => by omega)
    (fun pks' sig' st4 stepsP cycP hstP hcyP h4_pc h4_regs h4_pks h4_sig h4_fr h4_no => by
      have h4_gp : st4.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h4_regs.2.1.trans hr3.2.2.1
      have h4_s11 : st4.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h4_regs.2.2.2.2.2.2.2.2.2.2.2.2.trans hr3.2.2.2.1
      have hblkSetup := (pathRun_sound cfgNA signImage (pcAt IDX_procMemcpyWords) st4 15 (pcAt IDX_leafPairDone) stGpS11
        blkLeafSPkSetup.res blkLeafSPkSetup (fun _ h => nomatch h)).1
      rw [stGpS11_toState_eq st4 (pcAt IDX_leafPairDone) h4_pc h4_gp h4_s11] at hblkSetup
      set st5 := blkLeafSPkSetup.res.toState st4
      have hr5 := blkLeafSPkSetup_regs st4 h4_gp h4_s11
      have hm5 := blkLeafSPkSetup_mem st4
      have hmc := procMemcpyWords_spec codeAt_sign_memcpyWords 40 st5
        hr5.1 hr5.2.2.2.2.1 (by rw [hr5.2.2.1]; decide) (by rw [hr5.2.2.2.1]; decide)
        (by rw [hr5.2.2.1]; decide) (by rw [hr5.2.2.2.1]; decide)
        (by rw [hr5.2.2.1, hr5.2.2.2.1]; decide) (by rw [hr5.2.1]; decide)
      rcases hmc with ⟨st6, hstepsMc, h6_pc, h6_reg, h6_cp, h6_fr⟩
      have h6_pc' : st6.pc = pcAt 496 := h6_pc.trans hr5.2.1
      have h6_regs : LeafPairsRegsEq st4 st6 :=
        leafPairsRegs_trans hr5.2.2.2.2.2
          ⟨h6_reg sp (by decide) (by decide) (by decide) (by decide),
           h6_reg gp (by decide) (by decide) (by decide) (by decide),
           h6_reg s0 (by decide) (by decide) (by decide) (by decide),
           h6_reg s2 (by decide) (by decide) (by decide) (by decide),
           h6_reg s3 (by decide) (by decide) (by decide) (by decide),
           h6_reg s4 (by decide) (by decide) (by decide) (by decide),
           h6_reg s5 (by decide) (by decide) (by decide) (by decide),
           h6_reg s6 (by decide) (by decide) (by decide) (by decide),
           h6_reg s7 (by decide) (by decide) (by decide) (by decide),
           h6_reg s8 (by decide) (by decide) (by decide) (by decide),
           h6_reg s9 (by decide) (by decide) (by decide) (by decide),
           h6_reg s10 (by decide) (by decide) (by decide) (by decide),
           h6_reg s11 (by decide) (by decide) (by decide) (by decide)⟩
      have h6_gp : st6.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := h6_regs.2.1.trans h4_gp
      have h6_s11 : st6.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := h6_regs.2.2.2.2.2.2.2.2.2.2.2.2.trans h4_s11
      have hblkTail := (pathRun_sound cfgNA signImage (pcAt IDX_hashEcall) st6 20 (pcAt 496) stGpS11
        blkLeafSPkTail.res blkLeafSPkTail (fun _ h => nomatch h)).1
      rw [stGpS11_toState_eq st6 (pcAt 496) h6_pc' h6_gp h6_s11] at hblkTail
      set st7 := blkLeafSPkTail.res.toState st6
      have hr7 := blkLeafSPkTail_regs st6 h6_gp h6_s11
      have hm7 := blkLeafSPkTail_mem st6
      have h7_regs := leafPairsRegs_trans h6_regs hr7.2.2.2.2.2
      set d_pk1 := blkLeafSPkSetup.res.steps + (7 * 40 + 2) + blkLeafSPkTail.res.steps
      set c_pk1 := blkLeafSPkSetup.res.cycles + (7 * 40 + 2) + blkLeafSPkTail.res.cycles
      have hsteps_pk1 : Steps signImage st4 d_pk1 c_pk1 st7 :=
        Steps.of_eq (Steps.trans hblkSetup (Steps.trans hstepsMc hblkTail))
          (by dsimp only [d_pk1]; omega) (by dsimp only [c_pk1]; omega)
      have hfuel2 : fuel - dpre - stepsP = (fuel - dpre - stepsP - d_pk1 - 1) + 1 + d_pk1 := by
        dsimp only [dpre, d_pk1]; unfold S_LEAF_S_MAX at hfuel; omega
      have hf_ec : fetch signImage st7 = some (.base .ECALL) := fetch_sign (i := IDX_hashEcall) hr7.1 rfl
      have h7_a0 : st7.getReg .x10 = 0x2000#64 := hr7.2.2.1
      have h7_a1 : st7.getReg .x11 = 384#64 := hr7.2.2.2.1
      have h7_a2 : st7.getReg .x12 = 0x2180#64 := hr7.2.2.2.2.1
      have hv : hashArgumentsValid st7 = true := by
        simp only [hashArgumentsValid, h7_a0, h7_a1, h7_a2]; decide
      have h7_out_2150 : ∀ a : Word, a.toNat < 0x2010 ∨ 0x2150 ≤ a.toNat → st6.getMem a = st5.getMem a := fun a ha =>
        h6_fr a (by rw [hr5.2.2.1]; simp only [BitVec.toNat_ofNat]; omega)
      have hq_eq : hashInput st7 = qWotsPk (layerByte layer) (addr48 treeIdx) (addr16 leafIdx) pks' := by
        rw [hashInput_eq_words st7 5 h7_a1 (by decide) (by rw [h7_a0]; decide), h7_a0]
        have hw : st7.readWords 0x2000#64 48 =
            ([ hdrW0 TAG_WOTSPK (layerByte layer) (addr48 treeIdx), hdrW1 (addr16 leafIdx) 0 0 0 ] ++
             ((List.finRange 20).flatMap fun i => [lo64 (pks' i), hi64 (pks' i)]) ++
             List.replicate 6 0#64) := by
          have hlen48 : ([ hdrW0 TAG_WOTSPK (layerByte layer) (addr48 treeIdx), hdrW1 (addr16 leafIdx) 0 0 0 ] ++
             ((List.finRange 20).flatMap fun i => [lo64 (pks' i), hi64 (pks' i)]) ++
             List.replicate 6 0#64).length = 48 := by simp [List.length_flatMap]
          rw [← hlen48]; apply readWords_eq_of_getElem; intro i hi
          have hlen_mid : ((List.finRange 20).flatMap fun j => [lo64 (pks' j), hi64 (pks' j)]).length = 40 := by
            simp [List.length_flatMap]
          have hi48 : i < 48 := by simp [hlen_mid] at hi; exact hi
          by_cases h0 : i = 0
          · subst h0; simp only [Nat.mul_zero, BitVec.add_zero, List.cons_append, List.getElem_cons_zero]
            rw [hm7.2.2.2.2.2.2 _ (Or.inl (by decide)), h7_out_2150 _ (Or.inl (by decide)), hm5.1,
              h4_regs.2.2.2.2.2.2.2.2.2.2.2.1, h3_s10]
            exact w0Base_or_tag layer treeIdx TAG_WOTSPK
          · by_cases h1 : i = 1
            · subst h1; simp only [List.cons_append, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [show (0x2000#64 + BitVec.ofNat 64 (8 * 1) : Word) = 0x2008#64 by decide,
                hm7.2.2.2.2.2.2 _ (Or.inl (by decide)), h7_out_2150 _ (Or.inl (by decide)), hm5.2.1,
                h4_regs.2.2.1, h3_s0]
              apply BitVec.eq_of_toNat_eq
              simp [hdrW1, addr16, toNat_leCat]; omega
            · by_cases hmid : i < 42
              · rw [getElem_append3_mid _ _ _ i (by simp; omega) (by simp [hlen_mid]; omega) hi]
                have hcp_i : st7.getMem (0x2000#64 + BitVec.ofNat 64 (8 * i)) =
                    st4.getMem (BitVec.ofNat 64 (ADDR_WOTS_PK + 8 * (i - 2))) := by
                  have ha_eq : (0x2000#64 + BitVec.ofNat 64 (8 * i) : Word) =
                      st5.getReg a0 + BitVec.ofNat 64 (8 * (i - 2)) := by
                    rw [hr5.2.2.1]; apply BitVec.eq_of_toNat_eq; simp; omega
                  have ha_src : st5.getReg a1 + BitVec.ofNat 64 (8 * (i - 2)) =
                      BitVec.ofNat 64 (ADDR_WOTS_PK + 8 * (i - 2)) := by
                    rw [hr5.2.2.2.1]; apply BitVec.eq_of_toNat_eq
                    simp only [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                  rw [hm7.2.2.2.2.2.2 _ (Or.inl (by simp [BitVec.toNat_add]; omega)),
                    ha_eq, h6_cp (i - 2) (by omega), ha_src]
                  exact hm5.2.2 _
                    (by intro h; have := congrArg BitVec.toNat h; simp [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK] at this; omega)
                    (by intro h; have := congrArg BitVec.toNat h; simp [ADDR_WOTS_PK, SCRATCH_BASE, OFF_WOTS_PK] at this; omega)
                rw [hcp_i]
                have hidx_lt : (i - 2) / 2 < 20 := by omega
                have hflat_eq : ((List.finRange 20).flatMap fun j => [lo64 (pks' j), hi64 (pks' j)])[i - 2]'(by rw [hlen_mid]; omega) =
                    if (i - 2) % 2 = 0 then lo64 (pks' ⟨(i - 2) / 2, hidx_lt⟩) else hi64 (pks' ⟨(i - 2) / 2, hidx_lt⟩) := by
                  have hgen : ∀ (n : Nat) (f : Fin n → Word × Word) (k : Nat) (hk : k < 2 * n),
                      ((List.finRange n).flatMap fun j => [(f j).1, (f j).2])[k]? =
                      some (if k % 2 = 0 then (f ⟨k / 2, by omega⟩).1 else (f ⟨k / 2, by omega⟩).2) := by
                    intro n; induction n with
                    | zero => intro _ _ hk; omega
                    | succ n ih =>
                      intro f k hk
                      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
                      match k with
                      | 0 => rfl
                      | 1 => rfl
                      | k + 2 =>
                        have hih := ih (fun j => f j.succ) k (by omega)
                        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
                        rw [hih]; congr 1
                        have hmod : (k + 2) % 2 = k % 2 := by omega
                        have hdiv : (k + 2) / 2 = k / 2 + 1 := by omega
                        simp only [hmod]
                        split_ifs <;> (congr 2; exact Fin.ext (by dsimp only [Fin.succ]; omega))
                  have hopt := hgen 20 (fun j => (lo64 (pks' j), hi64 (pks' j))) (i - 2) (by omega)
                  rw [List.getElem?_eq_getElem (by rw [hlen_mid]; omega)] at hopt
                  exact Option.some.inj hopt
                simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
                rw [hflat_eq]
                have hpk_j := h4_pks ⟨(i - 2) / 2, hidx_lt⟩ hidx_lt
                split_ifs with hev
                · rw [show ADDR_WOTS_PK + 8 * (i - 2) = ADDR_WOTS_PK + 16 * ((i - 2) / 2) by omega]; exact hpk_j.1
                · rw [show ADDR_WOTS_PK + 8 * (i - 2) = ADDR_WOTS_PK + 16 * ((i - 2) / 2) + 8 by omega]; exact hpk_j.2
              · rw [getElem_append3_right _ _ _ i (by simp [hlen_mid]; omega) hi, List.getElem_replicate]
                have hcase : i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
                rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hm7.1
                · exact hm7.2.1
                · exact hm7.2.2.1
                · exact hm7.2.2.2.1
                · exact hm7.2.2.2.2.1
                · exact hm7.2.2.2.2.2.1
        rw [hw]; exact queryOfWords_qWotsPk ..
      rw [hfuel2, map_execute_steps hsteps_pk1, map_execute_hash _ hf_ec hr7.2.1 hv,
        hq_eq, blocks_qWotsPk]
      conv_rhs => simp only [hashWotsPk, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
      refine bind_congr fun pkAns => ?_
      set st8 := writeHash st7 pkAns
      have hwh := getMem_writeHash_2180 st7 pkAns hr7.2.2.2.2.1
      have h8_sp : st8.getReg sp = s.getReg sp + BitVec.ofInt 64 (-32) := by
        rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.1, h4_regs.1, h3_sp_eq]
      have h8_gp : st8.getReg gp = BitVec.ofNat 64 SCRATCH_BASE := by
        rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.1, h4_gp]
      have h8_s11 : st8.getReg s11 = BitVec.ofNat 64 SIGN_SCRATCH_BASE := by
        rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.2.2.2.2.2.2, h4_s11]
      have h8_pc : st8.pc = pcAt IDX_hashRet := by
        rw [show st8 = writeHash st7 pkAns from rfl, pc_writeHash, hr7.1]; apply BitVec.eq_of_toNat_eq; decide
      have h8_sp_off : ∀ off : Nat, off ≤ 24 → off % 8 = 0 →
          st8.getReg sp + BitVec.ofNat 64 off = s.getReg sp + BitVec.ofInt 64 (-((32 - off : Nat) : Int)) ∧
          accessValid (st8.getReg sp + BitVec.ofNat 64 off) 8 = true := by
        intro off hoff hal
        have heq : st8.getReg sp + BitVec.ofNat 64 off = s.getReg sp + BitVec.ofInt 64 (-((32 - off : Nat) : Int)) := by
          rw [h8_sp, BitVec.add_assoc]; congr 1
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, show (BitVec.ofInt 64 (-32) : Word) = BitVec.ofInt 64 (-((32 : Nat) : Int)) from rfl,
            toNat_ofInt_neg 32 (by omega) (by omega), toNat_ofInt_neg (32 - off) (by omega) (by omega)]; simp; omega
        exact ⟨heq, by rw [heq]; exact (hsp_off (32 - off) (by omega) (by omega) (by omega)).2⟩
      have hoblP : ∀ o ∈ blkLeafSPkPostHash.res.st.obl, o.holds st8 := by
        intro o ho; simp only [blkLeafSPkPostHash.res, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        · exact (h8_sp_off 24 (by omega) (by omega)).2
        · exact (h8_sp_off 16 (by omega) (by omega)).2
        · exact (h8_sp_off 8 (by omega) (by omega)).2
        · exact (h8_sp_off 0 (by omega) (by omega)).2
      have hblkPost := (pathRun_sound cfgNA signImage (pcAt 509) st8 15 (pcAt IDX_hashRet) (stRet (pcAt 504))
        blkLeafSPkPostHash.res blkLeafSPkPostHash hoblP).1
      rw [stRet_toState_eq st8 (pcAt IDX_hashRet) (pcAt 504) h8_pc h8_gp h8_s11
        (getReg_a5_writeHash st7 pkAns _ rfl)] at hblkPost
      set st9 := blkLeafSPkPostHash.res.toState st8
      have hr9 := blkLeafSPkPostHash_regs st8
      have h8_stack_eq : ∀ a : Word, 0xF00000 ≤ a.toNat → st8.getMem a = st1.getMem a := fun a ha => by
        rw [getMem_writeHash_2180_frame st7 pkAns a hr7.2.2.2.2.1 (Or.inr (by omega)),
          hm7.2.2.2.2.2.2 a (Or.inr (by omega)), h7_out_2150 a (Or.inr (by omega)),
          hm5.2.2 a (by intro h; subst h; simp at ha) (by intro h; subst h; simp at ha),
          h4_fr a (Or.inr (by omega)) (Or.inr (by omega)),
          hm3.2 a (by intro h; subst h; simp at ha), h2_mem a]
      have h9_ra : st9.getReg ra = s.getReg ra := by
        rw [hr9.2.2.2.1, h8_stack_eq _ (by rw [h8_sp, show (BitVec.ofInt 64 (-32) : Word) = BitVec.ofInt 64 (-((32 : Nat) : Int)) from rfl, (hsp_off 32 (by omega) (by omega) (by omega)).1]; omega),
          h8_sp]; exact hst1_stack.1
      have h9_s0 : st9.getReg s0 = s.getReg s0 := by
        have h := (h8_sp_off 8 (by omega) (by omega)).1
        rw [hr9.2.2.2.2.1, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, h,
          h8_stack_eq _ (by rw [(hsp_off 24 (by omega) (by omega) (by omega)).1]; omega)]
        exact hst1_stack.2.1
      have h9_s1 : st9.getReg s1 = s.getReg s1 := by
        have h := (h8_sp_off 16 (by omega) (by omega)).1
        rw [hr9.2.2.2.2.2.1, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, h,
          h8_stack_eq _ (by rw [(hsp_off 16 (by omega) (by omega) (by omega)).1]; omega)]
        exact hst1_stack.2.2.1
      have h9_s2 : st9.getReg s2 = s.getReg s2 := by
        have h := (h8_sp_off 24 (by omega) (by omega)).1
        rw [hr9.2.2.2.2.2.2.1, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, h,
          h8_stack_eq _ (by rw [(hsp_off 8 (by omega) (by omega) (by omega)).1]; omega)]
        exact hst1_stack.2.2.2.1
      have h9_sp : st9.getReg sp = s.getReg sp := by
        rw [hr9.2.2.2.2.2.2.2.1, h8_sp, BitVec.add_assoc]; simp
      have hf_ret : fetch signImage st9 = some (.base (.JALR zero ra 0#12)) :=
        fetch_sign (i := 509) hr9.1 rfl
      have hstep_ret : Steps signImage st9 1 1 (st9.setPC (s.getReg ra)) :=
        (step_jalr hf_ret).of_state_eq (by simp only [setReg_zero, h9_ra, mask_even_ra _ hra])
      set st10 := st9.setPC (s.getReg ra)
      set d_tot := dpre + stepsP + d_pk1 + 1 + blkLeafSPkPostHash.res.steps + 1
      set c_tot := cpre + cycP + c_pk1 + ORACLE_QUERY_RISCV_CYCLES * 6 + blkLeafSPkPostHash.res.cycles + 1
      have hfuel3 : fuel - dpre - stepsP - d_pk1 - 1 =
          (fuel - d_tot) + (blkLeafSPkPostHash.res.steps + 1) := by
        dsimp only [d_tot, dpre, d_pk1]; unfold S_LEAF_S_MAX at hfuel; omega
      rw [hfuel3, map_execute_steps (Steps.trans hblkPost hstep_ret)]
      have hch : (fun r : Execution =>
          k (((((r.charge (blkLeafSPkPostHash.res.cycles + 1) 0).charge
            (ORACLE_QUERY_RISCV_CYCLES * 6) 6).charge c_pk1 0).charge
            cycP (WOTS_PAIRS * COMP_LEAF_PAIR)).charge cpre 0)) =
          (fun r : Execution => k (r.charge c_tot WOTS_LEAF_COMPRESSIONS)) := by
        funext r; simp only [charge_charge]
        exact congrArg k (congr (congrArg r.charge (by dsimp only [c_tot]; ring))
          (by unfold WOTS_LEAF_COMPRESSIONS WOTS_PAIRS COMP_LEAF_PAIR WOTS_MAX_STEP; decide))
      rw [hch]
      have h9_out_post : ∀ a : Word, (a.toNat < 0x2000 ∨ 0x23C0 ≤ a.toNat) → st10.getMem a = st4.getMem a := fun a ha => by
        change st8.getMem a = st4.getMem a
        rw [getMem_writeHash_2180_frame st7 pkAns a hr7.2.2.2.2.1 (by omega),
          hm7.2.2.2.2.2.2 a (by omega), h7_out_2150 a (by omega),
          hm5.2.2 a (by intro h; subst h; simp at ha) (by intro h; subst h; simp at ha)]
      have h10_cs : CalleeSavedEq s st10 := by
        have hs3 : st9.getReg s3 = s.getReg s3 := hr9.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.1, h4_regs.2.2.2.2.1, hr3.2.2.2.2.2.2.2.1, h2_reg s3 (by decide)]; exact hr1.2.2.2.2.2.2.2.1)
        have hs4 : st9.getReg s4 = s.getReg s4 := hr9.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.1, h4_regs.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.1, h2_reg s4 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.1)
        have hs5 : st9.getReg s5 = s.getReg s5 := hr9.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.1, h4_regs.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.1, h2_reg s5 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.1)
        have hs6 : st9.getReg s6 = s.getReg s6 := hr9.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.2.1, h4_regs.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.1, h2_reg s6 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.1)
        have hs7 : st9.getReg s7 = s.getReg s7 := hr9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.2.2.1, h4_regs.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.1, h2_reg s7 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2.1)
        have hs8 : st9.getReg s8 = s.getReg s8 := hr9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.2.2.2.1, h4_regs.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.1, h2_reg s8 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.1)
        have hs9 : st9.getReg s9 = s.getReg s9 := hr9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.2.2.2.2.1, h4_regs.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h2_reg s9 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        have hs10' : st9.getReg s10 = s.getReg s10 := hr9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (by rw [show st8 = writeHash st7 pkAns from rfl, getReg_writeHash, h7_regs.2.2.2.2.2.2.2.2.2.2.2.1, h4_regs.2.2.2.2.2.2.2.2.2.2.2.1, hr3.2.2.2.2.2.2.2.2.2.2.2.2.2.2, h2_reg s10 (by decide)]; exact hr1.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
        exact ⟨h9_sp, hr9.2.2.2.2.2.2.2.2.1.trans hgp.symm, h9_s0, h9_s1, h9_s2,
          hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10', hr9.2.2.2.2.2.2.2.2.2.1.trans hs11.symm⟩
      exact hcont (trunc128 pkAns) (digsOpt.map fun _ => sig') st10 d_tot c_tot
        (by dsimp only [d_tot, dpre, d_pk1]; unfold S_LEAF_S_MAX; omega)
        (by dsimp only [c_tot, cpre, c_pk1]; unfold C_LEAF_S_MAX; omega)
        rfl
        (by change st9.getReg a0 = _; rw [hr9.2.1, hwh.1, lo64_trunc128])
        (by change st9.getReg a1 = _; rw [hr9.2.2.1, hwh.2.1, hi64_trunc128])
        h10_cs
        (fun heq => by
          have hdo : digsOpt = some digs := by simp [digsOpt, heq]
          refine ⟨sig', by simp [hdo], fun j hj => ?_⟩
          have hs4 := h4_sig digs hdo j hj
          constructor
          · rw [h9_out_post _ (Or.inr (by have := j.isLt; simp [SIGN_SCRATCH_BASE]; omega))]; exact hs4.1
          · rw [h9_out_post _ (Or.inr (by have := j.isLt; simp [SIGN_SCRATCH_BASE]; omega))]; exact hs4.2)
        (fun a ha => by
          rw [h9_out_post a ha.1, h4_fr a ha.1 (ha.2.1.imp id (fun h => by omega))]
          exact h3_mem_ne a ha.2.2.1 (ha.2.2.2.imp (fun h => by omega) id))
        (fun hne a ha => by
          have hdo : digsOpt = none := by simp [digsOpt, hne]
          rw [h9_out_post a ha.1, h4_no hdo a ha.1]
          exact h3_mem_ne a ha.2.1 (ha.2.2.imp (fun h => by omega) id)))



end ShrincsGolfCandidate.W2.Ref.SignHt
