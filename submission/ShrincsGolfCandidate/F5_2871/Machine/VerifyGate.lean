import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers
import ShrincsGolfCandidate.F5_2871.GateCarry

/-!
# 2869 verifier gate helpers (`VerifyGate.lean`)

The verify image's gate stub (`VF_CODE_gate`, `0x22a4`) runs right after the `H_MSG` query:
- it clears bits `48 .. 63` of the answer word `w0` at `ADDR_DIG` (so `check_hmsg` and `decode_hmsg`
  see `hmsg &&& ~~~gateMask`, i.e. `hmsgAcceptW` and the unchanged digest), and
- it ors `w0 >>> 48 = gateRest hmsg` into the low word of the unpacked `auth[3][7]`
  (`ADDR_NARR + 32 * 177 = 0x3620`), so the unchanged hypertree routine verifies
  `gateSpliceSig sig (gateRest hmsg)`.
-/

namespace ShrincsGolfCandidate.F5_2871.Machine.VerifyGate

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Requests
open ShrincsGolfCandidate.F5_2871.Digits
open ShrincsGolfCandidate.F5_2871.BgsCode
open ShrincsGolfCandidate.F5_2871.Spec
open ShrincsGolfCandidate.F5_2871.Wire
open ShrincsGolfCandidate.F5_2871.GateCarry
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.AutoLayout
open ShrincsGolfCandidate.F5_2871.Machine.Base

/-! ### The spliced signature -/

/-- The signature the hypertree routine verifies: `auth[3][7]` with the gate field `g` spliced in. -/
def gateSpliceSig (sig : Sig) (g : Nat) : Sig :=
  { sig with ht := fun l =>
      match l with
      | ⟨0, h⟩ => sig.ht ⟨0, h⟩
      | ⟨1, h⟩ => sig.ht ⟨1, h⟩
      | ⟨2, h⟩ => sig.ht ⟨2, h⟩
      | ⟨3, _⟩ => gateSpliceLayer (sig.ht ⟨3, by decide⟩) g }

theorem gateSpliceSig_ht0 (sig : Sig) (g : Nat) :
    (gateSpliceSig sig g).ht ⟨0, by decide⟩ = sig.ht ⟨0, by decide⟩ := rfl
theorem gateSpliceSig_ht1 (sig : Sig) (g : Nat) :
    (gateSpliceSig sig g).ht ⟨1, by decide⟩ = sig.ht ⟨1, by decide⟩ := rfl
theorem gateSpliceSig_ht2 (sig : Sig) (g : Nat) :
    (gateSpliceSig sig g).ht ⟨2, by decide⟩ = sig.ht ⟨2, by decide⟩ := rfl
theorem gateSpliceSig_ht3 (sig : Sig) (g : Nat) :
    (gateSpliceSig sig g).ht ⟨3, by decide⟩ = gateSpliceLayer (sig.ht ⟨3, by decide⟩) g := rfl

theorem gateSpliceSig_ctr (sig : Sig) (g : Nat) (l : Fin 4) :
    ((gateSpliceSig sig g).ht l).ctr = (sig.ht l).ctr := by
  fin_cases l <;> rfl

theorem sigChainNode_gateSpliceSig (sig : Sig) (g : Nat) (i : Fin N_CHAIN) :
    sigChainNode (gateSpliceSig sig g) i = sigChainNode sig i := rfl

theorem sigMerkleNode_gateSpliceSig (sig : Sig) (g : Nat) (j : Fin N_MERKLE) :
    sigMerkleNode (gateSpliceSig sig g) j =
      if j.val = 41 then gateSplice (sigMerkleNode sig j) g else sigMerkleNode sig j := by
  rcases j with ⟨j, hj⟩
  unfold N_MERKLE at hj
  interval_cases j <;> rfl

theorem carryCleared_gateSpliceSig {sig : Sig} (h : CarryCleared sig) (g : Nat) :
    CarryCleared (gateSpliceSig sig g) := by
  intro l
  fin_cases l
  · exact h ⟨0, by decide⟩
  · exact h ⟨1, by decide⟩
  · exact h ⟨2, by decide⟩
  · exact h ⟨3, by decide⟩

/-- `verifyHtLayerTopF` on a decoded (gate-cleared) top layer is the old top layer on the spliced one. -/
theorem verifyHtLayerTopF_of_cleared (h : Hash) (pos g : Nat) (child : BitVec 256) (sig : Sig)
    (hgc : GateCleared sig) :
    verifyHtLayerTopF h pos g child (sig.ht ⟨3, by decide⟩) =
      verifyHtLayerTop0F h pos child ((gateSpliceSig sig g).ht ⟨3, by decide⟩) := by
  unfold verifyHtLayerTopF
  rw [if_neg (by unfold GateCleared at hgc; rw [hgc]; decide)]
  rfl

/-! ### Memory: the stub's two words -/

/-- Low word of the unpacked `auth[3][7]` (node `N_CHAIN + 41 = 177` of `ADDR_NARR`). -/
abbrev ADDR_GATE_NODE : Word := 0x3620#64

theorem addr_gate_node_eq : ADDR_NARR + BitVec.ofNat 64 (32 * (N_CHAIN + 41)) = ADDR_GATE_NODE := rfl

/-- If only the low word of `auth[3][7]` (or'ed with `g`) and the `H_MSG` word `w0` change, the
memory holds the spliced signature. -/
theorem SigInMem.gateSplice {s t : MachineState} {sig : Sig} (g : Nat) (hs : SigInMem s sig)
    (hlo : t.getMem ADDR_GATE_NODE = s.getMem ADDR_GATE_NODE ||| BitVec.ofNat 64 (g % 2 ^ 16))
    (hother : ∀ a : Word, a ≠ ADDR_GATE_NODE → a ≠ ADDR_DIG → t.getMem a = s.getMem a) :
    SigInMem t (gateSpliceSig sig g) := by
  have hnarr : ∀ k : Nat, k < 32 * N_NODES →
      (ADDR_NARR + BitVec.ofNat 64 k).toNat = 0x2000 + k := fun k hk => by
    unfold N_NODES at hk
    simp only [ADDR_NARR, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hne_dig : ∀ k : Nat, k < 32 * N_NODES → ADDR_NARR + BitVec.ofNat 64 k ≠ ADDR_DIG := fun k hk heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hnarr k hk] at h1
    simp only [ADDR_DIG, BitVec.toNat_ofNat] at h1; omega
  have hne_gate : ∀ k : Nat, k < 32 * N_NODES → k ≠ 32 * (N_CHAIN + 41) →
      ADDR_NARR + BitVec.ofNat 64 k ≠ ADDR_GATE_NODE := fun k hk hk' heq => by
    have h1 := congrArg BitVec.toNat heq; rw [hnarr k hk] at h1
    simp only [ADDR_GATE_NODE, BitVec.toNat_ofNat, N_CHAIN] at h1 hk'; omega
  have hoth : ∀ k : Nat, k < 32 * N_NODES → k ≠ 32 * (N_CHAIN + 41) →
      t.getMem (ADDR_NARR + BitVec.ofNat 64 k) = s.getMem (ADDR_NARR + BitVec.ofNat 64 k) :=
    fun k hk hk' => hother _ (hne_gate k hk hk') (hne_dig k hk)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := i.isLt; unfold N_CHAIN at hi
    rw [sigChainNode_gateSpliceSig]
    refine ⟨?_, ?_, ?_⟩
    · rw [hoth _ (by unfold N_NODES; omega) (by unfold N_CHAIN; omega)]; exact (hs.1 i).1
    · rw [hoth _ (by unfold N_NODES; omega) (by unfold N_CHAIN; omega)]; exact (hs.1 i).2.1
    · rw [hoth _ (by unfold N_NODES; omega) (by unfold N_CHAIN; omega)]; exact (hs.1 i).2.2
  · intro j
    have hj := j.isLt; unfold N_MERKLE at hj
    rw [sigMerkleNode_gateSpliceSig]
    by_cases h41 : j.val = 41
    · rw [if_pos h41]
      have hjv : N_CHAIN + j.val = N_CHAIN + 41 := by rw [h41]
      refine ⟨?_, ?_, ?_⟩
      · rw [hjv, addr_gate_node_eq, hlo, ← addr_gate_node_eq, ← hjv, (hs.2.1 j).1]
        rfl
      · rw [hoth _ (by unfold N_NODES N_CHAIN; omega) (by unfold N_CHAIN; omega)]; exact (hs.2.1 j).2.1
      · rw [hoth _ (by unfold N_NODES N_CHAIN; omega) (by unfold N_CHAIN; omega)]; exact (hs.2.1 j).2.2
    · rw [if_neg h41]
      refine ⟨?_, ?_, ?_⟩
      · rw [hoth _ (by unfold N_NODES N_CHAIN; omega) (by unfold N_CHAIN; omega)]; exact (hs.2.1 j).1
      · rw [hoth _ (by unfold N_NODES N_CHAIN; omega) (by unfold N_CHAIN; omega)]; exact (hs.2.1 j).2.1
      · rw [hoth _ (by unfold N_NODES N_CHAIN; omega) (by unfold N_CHAIN; omega)]; exact (hs.2.1 j).2.2
  · rw [hother _ (by decide) (by decide)]; exact hs.2.2.1
  · rw [hother _ (by decide) (by decide)]; exact hs.2.2.2.1
  · rw [hother _ (by decide) (by decide)]; exact hs.2.2.2.2.1
  · intro l
    have hl := l.isLt
    have hne1 : ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) ≠ ADDR_GATE_NODE := fun heq => by
      have h1 := congrArg BitVec.toNat heq
      simp only [ADDR_CTRS, ADDR_GATE_NODE, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    have hne2 : ADDR_CTRS + BitVec.ofNat 64 (8 * l.val) ≠ ADDR_DIG := fun heq => by
      have h1 := congrArg BitVec.toNat heq
      simp only [ADDR_CTRS, ADDR_DIG, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
    rw [hother _ hne1 hne2, gateSpliceSig_ctr]; exact hs.2.2.2.2.2 l

/-! ### Bit facts about the `H_MSG` answer words -/

theorem gateMask_getLsbD (b : Nat) :
    gateMask.getLsbD b = (decide (b < 256) && (decide (48 ≤ b) && decide (b - 48 < 16))) := by
  unfold gateMask
  rw [BitVec.getLsbD_ofNat, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]

/-- The stub's cleared `w0` is the first word of `hmsg &&& ~~~gateMask`. -/
theorem hmsgW_word0 (x : BitVec 256) :
    (x &&& ~~~gateMask).extractLsb' 0 64 = (x.extractLsb' 0 64 <<< 16) >>> 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, gateMask_getLsbD,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, hb, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h48 : b < 48
  · simp [show b < 256 by omega, show ¬ (48 ≤ b) by omega, show 16 + b < 64 by omega,
      show ¬ (16 + b < 16) by omega, show 16 + b - 16 = b by omega, show b < 64 by omega]
  · simp [show b < 256 by omega, show 48 ≤ b by omega, show b - 48 < 16 by omega,
      show ¬ (16 + b < 64) by omega]

theorem hmsgW_word (x : BitVec 256) (k : Nat) (hk : 64 ≤ k) (hk' : k + 64 ≤ 256) :
    (x &&& ~~~gateMask).extractLsb' k 64 = x.extractLsb' k 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_not, gateMask_getLsbD, hb,
    decide_true, Bool.true_and]
  simp [show k + b < 256 by omega, show ¬ (k + b - 48 < 16) by omega]

/-- `w0 >>> 48` is the gate field. -/
theorem w0_shr48 (x : BitVec 256) :
    (x.extractLsb' 0 64) >>> 48 = BitVec.ofNat 64 (gateRest x % 2 ^ 16) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold gateRest
  rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hb, decide_true,
    Bool.true_and, Nat.zero_add]
  rw [← BitVec.getLsbD, BitVec.getLsbD_extractLsb']
  by_cases h16 : b < 16
  · simp [h16, show 48 + b < 64 by omega]
  · simp [h16, show ¬ (48 + b < 64) by omega]

end ShrincsGolfCandidate.F5_2871.Machine.VerifyGate
