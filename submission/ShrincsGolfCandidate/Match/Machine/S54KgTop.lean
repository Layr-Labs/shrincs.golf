-- Modified 2026-12-19 (Yukon, VM keygen): merged module of the VM-hosted keygen proof (S54Kg); parts are kept in their original order, each in its own section.
import ShrincsGolfCandidate.Match.Machine.S54KgBase
import ShrincsGolfCandidate.Match.CosetNTT
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.S54KgSearch

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgHtTree` -/
section
set_option Elab.async false

/-!
# VM-Safe HT Tree Generation for `s54KgImage` (`S54KgHtTree.lean`)

Proves `s54_ht_tree_safe` (`SafeSimRun s54KgImage ... (htLeavesM (skSeedOf sk) 3 0 none)`):
1. `s54_ht_prf_safe` (`CODE_ht_tree` `0..19`, `0x13e0..0x1430`): `166` `wireHtCall 3 0 i seed`
   PRF `ecall`s writing `1,328` 32-bit words (`joinAns as`) into `[0x4000, 0x54c0)`.
2. `s54_ht_coefs_safe` (`CODE_ht_tree` `20..40`, `0x1430..0x1484`): `329 × 1,328` base-`P_F`
   conversion via `s54_mulmod43_safe`, writing `coefsOf 329 (joinAns as)` into `[0x6000, 0x8920)`.
3. `s54_ht_ntt_safe` (`CODE_ht_tree` `41..193`, `0x1484..0x16e8`): `18`-coset 512-point DIT NTT
   over `ZMod P_F` via `s54_mulmod129_safe`, `s54_submod129_safe`, `s54_addmod129_safe`, writing
   all `9,064` `startOf 3 co lf c` nodes into `[0x10000, 0x451c0)`.
4. `s54_run_fold_chain_safe` (`CODE_run_fold_chain`, `86w @ 0x1798`): 3-tier fold pair staging
   (`c ∈ {13, 17, 19}`) and 42-step hash chain walk matching `(row91 3).walkM`.
5. `s54_ht_leaves_safe` (`CODE_ht_tree` `194..237`, `0x16e8 -> S54_PC_ms_search`): `412` leaves ×
   `22` chains matching `htLeavesM (skSeedOf sk) 3 0 none`, producing `TipStaged128 u lv.1`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable foldTable foldTableRow)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91 lowAt upperPair PairAt BuffersBase
  sourceAt siblings walk_query tail_payload pointerBase tabOffset payload)
open ShrincsGolfCandidate.S2769.Machine (pairA)
open ShrincsGolfCandidate.S2769.CosetNTT (P reverseIndex stage passes dit dit_eq_transform root_order)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-! ### 0. Shared Helpers & `SafeSimRun` Loop Combinator -/

abbrev HT (i : Nat) : Word := S54_PC_ht_tree + BitVec.ofNat 64 (4 * i)
abbrev RFC (i : Nat) : Word := S54_PC_run_fold_chain + BitVec.ofNat 64 (4 * i)

private theorem mem_bytes_val_ht : MEMORY_BYTES = 16777216 := rfl
private theorem vm_lo_val_ht : VM_LO = 0xf80000 := rfl
private theorem vm_hi_val_ht : VM_HI = 0xfc0000 := rfl

private theorem ht_cost_add {a b : ExecCost} {K K' B B' : Nat}
    (h : Cost a K B) (h' : Cost b K' B') : Cost (a.add b) (K + K') (B + B') := by
  unfold Cost ExecCost.add at *; constructor <;> simp only [Nat.mul_add] <;> omega

private theorem ht_cost_mono {a : ExecCost} {K K' B B' : Nat}
    (h : Cost a K B) (hK : K ≤ K') (hB : B ≤ B') : Cost a K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩

theorem safeSeqM_run {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α}
    {I : Nat → List α → MachineState → Prop} {n m K B : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s →
      SafeSimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k = n → I i xs s →
      SafeSimRun image s (seqM f k i) (k * m)
        (fun t as c => I n (xs ++ as) t ∧ Cost c (k * K) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    refine (SafeSimRun.of_steps_val [] (SafeSteps.refl s)).conseq (by omega) ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    obtain rfl : i = n := by omega
    exact ⟨by simpa using hI, by simp [Cost]⟩
  | succ k ih =>
    intro i xs s hi hI
    rw [seqM]
    refine (SafeSimRun.bind_flat (m₂ := k * m) (hstep i xs s (by omega) hI)
      (fun t a c ⟨h1, h2⟩ _ => ?_)).conseq (by rw [Nat.succ_mul]; omega) (fun _ _ _ h _ => h)
    have h3 := (ih (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
    rw [map_eq_bind_pure_comp] at h3
    refine h3.conseq le_rfl ?_
    rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
    refine ⟨by simpa using h4, ht_cost_mono (ht_cost_add h2 h5) ?_ ?_⟩ <;> rw [Nat.succ_mul] <;> omega

private theorem not_mem_sub {l1 l2 : List Reg} (h : ∀ r ∈ l1, r ∈ l2) {r : Reg} (hr : r ∉ l2) :
    r ∉ l1 := fun hm => hr (h r hm)

private theorem bv_ofNat_add_lit (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  bv_ofNat_add a b

private theorem bv_sub1 (n : Nat) :
    BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [← bv_ofNat_add, BitVec.add_assoc, show (BitVec.ofNat 64 1) + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]

private theorem bv_add8  (a : Nat) : BitVec.ofNat 64 a + 8#64  = BitVec.ofNat 64 (a + 8)  := bv_ofNat_add a 8
private theorem bv_add16 (a : Nat) : BitVec.ofNat 64 a + 16#64 = BitVec.ofNat 64 (a + 16) := bv_ofNat_add a 16
private theorem bv_add24 (a : Nat) : BitVec.ofNat 64 a + 24#64 = BitVec.ofNat 64 (a + 24) := bv_ofNat_add a 24
private theorem bv_add32 (a : Nat) : BitVec.ofNat 64 a + 32#64 = BitVec.ofNat 64 (a + 32) := bv_ofNat_add a 32
private theorem bv_add1  (a : Nat) : BitVec.ofNat 64 a + 1#64  = BitVec.ofNat 64 (a + 1)  := bv_ofNat_add a 1

private theorem bv_sub4_step (k : Nat) :
    BitVec.ofNat 64 (0x4000 + 4 * (k + 1)) + 18446744073709551612#64 = BitVec.ofNat 64 (0x4000 + 4 * k) := by
  have h1 : BitVec.ofNat 64 (0x4000 + 4 * (k + 1)) = BitVec.ofNat 64 (0x4000 + 4 * k) + 4#64 := by
    rw [show 0x4000 + 4 * (k + 1) = (0x4000 + 4 * k) + 4 by omega, ← bv_ofNat_add]
  rw [h1, BitVec.add_assoc, show (4#64 : Word) + 18446744073709551612#64 = 0#64 from rfl, BitVec.add_zero]

/-- 3-word canonical `Nat` (`< P_F`) stored at `a, a+8, a+16`. -/
def NatAt (s : MachineState) (a v : Nat) : Prop :=
  v < P_F ∧
  s.getMem (BitVec.ofNat 64 a) = BitVec.ofNat 64 v ∧
  s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 (v / 2 ^ 64) ∧
  s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (v / 2 ^ 128)

theorem NatAt.of_memEq {s t : MachineState} {a v : Nat} (h : NatAt s a v)
    (hm : ∀ k < 3, t.getMem (BitVec.ofNat 64 (a + 8 * k)) = s.getMem (BitVec.ofNat 64 (a + 8 * k))) :
    NatAt t a v :=
  ⟨h.1, (hm 0 (by decide)).trans h.2.1, (hm 1 (by decide)).trans h.2.2.1, (hm 2 (by decide)).trans h.2.2.2⟩

theorem NatAt.toNodeAt {s : MachineState} {a v : Nat} (h : NatAt s a v) :
    NodeAt s (BitVec.ofNat 64 a) (BitVec.ofNat 129 v) := by
  have hv129 : v < 2 ^ 129 := h.1.trans (by decide : P_F < 2 ^ 129)
  have hto : (BitVec.ofNat 129 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv129]
  refine ⟨?_, ?_, ?_⟩
  · rw [h.2.1]; unfold nodeLo0; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hto, Nat.shiftRight_zero]
  · rw [bv_ofNat_add, h.2.2.1]; unfold nodeLo1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, hto, Nat.shiftRight_eq_div_pow]
  · rw [bv_ofNat_add, h.2.2.2]; unfold nodeHiBit; apply BitVec.eq_of_toNat_eq
    have hbit : (BitVec.ofNat 129 v).getLsbD 128 = decide (v / 2 ^ 128 = 1) := by
      rw [BitVec.getLsbD_ofNat, decide_eq_true (by decide : 128 < 129), Bool.true_and,
        Nat.testBit_eq_decide_div_mod_eq]
      have hdiv : v / 2 ^ 128 = 0 ∨ v / 2 ^ 128 = 1 := by omega
      rcases hdiv with hd | hd <;> rw [hd]
    rw [hbit]
    have hdiv : v / 2 ^ 128 = 0 ∨ v / 2 ^ 128 = 1 := by omega
    rcases hdiv with hd | hd <;> rw [hd] <;> decide

theorem NatRegs.of_natAt {s : MachineState} {r0 r1 r2 : Reg} {a v : Nat}
    (ha : NatAt s a v)
    (h0 : s.getReg r0 = s.getMem (BitVec.ofNat 64 a))
    (h1 : s.getReg r1 = s.getMem (BitVec.ofNat 64 (a + 8)))
    (h2 : s.getReg r2 = s.getMem (BitVec.ofNat 64 (a + 16))) :
    NatRegs s r0 r1 r2 v :=
  ⟨h0.trans ha.2.1, h1.trans ha.2.2.1, h2.trans ha.2.2.2⟩

theorem NatAt.of_natRegs {s : MachineState} {r0 r1 r2 : Reg} {a v : Nat}
    (hv : v < P_F) (hr : NatRegs s r0 r1 r2 v)
    (h0 : s.getMem (BitVec.ofNat 64 a) = s.getReg r0)
    (h1 : s.getMem (BitVec.ofNat 64 (a + 8)) = s.getReg r1)
    (h2 : s.getMem (BitVec.ofNat 64 (a + 16)) = s.getReg r2) :
    NatAt s a v :=
  ⟨hv, h0.trans hr.1, h1.trans hr.2.1, h2.trans hr.2.2⟩

/-- Little-endian 32-bit word array at `base`. -/
def Words32At (s : MachineState) (base : Nat) (ws : List Nat) : Prop :=
  (∀ w ∈ ws, w < 2 ^ 32) ∧
  ∀ j < ws.length, (s.getWord32 (BitVec.ofNat 64 (base + 4 * j))).toNat = ws.getD j 0

/-- Little-endian 32-bit word polynomial value: `w_0 + 2^32 * w_1 + ...`. -/
def wordValue32 : List Nat → Nat
  | [] => 0
  | w :: ws => w + 2 ^ 32 * wordValue32 ws

private theorem wordValue32_append (a b : List Nat) :
    wordValue32 (a ++ b) = wordValue32 a + (2 ^ 32) ^ a.length * wordValue32 b := by
  induction a with
  | nil => simp [wordValue32]
  | cons x xs ih =>
    rw [List.cons_append, wordValue32, ih, wordValue32, List.length_cons, pow_succ]
    ring

private theorem wordValue32_drop_succ (ws : List Nat) {j : Nat} (hj : j < ws.length) :
    wordValue32 (ws.drop j) = ws.getD j 0 + 2 ^ 32 * wordValue32 (ws.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, wordValue32, List.getD_eq_getElem _ _ hj]

private theorem word32_of_writeHash (ans : BitVec 256) (s : MachineState) (base : Nat)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 base)
    (h8 : base % 8 = 0) (hhi : base + 32 ≤ MEMORY_BYTES)
    (j : Nat) (hj : j < 8) :
    ((writeHash s ans).getWord32 (BitVec.ofNat 64 (base + 4 * j))).toNat = ans.toNat / 2 ^ (32 * j) % 2 ^ 32 := by
  have hmb := mem_bytes_val_ht
  have hal : alignToDword (BitVec.ofNat 64 (base + 4 * j)) = BitVec.ofNat 64 (base + 8 * (j / 2)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    omega
  have hbo : byteOffset (BitVec.ofNat 64 (base + 4 * j)) / 4 = j % 2 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hw := writeHash_getMem_words s ans
  rw [hx12] at hw
  have hmem : (writeHash s ans).getMem (BitVec.ofNat 64 (base + 8 * (j / 2))) = ans.extractLsb' (64 * (j / 2)) 64 := by
    have hq : j / 2 < 4 := by omega
    interval_cases (j / 2)
    · simpa using hw.1
    · rw [← bv_ofNat_add]; exact hw.2.1
    · rw [← bv_ofNat_add]; exact hw.2.2.1
    · rw [← bv_ofNat_add]; exact hw.2.2.2
  rw [MachineState.getWord32, hal, hbo, hmem]
  have hw_val : (ans.extractLsb' (64 * (j / 2)) 64).toNat = ans.toNat / 2 ^ (64 * (j / 2)) % 2 ^ 64 := by
    rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [extractWord32, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, hw_val]
  have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
  rcases hmod with hm | hm
  · rw [hm]
    have hpow : 64 * (j / 2) = 32 * j := by omega
    rw [hpow]; simp only [Nat.zero_mul, pow_zero, Nat.div_one]
    have : (2 : Nat) ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
    exact Nat.mod_mod_of_dvd _ this
  · rw [hm]
    have hpow : 64 * (j / 2) + 32 = 32 * j := by omega
    have hsplit : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    simp only [Nat.one_mul]
    rw [hsplit, Nat.mod_mul_left_div_self, Nat.div_div_eq_div_mul, ← pow_add, hpow, Nat.mod_mod]

private def ansWords32 (ans : BitVec 256) : List Nat :=
  (List.range 8).map fun j => ans.toNat / 2 ^ (32 * j) % 2 ^ 32

private theorem ansWords32_len (ans : BitVec 256) : (ansWords32 ans).length = 8 := by
  simp [ansWords32]

private theorem ansWords32_lt (ans : BitVec 256) : ∀ w ∈ ansWords32 ans, w < 2 ^ 32 := by
  intro w hw
  simp only [ansWords32, List.mem_map, List.mem_range] at hw
  obtain ⟨_, _, rfl⟩ := hw
  exact Nat.mod_lt _ (by decide)

private theorem wordValue32_ansWords32 (ans : BitVec 256) :
    wordValue32 (ansWords32 ans) = ans.toNat := by
  have hlt := ans.isLt
  have hrg : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [ansWords32, hrg]
  simp only [List.map_cons, List.map_nil, wordValue32]
  omega

private theorem wordValue32_flatMap_ansWords32 (as : List (BitVec 256)) :
    wordValue32 (as.flatMap ansWords32) = joinAns as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, wordValue32_append, wordValue32_ansWords32, ansWords32_len, ih,
      joinAns, show (2 ^ 32 : Nat) ^ 8 = 2 ^ 256 by decide]

/-! ### 1. `s54_ht_prf_safe` (`CODE_ht_tree` `0..19`, `0x13e0 -> 0x1430`) -/

shrincs_block htPrfInit := symRun { noAlias := true } (CODE_ht_tree.take 15) (HT 0) 20
shrincs_block htPrfPre  := symRun {} ((CODE_ht_tree.drop 15).take 1) (HT 15) 4
shrincs_block htPrfPost := symRun {} ((CODE_ht_tree.drop 17).take 3) (HT 17) 8

private theorem ht_prf_hdr_eq (i : Nat) (hi : i < 166) :
    BitVec.ofNat 64 (0x3001 + i * 0x10000) = packHdr0 TAG_PRF 0 3 i 0 0 0 := by
  unfold packHdr0 TAG_PRF
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem ht_prf_query (s : MachineState) (seed : BitVec 128) (i : Nat) (hi : i < 166)
    (h10 : s.getReg .x10 = 0x1000#64) (h11 : s.getReg .x11 = 64#64)
    (hw0 : s.getMem 0x1000#64 = BitVec.ofNat 64 (0x3001 + i * 0x10000))
    (hw1 : s.getMem 0x1008#64 = 0#64)
    (hw2 : s.getMem 0x1010#64 = seed.extractLsb' 0 64)
    (hw3 : s.getMem 0x1018#64 = seed.extractLsb' 64 64)
    (hz : ∀ k < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8 * k)) = 0#64) :
    hashInput s = wireHtCall 3 0 i seed := by
  rw [wireHtCall, wirePrfHt, wirePrf]
  apply hashInput_eq_mkQuery s 0x1000#64 1 le_rfl _ h10 h11 (by decide) (by decide)
  intro j hj
  change j < 8 at hj
  interval_cases j
  · simpa [ht_prf_hdr_eq i hi] using hw0
  · exact hw1
  · exact hw2
  · exact hw3
  · exact hz 0 (by decide)
  · exact hz 1 (by decide)
  · exact hz 2 (by decide)
  · exact hz 3 (by decide)

theorem s54_ht_prf_safe (s : MachineState) (seed : BitVec 128)
    (hpc : s.pc = S54_PC_ht_tree) (hx2 : s.getReg .x2 = 0xfffd30#64) (hx3 : s.getReg .x3 = 0x1000#64)
    (hsk : SkSeedInMem s seed)
    (hz1020 : ∀ k < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8 * k)) = 0#64) :
    SafeSimRun s54KgImage s (seqM (fun i => hQuery (wireHtCall 3 0 i seed)) 166 0) 900
      fun u as c =>
        u.pc = HT 20 ∧ u.getReg .x2 = 0xfffd30#64 ∧ u.getReg .x3 = 0x1000#64 ∧
        u.getReg .x18 = 0x4000#64 ∧ u.getReg .x9 = 0x54c0#64 ∧
        as.length = 166 ∧ Words32At u 0x4000 (as.flatMap ansWords32) ∧
        u.getMem 0x1008#64 = 0#64 ∧
        (∀ k < 4, u.getMem (BitVec.ofNat 64 (0x1020 + 8 * k)) = 0#64) ∧
        MemEqOutside [(0x1000, 0x1020), (0x4000, 0x54c0)] s u ∧
        Cost c 900 166 := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  have hinit := symRun_safe_sound htPrfInit (CodeAt.sub codeAt_ht_tree 0 15 (by decide)) s hpc (by
    simp only [Result.obligsSafe, htPrfInit.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx3]
    exact ⟨by decide, by decide, by decide⟩)
  have hu0_pc : (htPrfInit.res.toState s).pc = HT 15 := rfl
  have hu0_x2 : (htPrfInit.res.toState s).getReg .x2 = 0xfffd30#64 := hx2
  have hu0_x3 : (htPrfInit.res.toState s).getReg .x3 = 0x1000#64 := hx3
  have hu0_x5 : (htPrfInit.res.toState s).getReg .x5 = 0#64 := rfl
  have hu0_x6 : (htPrfInit.res.toState s).getReg .x6 = BitVec.ofNat 64 (0x3001 + 0 * 0x10000) := rfl
  have hu0_x7 : (htPrfInit.res.toState s).getReg .x7 = 0x10000#64 := rfl
  have hu0_x9 : (htPrfInit.res.toState s).getReg .x9 = 0x54c0#64 := rfl
  have hu0_x10 : (htPrfInit.res.toState s).getReg .x10 = 0x1000#64 := by
    simp only [Result.toState, SymState.toState_getReg, htPrfInit.res, RegFile.get, E.eval, BinOp.eval, hx3]
  have hu0_x11 : (htPrfInit.res.toState s).getReg .x11 = 64#64 := rfl
  have hu0_x12 : (htPrfInit.res.toState s).getReg .x12 = 0x4000#64 := rfl
  have hu0_x18 : (htPrfInit.res.toState s).getReg .x18 = 0x4000#64 := rfl
  have hu0_m8 : (htPrfInit.res.toState s).getMem 0x1008#64 = 0#64 := by
    simp only [Result.toState, SymState.toState_getMem, htPrfInit.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx3]
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  have hu0_m10 : (htPrfInit.res.toState s).getMem 0x1010#64 = seed.extractLsb' 0 64 := by
    simp only [Result.toState, SymState.toState_getMem, htPrfInit.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx3]
    rw [if_neg (by decide), if_pos (by decide)]
    exact hsk.1
  have hu0_m18 : (htPrfInit.res.toState s).getMem 0x1018#64 = seed.extractLsb' 64 64 := by
    simp only [Result.toState, SymState.toState_getMem, htPrfInit.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx3]
    rw [if_pos (by decide)]
    exact hsk.2
  have hu0_out : MemEqOutside [(0x1000, 0x1020), (0x4000, 0x54c0)] s (htPrfInit.res.toState s) := by
    intro a ha
    have h1 : a.toNat < 0x1000 ∨ 0x1020 ≤ a.toNat := ha (0x1000, 0x1020) (by simp)
    simp only [Result.toState, SymState.toState_getMem, htPrfInit.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx3]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega),
      if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega),
      if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  generalize htPrfInit.res.toState s = u0 at hinit hu0_pc hu0_x2 hu0_x3 hu0_x5 hu0_x6 hu0_x7 hu0_x9 hu0_x10 hu0_x11 hu0_x12 hu0_x18 hu0_m8 hu0_m10 hu0_m18 hu0_out
  let Inv : Nat → List (BitVec 256) → MachineState → Prop := fun i as t =>
    t.pc = (if i < 166 then HT 15 else HT 20) ∧
    t.getReg .x2 = 0xfffd30#64 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x5 = 0#64 ∧
    t.getReg .x6 = BitVec.ofNat 64 (0x3001 + i * 0x10000) ∧
    t.getReg .x7 = 0x10000#64 ∧ t.getReg .x9 = 0x54c0#64 ∧
    t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
    t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * i) ∧
    t.getReg .x18 = 0x4000#64 ∧
    t.getMem 0x1008#64 = 0#64 ∧
    t.getMem 0x1010#64 = seed.extractLsb' 0 64 ∧
    t.getMem 0x1018#64 = seed.extractLsb' 64 64 ∧
    (∀ k < 4, t.getMem (BitVec.ofNat 64 (0x1020 + 8 * k)) = 0#64) ∧
    as.length = i ∧ Words32At t 0x4000 (as.flatMap ansWords32) ∧
    MemEqOutside [(0x1000, 0x1020), (0x4000, 0x54c0)] s t
  have hloop := safeSeqM_run (image := s54KgImage) (f := fun i => hQuery (wireHtCall 3 0 i seed))
    (I := Inv) (n := 166) (m := 5) (K := 5) (B := 1) (fun i as t hi hI => by
      obtain ⟨tpc, tx2, tx3, tx5, tx6, tx7, tx9, tx10, tx11, tx12, tx18, tm8, tm10, tm18, tz, hlen, hws, hout⟩ := hI
      rw [if_pos hi] at tpc
      have hpre := symRun_safe_sound htPrfPre (CodeAt.sub codeAt_ht_tree 15 1 (by decide)) t tpc (by
        simp only [Result.obligsSafe, htPrfPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, tx3]
        decide)
      have ht1_pc : (htPrfPre.res.toState t).pc = HT 16 := rfl
      have ht1_reg : ∀ r, (htPrfPre.res.toState t).getReg r = t.getReg r := fun r =>
        (SymState.regsPreserved (clob := []) rfl t (htPrfPre.res.pc.eval t)) r (by simp)
      have ht1_m0 : (htPrfPre.res.toState t).getMem 0x1000#64 = BitVec.ofNat 64 (0x3001 + i * 0x10000) := by
        simp only [Result.toState, SymState.toState_getMem, htPrfPre.res, memEval_cons, memEval_nil, Addr.eval, E.eval, tx3, tx6]; rfl
      have ht1_mne : ∀ a : Word, a ≠ 0x1000#64 → (htPrfPre.res.toState t).getMem a = t.getMem a := fun a hne => by
        simp only [Result.toState, SymState.toState_getMem, htPrfPre.res, memEval_cons, memEval_nil, Addr.eval, E.eval, tx3, BitVec.add_zero]
        rw [if_neg hne]
      generalize htPrfPre.res.toState t = t1 at hpre ht1_pc ht1_reg ht1_m0 ht1_mne
      have hfec : fetch s54KgImage t1 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_ht_tree 16 0x00000073#32 rfl t1 ht1_pc]; rfl
      have hvalid : hashArgumentsValid t1 = true := by
        unfold hashArgumentsValid rangeValid
        rw [ht1_reg .x10, ht1_reg .x11, ht1_reg .x12, tx10, tx11, tx12]
        simp only [Bool.and_eq_true, decide_eq_true_eq,
          bv_ofNat_toNat_of_lt (show 0x4000 + 32 * i < 2 ^ 64 by omega),
          show (0x1000#64 : Word).toNat = 0x1000 from rfl, show (64#64 : Word).toNat = 64 from rfl, hmb]
        and_intros <;> (first | decide | omega)
      have hsafe : SafeHash t1 := by
        unfold SafeHash
        rw [ht1_reg .x10, ht1_reg .x11, ht1_reg .x12, tx10, tx11, tx12]
        rw [bv_ofNat_toNat_of_lt (show 0x4000 + 32 * i < 2 ^ 64 by omega)]
        exact ⟨Or.inl (by decide), Or.inl (by omega)⟩
      have hq : hashInput t1 = wireHtCall 3 0 i seed :=
        ht_prf_query t1 seed i hi ((ht1_reg .x10).trans tx10) ((ht1_reg .x11).trans tx11) ht1_m0
          ((ht1_mne _ (by decide)).trans tm8) ((ht1_mne _ (by decide)).trans tm10)
          ((ht1_mne _ (by decide)).trans tm18)
          (fun k hk => (ht1_mne _ (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega)).trans (tz k hk))
      have hec := SafeSimRun.of_hash hfec ((ht1_reg .x5).trans tx5) hvalid hsafe hq
      refine (SafeSimRun.steps_then hpre hec).then_steps_var (M := 3) ?_
      rintro t2 ans c1 ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩ _
      have ht2_pc : (writeHash t1 ans).pc = HT 17 := by
        unfold writeHash; change t1.pc + 4#64 = HT 17; rw [ht1_pc]; decide
      have ht2_reg : ∀ r, (writeHash t1 ans).getReg r = t.getReg r := fun r =>
        (writeHash_getReg t1 ans r).trans (ht1_reg r)
      have hpost := symRun_safe_sound htPrfPost (CodeAt.sub codeAt_ht_tree 17 3 (by decide)) (writeHash t1 ans) ht2_pc trivial
      have ht3_reg : RegsPreserved [.x6, .x12] (writeHash t1 ans) (htPrfPost.res.toState (writeHash t1 ans)) := SymState.regsPreserved rfl (writeHash t1 ans) _
      have ht3_mem : ∀ a, (htPrfPost.res.toState (writeHash t1 ans)).getMem a = (writeHash t1 ans).getMem a :=
        SymState.memEq_of_nil rfl (writeHash t1 ans) _
      have ht3_x6 : (htPrfPost.res.toState (writeHash t1 ans)).getReg .x6 = BitVec.ofNat 64 (0x3001 + (i + 1) * 0x10000) := by
        simp only [Result.toState, SymState.toState_getReg, htPrfPost.res, RegFile.get, E.eval, BinOp.eval, ht2_reg, tx6, tx7]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ht3_x12 : (htPrfPost.res.toState (writeHash t1 ans)).getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (i + 1)) := by
        simp only [Result.toState, SymState.toState_getReg, htPrfPost.res, RegFile.get, E.eval, BinOp.eval, ht2_reg, tx12]
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have ht3_pc : (htPrfPost.res.toState (writeHash t1 ans)).pc = if i + 1 < 166 then HT 15 else HT 20 := by
        simp only [Result.toState, SymState.toState_pc, htPrfPost.res, E.eval, CmpOp.eval, BinOp.eval, ht2_reg, tx12, tx9]
        have hadd : BitVec.ofNat 64 (0x4000 + 32 * i) + 32#64 = BitVec.ofNat 64 (0x4000 + 32 * (i + 1)) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hadd, show BitVec.ult (BitVec.ofNat 64 (0x4000 + 32 * (i + 1))) 0x54c0#64 = decide (i + 1 < 166) by
          simp only [BitVec.ult, bv_ofNat_toNat_of_lt (show 0x4000 + 32 * (i + 1) < 2 ^ 64 by omega),
            show (0x54c0#64 : Word).toNat = 0x54c0 from rfl]; by_cases h : i + 1 < 166 <;> simp [h, show (0x4000 + 32 * (i + 1) < 0x54c0) ↔ i + 1 < 166 by omega]]
        by_cases hlt : i + 1 < 166 <;> simp only [hlt, decide_true, decide_false, ite_true, ite_false] <;> decide
      have ht2_out : ∀ a : Word, a.toNat < 0x4000 + 32 * i ∨ 0x4000 + 32 * (i + 1) ≤ a.toNat →
          (writeHash t1 ans).getMem a = t1.getMem a := fun a ha => by
        apply writeHash_getMem_ne
        · rw [ht1_reg .x12, tx12]; intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
        · rw [ht1_reg .x12, tx12]; intro h; rw [h, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl] at ha; omega
        · rw [ht1_reg .x12, tx12]; intro h; rw [h, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (16#64 : Word).toNat = 16 from rfl] at ha; omega
        · rw [ht1_reg .x12, tx12]; intro h; rw [h, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (24#64 : Word).toNat = 24 from rfl] at ha; omega
      generalize htPrfPost.res.toState (writeHash t1 ans) = t3 at hpost ht3_reg ht3_mem ht3_x6 ht3_x12 ht3_pc
      refine ⟨3, 3, t3, le_rfl, hpost, ?_, ?_⟩
      · refine ⟨ht3_pc, (ht3_reg .x2 (by decide)).trans ((ht2_reg .x2).trans tx2),
          (ht3_reg .x3 (by decide)).trans ((ht2_reg .x3).trans tx3),
          (ht3_reg .x5 (by decide)).trans ((ht2_reg .x5).trans tx5),
          ht3_x6, (ht3_reg .x7 (by decide)).trans ((ht2_reg .x7).trans tx7),
          (ht3_reg .x9 (by decide)).trans ((ht2_reg .x9).trans tx9),
          (ht3_reg .x10 (by decide)).trans ((ht2_reg .x10).trans tx10),
          (ht3_reg .x11 (by decide)).trans ((ht2_reg .x11).trans tx11),
          ht3_x12, (ht3_reg .x18 (by decide)).trans ((ht2_reg .x18).trans tx18),
          (ht3_mem _).trans ((ht2_out _ (Or.inl (by simp; omega))).trans ((ht1_mne _ (by decide)).trans tm8)),
          (ht3_mem _).trans ((ht2_out _ (Or.inl (by simp; omega))).trans ((ht1_mne _ (by decide)).trans tm10)),
          (ht3_mem _).trans ((ht2_out _ (Or.inl (by simp; omega))).trans ((ht1_mne _ (by decide)).trans tm18)),
          fun k hk => (ht3_mem _).trans ((ht2_out _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans
            ((ht1_mne _ (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega)).trans (tz k hk))),
          by simp [hlen], ?_, ?_⟩
        · refine ⟨fun w hw => ?_, fun j hj => ?_⟩
          · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hw
            rcases hw with hw | hw
            · exact hws.1 w hw
            · exact ansWords32_lt ans w hw
          · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hj ⊢
            have hfl_len : (as.flatMap ansWords32).length = 8 * i := by
              rw [List.length_flatMap, show (as.map fun x => (ansWords32 x).length) = List.replicate as.length 8 by
                simp [ansWords32_len], List.sum_replicate, smul_eq_mul, hlen, Nat.mul_comm]
            by_cases hji : j < 8 * i
            · have heq : (as.flatMap ansWords32 ++ ansWords32 ans).getD j 0 = (as.flatMap ansWords32).getD j 0 := by
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
                  List.getElem_append_left (by omega), List.getD_eq_getElem _ _ (by omega)]
              rw [heq, ← hws.2 j (by omega)]
              unfold MachineState.getWord32
              rw [ht3_mem, ht2_out _ (Or.inl (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)),
                ht1_mne _ (by intro h; have := congrArg BitVec.toNat h; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega)]
            · have hj_hi : j - 8 * i < 8 := by rw [List.length_append, hfl_len, ansWords32_len] at hj; omega
              have heq : (as.flatMap ansWords32 ++ ansWords32 ans).getD j 0 = (ansWords32 ans).getD (j - 8 * i) 0 := by
                rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hfl_len, ansWords32_len]; omega),
                  List.getElem_append_right (by omega), List.getD_eq_getElem _ _ (by rw [ansWords32_len]; omega)]
                congr 1; omega
              rw [heq]
              have h32 := word32_of_writeHash ans t1 (0x4000 + 32 * i) ((ht1_reg .x12).trans tx12) (by omega) (by omega) (j - 8 * i) hj_hi
              have ha_eq : 0x4000 + 4 * j = 0x4000 + 32 * i + 4 * (j - 8 * i) := by omega
              have hw_eq : (t3.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * j))).toNat =
                  ((writeHash t1 ans).getWord32 (BitVec.ofNat 64 (0x4000 + 32 * i + 4 * (j - 8 * i)))).toNat := by
                rw [ha_eq]; unfold MachineState.getWord32; rw [ht3_mem]
              rw [hw_eq, h32, List.getD_eq_getElem _ _ (by rw [ansWords32_len]; exact hj_hi)]
              simp [ansWords32]
        · intro a ha
          have ha1 : a.toNat < 0x1000 ∨ 0x1020 ≤ a.toNat := ha (0x1000, 0x1020) (by simp)
          have ha2 : a.toNat < 0x4000 ∨ 0x54c0 ≤ a.toNat := ha (0x4000, 0x54c0) (by simp)
          rw [ht3_mem, ht2_out a (by omega), ht1_mne a (by intro h; rw [h] at ha1; simp at ha1), hout a ha]
      · have hq_blk : (wireHtCall 3 0 i seed).blocks = 1 := rfl
        simp only [Cost, ExecCost.add, hq_blk, show htPrfPre.res.cycles = 1 from rfl]; omega)
    166 0 [] u0 rfl
    ⟨hu0_pc, hu0_x2, hu0_x3, hu0_x5, hu0_x6, hu0_x7, hu0_x9, hu0_x10, hu0_x11, hu0_x12, hu0_x18,
     hu0_m8, hu0_m10, hu0_m18,
     fun k hk => (hu0_out _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1020) ∨ r = (0x4000, 0x54c0)) with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hz1020 k hk),
     rfl, ⟨by simp, fun _ h => by simp at h⟩, hu0_out⟩
  refine (SafeSimRun.steps_then hinit hloop).conseq (by decide) ?_
  rintro u as c ⟨c', ⟨⟨hpc', hx2', hx3', _, _, _, hx9', _, _, _, hx18', hm8', _, _, hz', hlen', hws', hout'⟩, hcost'⟩, _, rfl⟩ _
  rw [if_neg (by decide)] at hpc'
  refine ⟨hpc', hx2', hx3', hx18', hx9', hlen', hws', hm8', hz', hout', ?_⟩
  simp only [Cost, ExecCost.add, show htPrfInit.res.cycles = 15 from rfl, Nat.zero_add] at hcost' ⊢
  omega

/-! ### 2. `s54_ht_coefs_safe` (`CODE_ht_tree` `20..40`, `0x1430 -> 0x1484`) -/

shrincs_block htCoefInit := symRun {} ((CODE_ht_tree.drop 20).take 3) (HT 20) 6
shrincs_block htCoefPre  := symRun {} ((CODE_ht_tree.drop 23).take 8) (HT 23) 12
shrincs_block htCoefStep := symRun {} ((CODE_ht_tree.drop 34).take 2) (HT 34) 6
shrincs_block htCoefPost := symRun {} ((CODE_ht_tree.drop 36).take 5) (HT 36) 10

private theorem setWord32_getWord32_self (s : MachineState) (a : Nat) (v : Nat)
    (ha : a % 4 = 0) (hlt : a + 4 ≤ MEMORY_BYTES) (hv : v < 2 ^ 32) :
    ((s.setWord32 (BitVec.ofNat 64 a) (BitVec.ofNat 32 v)).getWord32 (BitVec.ofNat 64 a)).toNat = v := by
  have hmb := mem_bytes_val_ht
  have hbo : byteOffset (BitVec.ofNat 64 a) / 4 = 0 ∨ byteOffset (BitVec.ofNat 64 a) / 4 = 1 := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
  unfold MachineState.getWord32 MachineState.setWord32
  rw [MachineState.getMem_setMem_eq]
  rcases hbo with h0 | h1
  · rw [h0]
    have hr := replaceWord32_0_toNat (s.getMem (alignToDword (BitVec.ofNat 64 a))) (BitVec.ofNat 32 v)
    simp only [extractWord32, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_zero, Nat.zero_mul, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    omega
  · rw [h1]
    have hr := replaceWord32_1_toNat (s.getMem (alignToDword (BitVec.ofNat 64 a))) (BitVec.ofNat 32 v)
    simp only [extractWord32, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.one_mul, hr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    have hlt' : (s.getMem (alignToDword (BitVec.ofNat 64 a))).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega

private theorem setWord32_getWord32_ne (s : MachineState) (a b : Nat) (v : BitVec 32)
    (ha : a % 4 = 0) (hb : b % 4 = 0) (hlt1 : a + 4 ≤ MEMORY_BYTES) (hlt2 : b + 4 ≤ MEMORY_BYTES) (hne : a ≠ b) :
    (s.setWord32 (BitVec.ofNat 64 a) v).getWord32 (BitVec.ofNat 64 b) = s.getWord32 (BitVec.ofNat 64 b) := by
  have hmb := mem_bytes_val_ht
  unfold MachineState.getWord32 MachineState.setWord32
  by_cases hal : alignToDword (BitVec.ofNat 64 b) = alignToDword (BitVec.ofNat 64 a)
  · rw [hal, MachineState.getMem_setMem_eq]
    have hdiv : b / 8 = a / 8 := by
      have := congrArg BitVec.toNat hal
      rw [alignToDword_toNat, alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      omega
    have hba : byteOffset (BitVec.ofNat 64 a) / 4 ≠ byteOffset (BitVec.ofNat 64 b) / 4 := by
      rw [byteOffset_eq, byteOffset_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have h1 : byteOffset (BitVec.ofNat 64 a) / 4 = 0 ∨ byteOffset (BitVec.ofNat 64 a) / 4 = 1 := by
      rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
    have h2 : byteOffset (BitVec.ofNat 64 b) / 4 = 0 ∨ byteOffset (BitVec.ofNat 64 b) / 4 = 1 := by
      rw [byteOffset_eq, bv_ofNat_toNat_of_lt (by omega)]; omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hba
    · rw [h1, h2]; apply BitVec.eq_of_toNat_eq
      simp only [extractWord32, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.one_mul, replaceWord32_0_toNat]
      have := v.isLt; omega
    · rw [h1, h2]; apply BitVec.eq_of_toNat_eq
      simp only [extractWord32, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_zero, Nat.zero_mul, replaceWord32_1_toNat]
      have := (s.getMem (alignToDword (BitVec.ofNat 64 a))).isLt; omega
    · exact absurd (h1.trans h2.symm) hba
  · rw [MachineState.getMem_setMem_ne hal]

private theorem s54_ht_div_inner (ws : List Nat) (hlen : ws.length = 1328)
    (k : Nat) (hk : k < 1328) :
    ∀ (s : MachineState) (acc : Nat) (qs : List Nat),
      s.pc = HT 31 → acc < P_F →
      s.getReg .x18 = 0x4000#64 → s.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) →
      s.getReg .x15 = 0#64 → s.getReg .x16 = 0#64 →
      s.getReg .x21 = BitVec.ofNat 64 (0x4000 + 4 * k) →
      NatRegs s .x10 .x11 .x12 acc →
      qs.length = 1327 - k →
      Words32At s 0x4000 (ws.take (k + 1) ++ qs) →
      (∀ w ∈ ws, w < 2 ^ 32) →
      ∃ t steps cyc qs', steps ≤ 52 * (k + 1) ∧ cyc ≤ 80 * (k + 1) ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 36 ∧ qs'.length = 1328 ∧
        Words32At t 0x4000 qs' ∧
        wordValue32 qs' * P_F + ((acc * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1))) % P_F) =
          acc * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) +
          wordValue32 qs * P_F * (2 ^ 32) ^ (k + 1) ∧
        NatRegs t .x10 .x11 .x12 ((acc * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1))) % P_F) ∧
        RegsPreserved ([.x1, .x14, .x21] ++ s54Mm43Clob) s t ∧
        MemEqOutside [(0x4000, 0x54c0)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction k with
  | zero =>
    intro s acc qs hpc hacc hx18 hx13 hx15 hx16 hx21 hA hqlen hws hwb
    have hlt0 : 0 < ws.length := by omega
    have hw0_lt : ws.getD 0 0 < 2 ^ 32 := by
      rw [List.getD_eq_getElem _ _ hlt0]; exact hwb _ (List.getElem_mem hlt0)
    have hf_lwu : fetch s54KgImage s = some (.base (.LWU .x14 .x21 0#12)) := by
      rw [CodeAt.fetch_at codeAt_ht_tree 31 0x000ae703#32 rfl s hpc]; rfl
    have hv_lwu : safeAccessValid (s.getReg .x21 + signExtend12 0#12) 4 = true := by
      rw [hx21, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact ok_sub_lo (a := 0x4000) (w := 4) (by decide) (by decide)
    have st1 := SafeSteps.of_lwu hf_lwu hv_lwu
    set u1 := ((s.setReg .x14 ((s.getWord32 (s.getReg .x21 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)) with hu1_def
    have hu1_pc : u1.pc = HT 32 := by rw [hu1_def]; change s.pc + 4#64 = HT 32; rw [hpc]; decide
    have hu1_x14 : u1.getReg .x14 = BitVec.ofNat 64 (ws.getD 0 0) := by
      simp only [hu1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x14) (by decide),
        hx21, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have h0 := hws.2 0 (by simp [hlen])
      rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_left (by simp [hlen]),
        List.getElem_take, ← List.getD_eq_getElem _ _ hlt0] at h0
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide)),
        bv_ofNat_toNat_of_lt (by omega)]
      exact h0
    have hu1_reg_ne : ∀ r, r ≠ .x14 → u1.getReg r = s.getReg r := fun r hr => by
      simp only [hu1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
    obtain ⟨u2, st2, hu2_pc, _, hu2_ra, ru2, mu2⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 32 1 (by decide))
      (tgt := S54_PC_mulmod43) (off := BitVec.ofInt 21 (-740)) rfl (by decide) u1 hu1_pc
    have hw0_P : ws.getD 0 0 < P_F := lt_trans hw0_lt (by decide)
    have hB2 : NatRegs u2 .x14 .x15 .x16 (ws.getD 0 0) :=
      ⟨(ru2 .x14 (by decide)).trans hu1_x14,
       (ru2 .x15 (by decide)).trans ((hu1_reg_ne .x15 (by decide)).trans (hx15.trans (by rw [Nat.div_eq_of_lt (by omega)]))),
       (ru2 .x16 (by decide)).trans ((hu1_reg_ne .x16 (by decide)).trans (hx16.trans (by rw [Nat.div_eq_of_lt (by omega)])))⟩
    have hA2 : NatRegs u2 .x10 .x11 .x12 acc :=
      ⟨(ru2 .x10 (by decide)).trans ((hu1_reg_ne .x10 (by decide)).trans hA.1),
       (ru2 .x11 (by decide)).trans ((hu1_reg_ne .x11 (by decide)).trans hA.2.1),
       (ru2 .x12 (by decide)).trans ((hu1_reg_ne .x12 (by decide)).trans hA.2.2)⟩
    obtain ⟨u3, km, cym, hkm, hcym, st3, hu3_pc, hu3_A, hu3_q, ru3, mu3⟩ :=
      s54_mulmod43_safe u2 hu2_pc acc (2 ^ 32) (ws.getD 0 0) hacc (by decide) hw0_P hA2
        ((ru2 .x13 (by decide)).trans ((hu1_reg_ne .x13 (by decide)).trans hx13)) hB2
    have hu3_pc' : u3.pc = HT 33 := by rw [hu3_pc, hu2_ra]; decide
    have hu3_x21 : u3.getReg .x21 = BitVec.ofNat 64 0x4000 :=
      (ru3 .x21 (by decide)).trans ((ru2 .x21 (by decide)).trans ((hu1_reg_ne .x21 (by decide)).trans hx21))
    have hf_sw : fetch s54KgImage u3 = some (.base (.SW .x21 .x17 0#12)) := by
      rw [CodeAt.fetch_at codeAt_ht_tree 33 0x011aa023#32 rfl u3 hu3_pc']; rfl
    have hv_sw : safeAccessValid (u3.getReg .x21 + signExtend12 0#12) 4 = true := by
      rw [hu3_x21, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact ok_sub_lo (a := 0x4000) (w := 4) (by decide) (by decide)
    have st4 := SafeSteps.of_sw hf_sw hv_sw
    obtain ⟨q0, hq0_def⟩ : ∃ q0, q0 = (acc * 2 ^ 32 + ws.getD 0 0) / P_F := ⟨_, rfl⟩
    have hq0_lt : q0 < 2 ^ 32 := hq0_def ▸ Nat.div_lt_of_lt_mul <| calc
      acc * 2 ^ 32 + ws.getD 0 0 < acc * 2 ^ 32 + 2 ^ 32 := Nat.add_lt_add_left hw0_lt _
      _ = (acc + 1) * 2 ^ 32 := by ring
      _ ≤ P_F * 2 ^ 32 := Nat.mul_le_mul_right _ hacc
      _ = 2 ^ 32 * P_F := Nat.mul_comm _ _
    have hdm0 : q0 * P_F + (acc * 2 ^ 32 + ws.getD 0 0) % P_F = acc * 2 ^ 32 + ws.getD 0 0 := by
      rw [hq0_def, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hsw_val : (u3.getReg .x17).truncate 32 = BitVec.ofNat 32 q0 := by
      rw [hu3_q, hq0_def]; apply BitVec.eq_of_toNat_eq; simp
    clear hq0_def
    set u4 := (u3.setWord32 (u3.getReg .x21 + signExtend12 0#12) ((u3.getReg .x17).truncate 32)).setPC (u3.pc + 4#64) with hu4_def
    have hu4_pc : u4.pc = HT 34 := by rw [hu4_def]; change u3.pc + 4#64 = HT 34; rw [hu3_pc']; decide
    have hu4_reg : ∀ r, u4.getReg r = u3.getReg r := fun _ => rfl
    have st5 := symRun_safe_sound htCoefStep (CodeAt.sub codeAt_ht_tree 34 2 (by decide)) u4 hu4_pc trivial
    have hu5_pc : (htCoefStep.res.toState u4).pc = HT 36 := by
      simp only [Result.toState, SymState.toState_pc, htCoefStep.res, E.eval, CmpOp.eval, BinOp.eval,
        hu4_reg, hu3_x21, (ru3 .x18 (by decide)).trans ((ru2 .x18 (by decide)).trans ((hu1_reg_ne .x18 (by decide)).trans hx18))]
      decide
    have ru5 : RegsPreserved [.x21] u4 (htCoefStep.res.toState u4) := SymState.regsPreserved rfl u4 _
    have mu5 : ∀ a, (htCoefStep.res.toState u4).getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
    generalize htCoefStep.res.toState u4 = u5 at st5 hu5_pc ru5 mu5
    have hsw_addr : u3.getReg .x21 + signExtend12 0#12 = BitVec.ofNat 64 0x4000 := by
      rw [hu3_x21]; exact BitVec.add_zero _
    refine ⟨u5, _, _, q0 :: qs, by simp only [htCoefStep.res]; omega, by simp only [htCoefStep.res]; omega,
      (((st1.trans st2).trans st3).trans st4).trans st5, hu5_pc, by simp [hqlen], ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hq0_lt; exact hws.1 w (by simp [hw]),
        fun j hj => ?_⟩
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
        have h1 : u5.getWord32 (BitVec.ofNat 64 0x4000) =
            (u3.setWord32 (BitVec.ofNat 64 0x4000) (BitVec.ofNat 32 q0)).getWord32 (BitVec.ofNat 64 0x4000) := by
          unfold MachineState.getWord32; rw [mu5, hu4_def, MachineState.getMem_setPC, hsw_addr, hsw_val]
        rw [h1]
        exact setWord32_getWord32_self u3 0x4000 q0 (by decide) (by omega) hq0_lt
      | succ j' =>
        have h1 : u5.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * (j' + 1))) =
            s.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * (j' + 1))) := by
          have h2 : u5.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * (j' + 1))) =
              (u3.setWord32 (BitVec.ofNat 64 0x4000) (BitVec.ofNat 32 q0)).getWord32
                (BitVec.ofNat 64 (0x4000 + 4 * (j' + 1))) := by
            unfold MachineState.getWord32; rw [mu5, hu4_def, MachineState.getMem_setPC, hsw_addr, hsw_val]
          rw [h2, setWord32_getWord32_ne u3 0x4000 (0x4000 + 4 * (j' + 1)) (BitVec.ofNat 32 q0)
            (by decide) (by omega) (by omega) (by simp [hqlen] at hj; omega) (by omega)]
          unfold MachineState.getWord32; rw [mu3, mu2, hu1_mem]
        rw [h1]
        have hprev := hws.2 (j' + 1) (by simp [hlen, hqlen] at hj ⊢; omega)
        rw [hprev]
        have htk : ws.take 1 = [ws.getD 0 0] := by
          cases ws with | nil => simp at hlen | cons x xs => rfl
        rw [htk]; rfl
    · have htk : ws.take 1 = [ws.getD 0 0] := by
        cases ws with | nil => simp at hlen | cons x xs => rfl
      rw [htk, wordValue32, wordValue32, wordValue32, Nat.mul_zero, Nat.add_zero, pow_one]
      calc (q0 + 2 ^ 32 * wordValue32 qs) * P_F + (acc * 2 ^ 32 + ws.getD 0 0) % P_F
          = q0 * P_F + (acc * 2 ^ 32 + ws.getD 0 0) % P_F + wordValue32 qs * P_F * 2 ^ 32 := by ring
        _ = acc * 2 ^ 32 + ws.getD 0 0 + wordValue32 qs * P_F * 2 ^ 32 := by rw [hdm0]
    · have htk : ws.take 1 = [ws.getD 0 0] := by
        cases ws with | nil => simp at hlen | cons x xs => rfl
      rw [htk, wordValue32, wordValue32, Nat.mul_zero, Nat.add_zero, pow_one]
      exact ⟨(ru5 .x10 (by decide)).trans ((hu4_reg .x10).trans hu3_A.1),
        (ru5 .x11 (by decide)).trans ((hu4_reg .x11).trans hu3_A.2.1),
        (ru5 .x12 (by decide)).trans ((hu4_reg .x12).trans hu3_A.2.2)⟩
    · intro r hr
      exact (ru5 r (not_mem_sub (by decide) hr)).trans <| (hu4_reg r).trans <|
        (ru3 r (not_mem_sub (by decide) hr)).trans <| (ru2 r (not_mem_sub (by decide) hr)).trans <|
        hu1_reg_ne r (fun h => hr (by simp [h]))
    · intro a ha
      have ha' : a.toNat < 0x4000 ∨ 0x54c0 ≤ a.toNat := ha (0x4000, 0x54c0) (by simp)
      rw [mu5, hu4_def, MachineState.getMem_setPC, hsw_addr]
      unfold MachineState.setWord32
      have hal : alignToDword (BitVec.ofNat 64 0x4000) = 0x4000#64 := rfl
      rw [hal, MachineState.getMem_setMem_ne (by intro h; rw [h] at ha'; exact absurd ha' (by decide)), mu3, mu2, hu1_mem]
  | succ k ih =>
    intro s acc qs hpc hacc hx18 hx13 hx15 hx16 hx21 hA hqlen hws hwb
    have hlt_k : k + 1 < ws.length := by omega
    have hwk_lt : ws.getD (k + 1) 0 < 2 ^ 32 := by
      rw [List.getD_eq_getElem _ _ hlt_k]; exact hwb _ (List.getElem_mem hlt_k)
    have hf_lwu : fetch s54KgImage s = some (.base (.LWU .x14 .x21 0#12)) := by
      rw [CodeAt.fetch_at codeAt_ht_tree 31 0x000ae703#32 rfl s hpc]; rfl
    have hv_lwu : safeAccessValid (s.getReg .x21 + signExtend12 0#12) 4 = true := by
      rw [hx21, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact ok_sub_lo (a := 0x4000 + 4 * (k + 1)) (w := 4) (by omega) (by omega)
    have st1 := SafeSteps.of_lwu hf_lwu hv_lwu
    set u1 := ((s.setReg .x14 ((s.getWord32 (s.getReg .x21 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64)) with hu1_def
    have hu1_pc : u1.pc = HT 32 := by rw [hu1_def]; change s.pc + 4#64 = HT 32; rw [hpc]; decide
    have hu1_x14 : u1.getReg .x14 = BitVec.ofNat 64 (ws.getD (k + 1) 0) := by
      simp only [hu1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (r := .x14) (by decide),
        hx21, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      have h0 := hws.2 (k + 1) (by simp [hlen]; omega)
      rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_left (by simp [hlen]; omega),
        List.getElem_take, ← List.getD_eq_getElem _ _ hlt_k] at h0
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans (BitVec.isLt _) (by decide)),
        bv_ofNat_toNat_of_lt (by omega)]
      exact h0
    have hu1_reg_ne : ∀ r, r ≠ .x14 → u1.getReg r = s.getReg r := fun r hr => by
      simp only [hu1_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
    have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun _ => rfl
    obtain ⟨u2, st2, hu2_pc, _, hu2_ra, ru2, mu2⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 32 1 (by decide))
      (tgt := S54_PC_mulmod43) (off := BitVec.ofInt 21 (-740)) rfl (by decide) u1 hu1_pc
    have hwk_P : ws.getD (k + 1) 0 < P_F := lt_trans hwk_lt (by decide)
    have hB2 : NatRegs u2 .x14 .x15 .x16 (ws.getD (k + 1) 0) :=
      ⟨(ru2 .x14 (by decide)).trans hu1_x14,
       (ru2 .x15 (by decide)).trans ((hu1_reg_ne .x15 (by decide)).trans (hx15.trans (by rw [Nat.div_eq_of_lt (by omega)]))),
       (ru2 .x16 (by decide)).trans ((hu1_reg_ne .x16 (by decide)).trans (hx16.trans (by rw [Nat.div_eq_of_lt (by omega)])))⟩
    have hA2 : NatRegs u2 .x10 .x11 .x12 acc :=
      ⟨(ru2 .x10 (by decide)).trans ((hu1_reg_ne .x10 (by decide)).trans hA.1),
       (ru2 .x11 (by decide)).trans ((hu1_reg_ne .x11 (by decide)).trans hA.2.1),
       (ru2 .x12 (by decide)).trans ((hu1_reg_ne .x12 (by decide)).trans hA.2.2)⟩
    obtain ⟨u3, km, cym, hkm, hcym, st3, hu3_pc, hu3_A, hu3_q, ru3, mu3⟩ :=
      s54_mulmod43_safe u2 hu2_pc acc (2 ^ 32) (ws.getD (k + 1) 0) hacc (by decide) hwk_P hA2
        ((ru2 .x13 (by decide)).trans ((hu1_reg_ne .x13 (by decide)).trans hx13)) hB2
    have hu3_pc' : u3.pc = HT 33 := by rw [hu3_pc, hu2_ra]; decide
    have hu3_x21 : u3.getReg .x21 = BitVec.ofNat 64 (0x4000 + 4 * (k + 1)) :=
      (ru3 .x21 (by decide)).trans ((ru2 .x21 (by decide)).trans ((hu1_reg_ne .x21 (by decide)).trans hx21))
    have hf_sw : fetch s54KgImage u3 = some (.base (.SW .x21 .x17 0#12)) := by
      rw [CodeAt.fetch_at codeAt_ht_tree 33 0x011aa023#32 rfl u3 hu3_pc']; rfl
    have hv_sw : safeAccessValid (u3.getReg .x21 + signExtend12 0#12) 4 = true := by
      rw [hu3_x21, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact ok_sub_lo (a := 0x4000 + 4 * (k + 1)) (w := 4) (by omega) (by omega)
    have st4 := SafeSteps.of_sw hf_sw hv_sw
    obtain ⟨qk, hqk_def⟩ : ∃ qk, qk = (acc * 2 ^ 32 + ws.getD (k + 1) 0) / P_F := ⟨_, rfl⟩
    obtain ⟨acc', hacc'_def⟩ : ∃ acc', acc' = (acc * 2 ^ 32 + ws.getD (k + 1) 0) % P_F := ⟨_, rfl⟩
    have hqk_lt : qk < 2 ^ 32 := hqk_def ▸ Nat.div_lt_of_lt_mul <| calc
      acc * 2 ^ 32 + ws.getD (k + 1) 0 < acc * 2 ^ 32 + 2 ^ 32 := Nat.add_lt_add_left hwk_lt _
      _ = (acc + 1) * 2 ^ 32 := by ring
      _ ≤ P_F * 2 ^ 32 := Nat.mul_le_mul_right _ hacc
      _ = 2 ^ 32 * P_F := Nat.mul_comm _ _
    have hacc'_lt : acc' < P_F := hacc'_def ▸ Nat.mod_lt _ (by decide)
    have hdm : qk * P_F + acc' = acc * 2 ^ 32 + ws.getD (k + 1) 0 := by
      rw [hqk_def, hacc'_def, Nat.mul_comm]; exact Nat.div_add_mod _ _
    have hsw_val : (u3.getReg .x17).truncate 32 = BitVec.ofNat 32 qk := by
      rw [hu3_q, hqk_def]; apply BitVec.eq_of_toNat_eq; simp
    have hu3_A' : NatRegs u3 .x10 .x11 .x12 acc' := hacc'_def ▸ hu3_A
    clear hqk_def hacc'_def
    set u4 := (u3.setWord32 (u3.getReg .x21 + signExtend12 0#12) ((u3.getReg .x17).truncate 32)).setPC (u3.pc + 4#64) with hu4_def
    have hu4_pc : u4.pc = HT 34 := by rw [hu4_def]; change u3.pc + 4#64 = HT 34; rw [hu3_pc']; decide
    have hu4_reg : ∀ r, u4.getReg r = u3.getReg r := fun _ => rfl
    have st5 := symRun_safe_sound htCoefStep (CodeAt.sub codeAt_ht_tree 34 2 (by decide)) u4 hu4_pc trivial
    have hsub4 : BitVec.ofNat 64 (0x4000 + 4 * (k + 1)) + 18446744073709551612#64 = BitVec.ofNat 64 (0x4000 + 4 * k) :=
      bv_sub4_step k
    have hu5_pc : (htCoefStep.res.toState u4).pc = HT 31 := by
      simp only [Result.toState, SymState.toState_pc, htCoefStep.res, E.eval, CmpOp.eval, BinOp.eval,
        hu4_reg, hu3_x21, (ru3 .x18 (by decide)).trans ((ru2 .x18 (by decide)).trans ((hu1_reg_ne .x18 (by decide)).trans hx18)),
        hsub4, bv_ult_eq, bv_ofNat_toNat_of_lt (show 0x4000 + 4 * k < 2 ^ 64 by omega),
        show (0x4000#64 : Word).toNat = 0x4000 from rfl,
        decide_eq_false (show ¬(0x4000 + 4 * k < 0x4000) by omega)]
      decide
    have hu5_x21 : (htCoefStep.res.toState u4).getReg .x21 = BitVec.ofNat 64 (0x4000 + 4 * k) := by
      simp only [Result.toState, SymState.toState_getReg, htCoefStep.res, RegFile.get, E.eval, BinOp.eval,
        hu4_reg, hu3_x21, hsub4]
    have ru5 : RegsPreserved [.x21] u4 (htCoefStep.res.toState u4) := SymState.regsPreserved rfl u4 _
    have mu5 : ∀ a, (htCoefStep.res.toState u4).getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
    generalize htCoefStep.res.toState u4 = u5 at st5 hu5_pc hu5_x21 ru5 mu5
    have hsw_addr : u3.getReg .x21 + signExtend12 0#12 = BitVec.ofNat 64 (0x4000 + 4 * (k + 1)) := by
      rw [hu3_x21]; exact BitVec.add_zero _
    have hws5 : Words32At u5 0x4000 (ws.take (k + 1) ++ (qk :: qs)) := by
      refine ⟨fun w hw => ?_, fun j hj => ?_⟩
      · rcases List.mem_append.mp hw with hw | hw
        · exact hwb w (List.mem_of_mem_take hw)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact hqk_lt
          · exact hws.1 w (by simp [hw])
      · have htk_len : (ws.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
        by_cases hjeq : j = k + 1
        · subst hjeq
          have heq : (ws.take (k + 1) ++ qk :: qs).getD (k + 1) 0 = qk := by
            rw [List.getD_eq_getElem _ _ (by simp [htk_len]), List.getElem_append_right (by omega)]
            simp only [htk_len, Nat.sub_self]; rfl
          rw [heq]
          have : u5.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * (k + 1))) =
              (u3.setWord32 (BitVec.ofNat 64 (0x4000 + 4 * (k + 1))) (BitVec.ofNat 32 qk)).getWord32
                (BitVec.ofNat 64 (0x4000 + 4 * (k + 1))) := by
            unfold MachineState.getWord32; rw [mu5, hu4_def, MachineState.getMem_setPC, hsw_addr, hsw_val]
          rw [this]
          exact setWord32_getWord32_self u3 (0x4000 + 4 * (k + 1)) qk (by omega) (by omega) hqk_lt
        · have hne : 0x4000 + 4 * (k + 1) ≠ 0x4000 + 4 * j := by omega
          have : u5.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * j)) = s.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * j)) := by
            have h1 : u5.getWord32 (BitVec.ofNat 64 (0x4000 + 4 * j)) =
                (u3.setWord32 (BitVec.ofNat 64 (0x4000 + 4 * (k + 1))) (BitVec.ofNat 32 qk)).getWord32
                  (BitVec.ofNat 64 (0x4000 + 4 * j)) := by
              unfold MachineState.getWord32; rw [mu5, hu4_def, MachineState.getMem_setPC, hsw_addr, hsw_val]
            rw [h1, setWord32_getWord32_ne u3 _ _ _ (by omega) (by omega) (by omega)
              (by simp [htk_len, hqlen] at hj; omega) hne]
            unfold MachineState.getWord32; rw [mu3, mu2, hu1_mem]
          rw [this]
          have hprev := hws.2 j (by simp [htk_len, hqlen, hlen] at hj ⊢; omega)
          rw [hprev]
          by_cases hlt : j < k + 1
          · rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_left (by simp [hlen]; omega),
              List.getElem_take, List.getD_eq_getElem _ _ (by simp [htk_len]; omega),
              List.getElem_append_left (by omega), List.getElem_take]
          · rw [List.getD_eq_getElem _ _ (by simp [hlen, hqlen] at hj ⊢; omega),
              List.getElem_append_right (by simp [hlen]; omega),
              List.getD_eq_getElem _ _ (by simp [htk_len, hqlen] at hj ⊢; omega),
              List.getElem_append_right (by omega)]
            have htk2 : (ws.take (k + 1 + 1)).length = k + 2 := by rw [List.length_take]; omega
            have hsub : j - (k + 1) = (j - (k + 2)) + 1 := by omega
            simp only [htk_len, htk2, hsub]; rfl
    have hA5 : NatRegs u5 .x10 .x11 .x12 acc' :=
      ⟨(ru5 .x10 (by decide)).trans ((hu4_reg .x10).trans hu3_A'.1),
       (ru5 .x11 (by decide)).trans ((hu4_reg .x11).trans hu3_A'.2.1),
       (ru5 .x12 (by decide)).trans ((hu4_reg .x12).trans hu3_A'.2.2)⟩
    have hm5_out : MemEqOutside [(0x4000, 0x54c0)] s u5 := fun a ha => by
      have ha' : a.toNat < 0x4000 ∨ 0x54c0 ≤ a.toNat := ha (0x4000, 0x54c0) (by simp)
      rw [mu5, hu4_def, MachineState.getMem_setPC, hsw_addr]
      unfold MachineState.setWord32
      rw [MachineState.getMem_setMem_ne (by intro h; have := congrArg BitVec.toNat h; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at this; omega), mu3, mu2, hu1_mem]
    have hr5_pres : RegsPreserved ([.x1, .x14, .x21] ++ s54Mm43Clob) s u5 := fun r hr =>
      (ru5 r (not_mem_sub (by decide) hr)).trans <| (hu4_reg r).trans <|
        (ru3 r (not_mem_sub (by decide) hr)).trans <| (ru2 r (not_mem_sub (by decide) hr)).trans <|
        hu1_reg_ne r (fun h => hr (by simp [h]))
    obtain ⟨t, st_rest, cy_rest, qs', hst_r, hcy_r, hsteps_r, ht_pc, hqs'_len, hws_t, hval_t, hAt, hrt, hmt⟩ :=
      ih (by omega) u5 acc' (qk :: qs) hu5_pc hacc'_lt
        ((hr5_pres .x18 (by decide)).trans hx18) ((hr5_pres .x13 (by decide)).trans hx13)
        ((hr5_pres .x15 (by decide)).trans hx15) ((hr5_pres .x16 (by decide)).trans hx16)
        hu5_x21 hA5 (by simp [hqlen]; omega) hws5 hwb
    have htake_succ : wordValue32 (ws.take (k + 2)) =
        wordValue32 (ws.take (k + 1)) + (2 ^ 32) ^ (k + 1) * ws.getD (k + 1) 0 := by
      have h1 : ws.take (k + 2) = ws.take (k + 1) ++ [ws.getD (k + 1) 0] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_k, List.getD_eq_getElem _ _ hlt_k]; rfl
      rw [h1, wordValue32_append, List.length_take, Nat.min_eq_left (by omega), wordValue32, wordValue32]
      ring
    have hmod_eq : (acc' * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1))) % P_F =
        (acc * (2 ^ 32) ^ (k + 2) + wordValue32 (ws.take (k + 2))) % P_F := by
      have htot : acc * (2 ^ 32) ^ (k + 2) + wordValue32 (ws.take (k + 2)) =
          acc' * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) +
          P_F * (qk * (2 ^ 32) ^ (k + 1)) := by
        calc acc * (2 ^ 32) ^ (k + 2) + wordValue32 (ws.take (k + 2))
            = (acc * 2 ^ 32 + ws.getD (k + 1) 0) * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) := by rw [htake_succ, pow_succ']; ring
          _ = (qk * P_F + acc') * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) := by rw [← hdm]
          _ = acc' * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) + P_F * (qk * (2 ^ 32) ^ (k + 1)) := by ring
      rw [htot, Nat.add_mul_mod_self_left]
    refine ⟨t, _, _, qs', by simp only [htCoefStep.res]; omega, by simp only [htCoefStep.res]; omega,
      (((((st1.trans st2).trans st3).trans st4).trans st5).trans hsteps_r),
      ht_pc, hqs'_len, hws_t, ?_, ?_,
      hr5_pres.trans hrt (fun _ h => h) (fun _ h => h), hm5_out.trans hmt⟩
    · rw [← hmod_eq]
      rw [wordValue32] at hval_t
      have htot : acc * (2 ^ 32) ^ (k + 2) + wordValue32 (ws.take (k + 2)) =
          acc' * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) +
          qk * P_F * (2 ^ 32) ^ (k + 1) := by
        calc acc * (2 ^ 32) ^ (k + 2) + wordValue32 (ws.take (k + 2))
            = (acc * 2 ^ 32 + ws.getD (k + 1) 0) * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) := by rw [htake_succ, pow_succ']; ring
          _ = (qk * P_F + acc') * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) := by rw [← hdm]
          _ = acc' * (2 ^ 32) ^ (k + 1) + wordValue32 (ws.take (k + 1)) + qk * P_F * (2 ^ 32) ^ (k + 1) := by ring
      have hp : (2 ^ 32 : Nat) ^ (k + 2) = 2 ^ 32 * (2 ^ 32) ^ (k + 1) := pow_succ' _ _
      rw [htot, hp]; linarith only [hval_t]
    · rwa [← hmod_eq]

private theorem s54_ht_coefs_loop (n : Nat) (hn_pos : n > 0) (hn : n ≤ 329) :
    ∀ (idx : Nat) (s : MachineState) (ws : List Nat),
      idx + n = 329 → s.pc = HT 23 →
      s.getReg .x18 = 0x4000#64 → s.getReg .x9 = 0x54c0#64 →
      s.getReg .x19 = BitVec.ofNat 64 (0x6000 + 32 * idx) →
      s.getReg .x20 = 0x8920#64 →
      ws.length = 1328 → Words32At s 0x4000 ws →
      ∃ t steps cyc, steps ≤ 69100 * n ∧ cyc ≤ 106300 * n ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 41 ∧
        (∀ j < n, NatAt t (0x6000 + 32 * (idx + j)) ((coefsOf n (wordValue32 ws)).getD j 0)) ∧
        RegsPreserved ([.x1, .x13, .x14, .x15, .x16, .x19, .x21] ++ s54Mm43Clob) s t ∧
        MemEqOutside [(0x4000, 0x54c0), (0x6000 + 32 * idx, 0x6000 + 32 * (idx + n))] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction n with
  | zero =>
    intro idx s ws hsum hpc _ _ _ _ _ _
    -- note: zero case is unreachable when called with n = 329; we handle n = 1 as base or check below
    exfalso; omega
  | succ n ih =>
    intro idx s ws hsum hpc hx18 hx9 hx19 hx20 hlen hws
    have hpre := symRun_safe_sound htCoefPre (CodeAt.sub codeAt_ht_tree 23 8 (by decide)) s hpc trivial
    have hu1_pc : (htCoefPre.res.toState s).pc = HT 31 := rfl
    have hu1_x21 : (htCoefPre.res.toState s).getReg .x21 = BitVec.ofNat 64 (0x4000 + 4 * 1327) := by
      simp only [Result.toState, SymState.toState_getReg, htCoefPre.res, RegFile.get, E.eval, BinOp.eval, hx9]; decide
    have hu1_x13 : (htCoefPre.res.toState s).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) := by
      simp only [Result.toState, SymState.toState_getReg, htCoefPre.res, RegFile.get, E.eval, BinOp.eval]; decide
    have hu1_A : NatRegs (htCoefPre.res.toState s) .x10 .x11 .x12 0 := ⟨rfl, rfl, rfl⟩
    have hu1_x15 : (htCoefPre.res.toState s).getReg .x15 = 0#64 := rfl
    have hu1_x16 : (htCoefPre.res.toState s).getReg .x16 = 0#64 := rfl
    have ru1 : RegsPreserved [.x10, .x11, .x12, .x13, .x15, .x16, .x21] s (htCoefPre.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (htCoefPre.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize htCoefPre.res.toState s = u1 at hpre hu1_pc hu1_x21 hu1_x13 hu1_A hu1_x15 hu1_x16 ru1 mu1
    have hws1 : Words32At u1 0x4000 (ws.take 1328 ++ []) := by
      rw [List.take_of_length_le (by omega), List.append_nil]
      exact ⟨hws.1, fun j hj => by unfold MachineState.getWord32; rw [mu1]; exact hws.2 j hj⟩
    obtain ⟨u2, st_in, cy_in, ws', hst_in, hcy_in, hsteps_in, hu2_pc, hws'_len, hws2, hval2, hA2, ru2, mu2⟩ :=
      s54_ht_div_inner ws hlen 1327 (by omega) u1 0 [] hu1_pc (by decide)
        ((ru1 .x18 (by decide)).trans hx18) hu1_x13 hu1_x15 hu1_x16 hu1_x21 hu1_A rfl hws1 hws.1
    rw [List.take_of_length_le (by omega), Nat.zero_mul, Nat.zero_add] at hval2 hA2
    rw [wordValue32, Nat.zero_mul, Nat.zero_mul, Nat.add_zero] at hval2
    have hdiv_eq : wordValue32 ws' = wordValue32 ws / P_F := by
      have hdm := Nat.div_add_mod (wordValue32 ws) P_F
      have hpos : 0 < P_F := by decide
      have : wordValue32 ws' * P_F = (wordValue32 ws / P_F) * P_F := by rw [Nat.mul_comm] at hdm; linarith only [hdm, hval2]
      exact Nat.eq_of_mul_eq_mul_right hpos this
    have hu2_x19 : u2.getReg .x19 = BitVec.ofNat 64 (0x6000 + 32 * idx) :=
      (ru2 .x19 (by decide)).trans ((ru1 .x19 (by decide)).trans hx19)
    have hu2_x20 : u2.getReg .x20 = 0x8920#64 :=
      (ru2 .x20 (by decide)).trans ((ru1 .x20 (by decide)).trans hx20)
    have hpost := symRun_safe_sound htCoefPost (CodeAt.sub codeAt_ht_tree 36 5 (by decide)) u2 hu2_pc (by
      simp only [Result.obligsSafe, htCoefPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu2_x19]
      have h16 : BitVec.ofNat 64 (0x6000 + 32 * idx) + 16#64 = BitVec.ofNat 64 (0x6000 + 32 * idx + 16) := bv_ofNat_add_lit _ 16
      have h8  : BitVec.ofNat 64 (0x6000 + 32 * idx) + 8#64  = BitVec.ofNat 64 (0x6000 + 32 * idx + 8)  := bv_ofNat_add_lit _ 8
      rw [h16, h8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hadd32 : BitVec.ofNat 64 (0x6000 + 32 * idx) + 32#64 = BitVec.ofNat 64 (0x6000 + 32 * (idx + 1)) := by
      rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add, show 0x6000 + 32 * idx + 32 = 0x6000 + 32 * (idx + 1) by omega]
    have hu3_pc : (htCoefPost.res.toState u2).pc = if n = 0 then HT 41 else HT 23 := by
      simp only [Result.toState, SymState.toState_pc, htCoefPost.res, E.eval, CmpOp.eval, BinOp.eval,
        hu2_x19, hu2_x20, hadd32, bv_ult_eq]
      by_cases hn0 : n = 0
      · have hidx : idx + 1 = 329 := by omega
        rw [if_pos hn0, hidx]; decide
      · have hlt : (BitVec.ofNat 64 (0x6000 + 32 * (idx + 1))).toNat < (0x8920#64 : Word).toNat := by
          rw [bv_ofNat_toNat_of_lt (by omega)]; have h8 : (0x8920#64 : Word).toNat = 0x8920 := rfl; omega
        rw [if_neg hn0, decide_eq_true hlt]; decide
    have hu3_x19 : (htCoefPost.res.toState u2).getReg .x19 = BitVec.ofNat 64 (0x6000 + 32 * (idx + 1)) := by
      simp only [Result.toState, SymState.toState_getReg, htCoefPost.res, RegFile.get, E.eval, BinOp.eval, hu2_x19, hadd32]
    have h16 : BitVec.ofNat 64 (0x6000 + 32 * idx) + 16#64 = BitVec.ofNat 64 (0x6000 + 32 * idx + 16) := bv_ofNat_add_lit _ 16
    have h8  : BitVec.ofNat 64 (0x6000 + 32 * idx) + 8#64  = BitVec.ofNat 64 (0x6000 + 32 * idx + 8)  := bv_ofNat_add_lit _ 8
    have hu3_nat : NatAt (htCoefPost.res.toState u2) (0x6000 + 32 * idx) (wordValue32 ws % P_F) := by
      refine ⟨Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, htCoefPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu2_x19, h16, h8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]
        exact hA2.1
      · simp only [Result.toState, SymState.toState_getMem, htCoefPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu2_x19, h16, h8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]
        exact hA2.2.1
      · simp only [Result.toState, SymState.toState_getMem, htCoefPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu2_x19, h16, h8, BitVec.add_zero, if_true]
        exact hA2.2.2
    have hu3_mem : MemEqOutside [(0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1))] u2 (htCoefPost.res.toState u2) := fun a ha => by
      have ha' : a.toNat < 0x6000 + 32 * idx ∨ 0x6000 + 32 * (idx + 1) ≤ a.toNat :=
        ha (0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1)) (by simp)
      simp only [Result.toState, SymState.toState_getMem, htCoefPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu2_x19, h16, h8, BitVec.add_zero]
      rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    have ru3 : RegsPreserved [.x19] u2 (htCoefPost.res.toState u2) := SymState.regsPreserved rfl u2 _
    generalize htCoefPost.res.toState u2 = u3 at hpost hu3_pc hu3_x19 hu3_nat hu3_mem ru3
    have hr3 : RegsPreserved ([.x1, .x13, .x14, .x15, .x16, .x19, .x21] ++ s54Mm43Clob) s u3 := fun r hr =>
      (ru3 r (not_mem_sub (by decide) hr)).trans <|
        (ru2 r (not_mem_sub (by decide) hr)).trans <| ru1 r (not_mem_sub (by decide) hr)
    have hm3 : MemEqOutside [(0x4000, 0x54c0), (0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1))] s u3 := fun a ha => by
      have h1 : a.toNat < 0x4000 ∨ 0x54c0 ≤ a.toNat := ha (0x4000, 0x54c0) (by simp)
      have h2 : a.toNat < 0x6000 + 32 * idx ∨ 0x6000 + 32 * (idx + 1) ≤ a.toNat :=
        ha (0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1)) (by simp)
      rw [hu3_mem a (by intro r hr; simp at hr; subst hr; exact h2),
        mu2 a (by intro r hr; simp at hr; subst hr; exact h1), mu1 a]
    cases n with
    | zero =>
      rw [if_pos rfl] at hu3_pc
      refine ⟨u3, _, _, by simp only [htCoefPre.res, htCoefPost.res]; omega, by simp only [htCoefPre.res, htCoefPost.res]; omega, (hpre.trans hsteps_in).trans hpost, hu3_pc, ?_, hr3, hm3⟩
      intro j hj
      obtain rfl : j = 0 := by omega
      simpa [coefsOf] using hu3_nat
    | succ m =>
      rw [if_neg (by omega)] at hu3_pc
      have hws3 : Words32At u3 0x4000 ws' := ⟨hws2.1, fun j hj => by
        unfold MachineState.getWord32
        rw [hu3_mem _ (by intro r hr; simp at hr; subst hr; left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hws2.2 j hj⟩
      obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, hnat_r, hr_r, hm_r⟩ :=
        ih (by omega) (by omega) (idx + 1) u3 ws' (by omega) hu3_pc
          ((hr3 .x18 (by decide)).trans hx18) ((hr3 .x9 (by decide)).trans hx9)
          hu3_x19 ((hr3 .x20 (by decide)).trans hx20) hws'_len hws3
      refine ⟨t, _, _, by simp only [htCoefPre.res, htCoefPost.res]; omega, by simp only [htCoefPre.res, htCoefPost.res]; omega, ((hpre.trans hsteps_in).trans hpost).trans hsteps_r, ht_pc, ?_,
        hr3.trans hr_r (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [coefsOf, Nat.add_zero, List.getD_cons_zero]
          refine hu3_nat.of_memEq (fun k hk => hm_r _ (by
            intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000 + 32 * (idx + 1), 0x6000 + 32 * (idx + 1 + (m + 1)))) with rfl | rfl
            · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
            · left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        | succ j' =>
          have h1 := hnat_r j' (by omega)
          rw [hdiv_eq] at h1
          have ha : 0x6000 + 32 * (idx + (j' + 1)) = 0x6000 + 32 * (idx + 1 + j') := by omega
          rw [ha]; simpa [coefsOf] using h1
      · intro a ha
        have ha1 : a.toNat < 0x4000 ∨ 0x54c0 ≤ a.toNat := ha (0x4000, 0x54c0) (by simp)
        have ha2 : a.toNat < 0x6000 + 32 * idx ∨ 0x6000 + 32 * (idx + (m + 2)) ≤ a.toNat :=
          ha (0x6000 + 32 * idx, 0x6000 + 32 * (idx + (m + 2))) (by simp)
        rw [hm_r a (by intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000 + 32 * (idx + 1), 0x6000 + 32 * (idx + 1 + (m + 1)))) with rfl | rfl; exact ha1; omega),
          hm3 a (by intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1))) with rfl | rfl; exact ha1; omega)]

theorem s54_ht_coefs_safe (s : MachineState) (ws : List Nat)
    (hpc : s.pc = HT 20) (hx2 : s.getReg .x2 = 0xfffd30#64) (hx3 : s.getReg .x3 = 0x1000#64)
    (hx18 : s.getReg .x18 = 0x4000#64) (hx9 : s.getReg .x9 = 0x54c0#64)
    (hlen : ws.length = 1328) (hws : Words32At s 0x4000 ws) :
    ∃ t steps cyc, steps ≤ 22800000 ∧ cyc ≤ 35000000 ∧
      SafeSteps s54KgImage s steps cyc t ∧
      t.pc = HT 41 ∧ t.getReg .x2 = 0xfffd30#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      (∀ i < 329, NatAt t (0x6000 + 32 * i) ((coefsOf 329 (wordValue32 ws)).getD i 0)) ∧
      MemEqOutside [(0x4000, 0x54c0), (0x6000, 0x8920)] s t := by
  have hinit := symRun_safe_sound htCoefInit (CodeAt.sub codeAt_ht_tree 20 3 (by decide)) s hpc trivial
  have hu0_pc : (htCoefInit.res.toState s).pc = HT 23 := rfl
  have hu0_x19 : (htCoefInit.res.toState s).getReg .x19 = BitVec.ofNat 64 (0x6000 + 32 * 0) := rfl
  have hu0_x20 : (htCoefInit.res.toState s).getReg .x20 = 0x8920#64 := rfl
  have ru0 : RegsPreserved [.x19, .x20] s (htCoefInit.res.toState s) := SymState.regsPreserved rfl s _
  have mu0 : ∀ a, (htCoefInit.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize htCoefInit.res.toState s = u0 at hinit hu0_pc hu0_x19 hu0_x20 ru0 mu0
  have hws0 : Words32At u0 0x4000 ws := ⟨hws.1, fun j hj => by unfold MachineState.getWord32; rw [mu0]; exact hws.2 j hj⟩
  obtain ⟨t, st, cy, hst, hcy, hsteps, ht_pc, hnat, hrt, hmt⟩ :=
    s54_ht_coefs_loop 329 (by decide) le_rfl 0 u0 ws rfl hu0_pc
      ((ru0 .x18 (by decide)).trans hx18) ((ru0 .x9 (by decide)).trans hx9) hu0_x19 hu0_x20 hlen hws0
  refine ⟨t, _, _, by simp only [htCoefInit.res]; omega, by simp only [htCoefInit.res]; omega, hinit.trans hsteps, ht_pc,
    (hrt .x2 (by decide)).trans ((ru0 .x2 (by decide)).trans hx2),
    (hrt .x3 (by decide)).trans ((ru0 .x3 (by decide)).trans hx3),
    fun i hi => by simpa using hnat i hi,
    fun a ha => (hmt a ha).trans (mu0 a)⟩

/-! ### 3. `s54_ht_ntt_safe` (`CODE_ht_tree` `41..193`, `0x1484 -> 0x16e8`) -/

private theorem reverseIndex_lt : ∀ k n, reverseIndex k n < 2 ^ k
  | 0, _ => by simp [reverseIndex]
  | k + 1, n => by
    rw [reverseIndex, pow_succ']
    have := reverseIndex_lt k (n / 2)
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with hm | hm <;> rw [hm] <;> omega

private theorem reverseIndex_9_invol : ∀ n < 512, reverseIndex 9 (reverseIndex 9 n) = n := by decide

private theorem htRoot3_lt_2_128 : htRoot 3 < 2 ^ 128 := by decide
private theorem htRoot3_lt_P : htRoot 3 < P_F := by decide

private theorem htRoot3_pow512 : (htRoot 3 : ZMod P) ^ 512 = 1 := by
  have h := root_order 3
  change orderOf (htRoot 3 : ZMod P) = 512 at h
  rw [← h]; exact pow_orderOf_eq_one _

private theorem htRoot3_pow256 : (htRoot 3 : ZMod P) ^ 256 = -1 := by
  have h512 := htRoot3_pow512
  have hsq : ((htRoot 3 : ZMod P) ^ 256) ^ 2 = 1 := by rw [← pow_mul]; exact h512
  have hne : (htRoot 3 : ZMod P) ^ 256 ≠ 1 := by
    intro h1
    have hord := root_order 3
    change orderOf (htRoot 3 : ZMod P) = 512 at hord
    have hdvd : 512 ∣ 256 := hord ▸ orderOf_dvd_of_pow_eq_one h1
    omega
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd h1 hne
  · exact hm1

private theorem zmod_sub_eq_mod {a b : Nat} (_ha : a < P_F) (hb : b < P_F) :
    (((a + P_F - b) % P_F : Nat) : ZMod P) = (a : ZMod P) - (b : ZMod P) := by
  have h1 : (((a + P_F - b) % P_F : Nat) : ZMod P) = ((a + P_F - b : Nat) : ZMod P) := by
    exact ZMod.natCast_mod _ P
  rw [h1]
  have h2 : a + P_F - b + b = a + P_F := by omega
  have h3 := congrArg (Nat.cast (R := ZMod P)) h2
  simp only [Nat.cast_add, show (P_F : ZMod P) = 0 from ZMod.natCast_self P, add_zero] at h3
  exact eq_sub_of_add_eq h3

private theorem zmod_mul_eq_mod (a b : Nat) :
    (((a * b) % P_F : Nat) : ZMod P) = (a : ZMod P) * (b : ZMod P) := by
  rw [show (((a * b) % P_F : Nat) : ZMod P) = ((a * b : Nat) : ZMod P) from ZMod.natCast_mod _ P, Nat.cast_mul]

private theorem zmod_add_eq_mod (a b : Nat) :
    (((a + b) % P_F : Nat) : ZMod P) = (a : ZMod P) + (b : ZMod P) := by
  rw [show (((a + b) % P_F : Nat) : ZMod P) = ((a + b : Nat) : ZMod P) from ZMod.natCast_mod _ P, Nat.cast_add]

private theorem polyAt_lt (x : Nat) (cs : List Nat) : polyAt x cs < P_F := by
  cases cs with
  | nil => exact (by decide : 0 < P_F)
  | cons c cs => exact Nat.mod_lt _ (by decide : 0 < P_F)

private theorem polyAt_cast (x : Nat) (cs : List Nat) :
    (polyAt x cs : ZMod P) = ∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ZMod P) * (x : ZMod P) ^ k := by
  induction cs with
  | nil => simp [polyAt]
  | cons c cs ih =>
    simp only [polyAt, List.length_cons]
    rw [show (((c + x * polyAt x cs) % P_F : Nat) : ZMod P) = ((c + x * polyAt x cs : Nat) : ZMod P) from ZMod.natCast_mod _ P,
      Nat.cast_add, Nat.cast_mul, ih, Finset.sum_range_succ', Finset.mul_sum]
    simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']; ring

private theorem dit_eq_polyAt (co : List Nat) (hlen : co.length = 329) (c j : Nat) (hj : j < 512) :
    let a : Nat → ZMod P := fun k => if k < 329 then (co.getD k 0 : ZMod P) * ((2 : ZMod P) ^ c) ^ k else 0
    (dit 9 (htRoot 3 : ZMod P) a j).val = polyAt (2 ^ c * htRoot 3 ^ j % P_F) co := by
  intro a
  have hdit := dit_eq_transform 9 (htRoot 3 : ZMod P) (by decide) htRoot3_pow512 htRoot3_pow256 a ⟨j, hj⟩
  have hcast : (polyAt (2 ^ c * htRoot 3 ^ j % P_F) co : ZMod P) = dit 9 (htRoot 3 : ZMod P) a j := by
    rw [polyAt_cast, hlen, hdit]
    rw [Fin.sum_univ_eq_sum_range (f := fun k => (htRoot 3 : ZMod P) ^ (j * k) * a k)]
    have hsplit : ∑ k ∈ Finset.range 512, (htRoot 3 : ZMod P) ^ (j * k) * a k =
        ∑ k ∈ Finset.range 329, (htRoot 3 : ZMod P) ^ (j * k) * a k := by
      have hsub : Finset.range 329 ⊆ Finset.range 512 := Finset.range_mono (by decide)
      rw [← Finset.sum_subset hsub]
      intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      simp [a, Nat.not_lt.mpr hk]
    rw [show (2 ^ 9 : Nat) = 512 from rfl, hsplit]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < 329 := Finset.mem_range.mp hk
    simp only [a, hk', ↓reduceIte]
    have hpt : ((2 ^ c * htRoot 3 ^ j % P_F : Nat) : ZMod P) = (2 : ZMod P) ^ c * (htRoot 3 : ZMod P) ^ j := by
      rw [show (((2 ^ c * htRoot 3 ^ j % P_F : Nat) : ZMod P)) = ((2 ^ c * htRoot 3 ^ j : Nat) : ZMod P) from ZMod.natCast_mod _ P]
      push_cast; rfl
    rw [hpt, mul_pow, ← pow_mul]
    ring
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (show polyAt _ _ < P from polyAt_lt _ _)]

shrincs_block nttInit    := symRun {} ((CODE_ht_tree.drop 41).take 5) (HT 41) 8
shrincs_block nttZInit   := symRun {} ((CODE_ht_tree.drop 46).take 2) (HT 46) 4
shrincs_block nttZStep   := symRun {} ((CODE_ht_tree.drop 48).take 5) (HT 48) 8
shrincs_block nttRevInit := symRun {} ((CODE_ht_tree.drop 53).take 5) (HT 53) 8
shrincs_block nttBrInit  := symRun {} ((CODE_ht_tree.drop 58).take 3) (HT 58) 6
shrincs_block nttBrStep  := symRun {} ((CODE_ht_tree.drop 61).take 6) (HT 61) 10
shrincs_block nttRevCopy := symRun {} ((CODE_ht_tree.drop 67).take 13) (HT 67) 18
shrincs_block nttRevMid  := symRun {} ((CODE_ht_tree.drop 81).take 11) (HT 81) 16
shrincs_block nttRevEnd  := symRun {} ((CODE_ht_tree.drop 93).take 5) (HT 93) 8
shrincs_block nttDitInit := symRun {} ((CODE_ht_tree.drop 98).take 2) (HT 98) 4
shrincs_block nttRootLd  := symRun {} ((CODE_ht_tree.drop 100).take 7) (HT 100) 10
shrincs_block nttSqPre   := symRun {} ((CODE_ht_tree.drop 107).take 3) (HT 107) 6
shrincs_block nttSqPost  := symRun {} ((CODE_ht_tree.drop 111).take 2) (HT 111) 4
shrincs_block nttStPre   := symRun {} ((CODE_ht_tree.drop 113).take 9) (HT 113) 14
shrincs_block nttJInit   := symRun {} ((CODE_ht_tree.drop 122).take 2) (HT 122) 4
shrincs_block nttKPre    := symRun {} ((CODE_ht_tree.drop 124).take 10) (HT 124) 14
shrincs_block nttKMid1a  := symRun {} ((CODE_ht_tree.drop 135).take 3) (HT 135) 6
shrincs_block nttKMid1b  := symRun {} ((CODE_ht_tree.drop 138).take 6) (HT 138) 10
shrincs_block nttKMid2a  := symRun {} ((CODE_ht_tree.drop 145).take 3) (HT 145) 6
shrincs_block nttKMid2b  := symRun {} ((CODE_ht_tree.drop 148).take 6) (HT 148) 10
shrincs_block nttKPost   := symRun {} ((CODE_ht_tree.drop 155).take 6) (HT 155) 10
shrincs_block nttTwPre   := symRun {} ((CODE_ht_tree.drop 161).take 6) (HT 161) 10
shrincs_block nttTwPost  := symRun {} ((CODE_ht_tree.drop 168).take 5) (HT 168) 8
shrincs_block nttStPost  := symRun {} ((CODE_ht_tree.drop 173).take 5) (HT 173) 8
shrincs_block nttOutInit := symRun {} ((CODE_ht_tree.drop 178).take 4) (HT 178) 6
shrincs_block nttOutChk  := symRun {} ((CODE_ht_tree.drop 182).take 1) (HT 182) 3
shrincs_block nttOutBody := symRun {} ((CODE_ht_tree.drop 183).take 9) (HT 183) 14
shrincs_block nttCosNext := symRun {} ((CODE_ht_tree.drop 192).take 2) (HT 192) 4

private theorem s54_ntt_zero_loop (n : Nat) :
    ∀ (idx : Nat) (s : MachineState),
      idx + n = 512 → n > 0 → s.pc = HT 48 →
      s.getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * idx) → s.getReg .x6 = 0xd000#64 →
      ∃ t, SafeSteps s54KgImage s (5 * n) (5 * n) t ∧
        t.pc = HT 53 ∧
        (∀ j, idx ≤ j → j < 512 → NatAt t (0x9000 + 32 * j) 0) ∧
        RegsPreserved [.x5] s t ∧
        MemEqOutside [(0x9000 + 32 * idx, 0xd000)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro idx s hsum _ hpc hx5 hx6
    have hst := symRun_safe_sound nttZStep (CodeAt.sub codeAt_ht_tree 48 5 (by decide)) s hpc (by
      simp only [Result.obligsSafe, nttZStep.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5,
        bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hadd : BitVec.ofNat 64 (0x9000 + 32 * idx) + 32#64 = BitVec.ofNat 64 (0x9000 + 32 * (idx + 1)) := by
      rw [bv_add32, show 0x9000 + 32 * idx + 32 = 0x9000 + 32 * (idx + 1) by omega]
    have hu_pc : (nttZStep.res.toState s).pc = if n = 0 then HT 53 else HT 48 := by
      simp only [Result.toState, SymState.toState_pc, nttZStep.res, E.eval, CmpOp.eval, BinOp.eval, hx5, hx6, hadd,
        bv_ult_eq, bv_ofNat_toNat_of_lt (show 0x9000 + 32 * (idx + 1) < 2 ^ 64 by omega),
        show (0xd000#64 : Word).toNat = 0xd000 from rfl]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, decide_eq_false (by omega)]; decide
      · rw [if_neg hn0, decide_eq_true (by omega)]; decide
    have hu_x5 : (nttZStep.res.toState s).getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * (idx + 1)) := by
      simp only [Result.toState, SymState.toState_getReg, nttZStep.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd]
    have hu_nat : NatAt (nttZStep.res.toState s) (0x9000 + 32 * idx) 0 := by
      refine ⟨by decide, ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttZStep.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx5,
          bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]
      · simp only [Result.toState, SymState.toState_getMem, nttZStep.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx5,
          bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; rfl
      · simp only [Result.toState, SymState.toState_getMem, nttZStep.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx5,
          bv_add16, bv_add8, BitVec.add_zero, if_true]; rfl
    have hu_mem : MemEqOutside [(0x9000 + 32 * idx, 0x9000 + 32 * (idx + 1))] s (nttZStep.res.toState s) := fun a ha => by
      have ha' : a.toNat < 0x9000 + 32 * idx ∨ 0x9000 + 32 * (idx + 1) ≤ a.toNat :=
        ha (0x9000 + 32 * idx, 0x9000 + 32 * (idx + 1)) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttZStep.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hx5,
        bv_add16, bv_add8, BitVec.add_zero]
      rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    have ru : RegsPreserved [.x5] s (nttZStep.res.toState s) := SymState.regsPreserved rfl s _
    generalize nttZStep.res.toState s = u at hst hu_pc hu_x5 hu_nat hu_mem ru
    cases n with
    | zero =>
      rw [if_pos rfl] at hu_pc
      refine ⟨u, SafeSteps.of_eq hst (by simp only [nttZStep.res]) (by simp only [nttZStep.res]), hu_pc,
        (fun j hj1 hj2 => by obtain rfl : j = idx := (by omega); exact hu_nat),
        ru, fun a ha => hu_mem a (by
          intro r hr; simp at hr; subst hr
          have := ha (0x9000 + 32 * idx, 0xd000) (by simp); omega)⟩
    | succ m =>
      rw [if_neg (by omega)] at hu_pc
      obtain ⟨t, hrt, htpc, hnat_r, hr_r, hm_r⟩ :=
        ih (idx + 1) u (by omega) (by omega) hu_pc hu_x5 ((ru .x6 (by decide)).trans hx6)
      refine ⟨t, SafeSteps.of_eq (hst.trans hrt) (by simp only [nttZStep.res]; omega) (by simp only [nttZStep.res]; omega), htpc, ?_,
        ru.trans hr_r (fun _ h => h) (fun _ h => h), fun a ha => by
          have ha' : a.toNat < 0x9000 + 32 * idx ∨ 0xd000 ≤ a.toNat :=
            ha (0x9000 + 32 * idx, 0xd000) (by simp)
          exact (hm_r a (by intro r hr; simp at hr; subst hr; omega)).trans
            (hu_mem a (by intro r hr; simp at hr; subst hr; omega))⟩
      intro j hj1 hj2
      by_cases hjeq : j = idx
      · subst hjeq
        exact hu_nat.of_memEq (fun k hk => hm_r _ (by
          intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
      · exact hnat_r j (by omega) hj2

private theorem s54_ntt_br_loop (k : Nat) (hk : k ≤ 9) :
    ∀ (n acc : Nat) (s : MachineState),
      k > 0 → n < 2 ^ k → acc < 2 ^ (9 - k) → s.pc = HT 61 →
      s.getReg .x5 = BitVec.ofNat 64 n → s.getReg .x7 = BitVec.ofNat 64 acc →
      s.getReg .x28 = BitVec.ofNat 64 k →
      ∃ t, SafeSteps s54KgImage s (6 * k) (6 * k) t ∧
        t.pc = HT 67 ∧ t.getReg .x7 = BitVec.ofNat 64 (acc * 2 ^ k + reverseIndex k n) ∧
        RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k ih =>
    intro n acc s _ hn hacc hpc hx5 hx7 hx28
    have h2k_le : 2 ^ k ≤ 512 := by have : 2 ^ k ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega); exact this
    have h29k_le : 2 ^ (9 - (k + 1)) ≤ 512 := by have : 2 ^ (9 - (k + 1)) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega); exact this
    have hst := symRun_safe_sound nttBrStep (CodeAt.sub codeAt_ht_tree 61 6 (by decide)) s hpc trivial
    have hsh : ((BitVec.ofNat 64 acc <<< 1) ||| (BitVec.ofNat 64 n &&& 1#64)) = BitVec.ofNat 64 (2 * acc + n % 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_and,
        bv_ofNat_toNat_of_lt (show acc < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show n < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 2 * acc + n % 2 < 2 ^ 64 by omega),
        show (1#64 : Word).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
      have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hm with hm | hm <;> rw [hm]
      · simp [Nat.or_zero]; omega
      · have hlor := nat_lor_eq_add_of_shift (a := 1) (b := acc) (k := 1) (by decide)
        rw [Nat.shiftLeft_eq, Nat.or_comm] at hlor
        rw [hlor]; omega
    have hsr : (BitVec.ofNat 64 n >>> 1) = BitVec.ofNat 64 (n / 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, pow_one]
    have hsub : BitVec.ofNat 64 (k + 1) + 18446744073709551615#64 = BitVec.ofNat 64 k := bv_sub1 k
    have hu_pc : (nttBrStep.res.toState s).pc = if k = 0 then HT 67 else HT 61 := by
      simp only [Result.toState, SymState.toState_pc, nttBrStep.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hsub]
      by_cases hk0 : k = 0
      · subst hk0; rw [if_pos rfl]; decide
      · rw [if_neg hk0]
        have hne : (BitVec.ofNat 64 k != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        rw [hne]; decide
    have hu_x5 : (nttBrStep.res.toState s).getReg .x5 = BitVec.ofNat 64 (n / 2) := by
      simp only [Result.toState, SymState.toState_getReg, nttBrStep.res, RegFile.get, E.eval, BinOp.eval, hx5, show (1#64 : Word).toNat % 64 = 1 from rfl, hsr]
    have hu_x7 : (nttBrStep.res.toState s).getReg .x7 = BitVec.ofNat 64 (2 * acc + n % 2) := by
      simp only [Result.toState, SymState.toState_getReg, nttBrStep.res, RegFile.get, E.eval, BinOp.eval, hx5, hx7, show (1#64 : Word).toNat % 64 = 1 from rfl, hsh]
    have hu_x28 : (nttBrStep.res.toState s).getReg .x28 = BitVec.ofNat 64 k := by
      simp only [Result.toState, SymState.toState_getReg, nttBrStep.res, RegFile.get, E.eval, BinOp.eval, hx28, hsub]
    have ru : RegsPreserved [.x5, .x6, .x7, .x28] s (nttBrStep.res.toState s) := SymState.regsPreserved rfl s _
    have mu : ∀ a, (nttBrStep.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttBrStep.res.toState s = u at hst hu_pc hu_x5 hu_x7 hu_x28 ru mu
    cases k with
    | zero =>
      rw [if_pos rfl] at hu_pc
      refine ⟨u, SafeSteps.of_eq hst rfl rfl, hu_pc, ?_, ru, mu⟩
      rw [hu_x7]; congr 1; simp [reverseIndex]; omega
    | succ m =>
      rw [if_neg (by omega)] at hu_pc
      have hacc' : 2 * acc + n % 2 < 2 ^ (9 - (m + 1)) := by
        rw [show 9 - (m + 1) = (9 - (m + 1 + 1)) + 1 by omega, pow_succ']; omega
      obtain ⟨t, hrt, htpc, htx7, hr_r, hm_r⟩ :=
        ih (by omega) (n / 2) (2 * acc + n % 2) u (by omega) (by rw [pow_succ'] at hn; omega) hacc' hu_pc hu_x5 hu_x7 hu_x28
      refine ⟨t, SafeSteps.of_eq (hst.trans hrt) (by simp only [nttBrStep.res]; omega) (by simp only [nttBrStep.res]; omega), htpc, ?_,
        ru.trans hr_r (fun _ h => h) (fun _ h => h), fun a => (hm_r a).trans (mu a)⟩
      rw [htx7]; congr 1
      conv_rhs => rw [reverseIndex]
      rw [pow_succ']; ring

private theorem s54_ntt_rev_loop (co : List Nat) (c : Nat) (n : Nat) :
    ∀ (idx : Nat) (s : MachineState),
      idx + n = 329 → n > 0 → s.pc = HT 58 →
      s.getReg .x2 = 0xfffd30#64 → s.getReg .x18 = 0x6000#64 →
      s.getReg .x19 = 0x9000#64 → s.getReg .x21 = BitVec.ofNat 64 idx →
      s.getReg .x22 = 329#64 →
      NatRegs s .x23 .x24 .x25 (2 ^ idx % P_F) →
      (∀ i < 329, NatAt s (0x6000 + 32 * i)
        (if i < idx then (co.getD i 0 * (2 ^ (c + 1)) ^ i) % P_F else (co.getD i 0 * (2 ^ c) ^ i) % P_F)) →
      (∀ j < 512, NatAt s (0x9000 + 32 * j)
        (if reverseIndex 9 j < idx then (co.getD (reverseIndex 9 j) 0 * (2 ^ c) ^ (reverseIndex 9 j)) % P_F else 0)) →
      ∃ t steps cyc, steps ≤ 420 * n ∧ cyc ≤ 560 * n ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 98 ∧
        (∀ i < 329, NatAt t (0x6000 + 32 * i) ((co.getD i 0 * (2 ^ (c + 1)) ^ i) % P_F)) ∧
        (∀ j < 512, NatAt t (0x9000 + 32 * j)
          (if reverseIndex 9 j < 329 then (co.getD (reverseIndex 9 j) 0 * (2 ^ c) ^ (reverseIndex 9 j)) % P_F else 0)) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x23, .x24, .x25, .x28] ++ s54Mm129Clob ++ s54AmClob) s t ∧
        MemEqOutside [(0x6000, 0x8920), (0x9000, 0xd000), (0xfffd00, 0xfffd30)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro idx s hsum _ hpc hx2 hx18 hx19 hx21 hx22 hpow hco hA
    -- 58..60
    have hbr0 := symRun_safe_sound nttBrInit (CodeAt.sub codeAt_ht_tree 58 3 (by decide)) s hpc trivial
    have hu1_pc : (nttBrInit.res.toState s).pc = HT 61 := rfl
    have hu1_x5 : (nttBrInit.res.toState s).getReg .x5 = BitVec.ofNat 64 idx := by
      simp only [Result.toState, SymState.toState_getReg, nttBrInit.res, RegFile.get, E.eval, BinOp.eval, hx21, BitVec.add_zero]
    have hu1_x7 : (nttBrInit.res.toState s).getReg .x7 = BitVec.ofNat 64 0 := rfl
    have hu1_x28 : (nttBrInit.res.toState s).getReg .x28 = BitVec.ofNat 64 9 := rfl
    have ru1 : RegsPreserved [.x5, .x7, .x28] s (nttBrInit.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttBrInit.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttBrInit.res.toState s = u1 at hbr0 hu1_pc hu1_x5 hu1_x7 hu1_x28 ru1 mu1
    -- 61..66
    obtain ⟨u2, hbr, hu2_pc, hu2_x7, ru2, mu2⟩ :=
      s54_ntt_br_loop 9 le_rfl idx 0 u1 (by decide) (by omega) (by decide) hu1_pc hu1_x5 hu1_x7 hu1_x28
    simp only [Nat.zero_mul, Nat.zero_add] at hu2_x7
    set rev := reverseIndex 9 idx
    have hrev_lt : rev < 512 := reverseIndex_lt 9 idx
    have hu2_x18 : u2.getReg .x18 = 0x6000#64 := (ru2 .x18 (by decide)).trans ((ru1 .x18 (by decide)).trans hx18)
    have hu2_x19 : u2.getReg .x19 = 0x9000#64 := (ru2 .x19 (by decide)).trans ((ru1 .x19 (by decide)).trans hx19)
    have hu2_x21 : u2.getReg .x21 = BitVec.ofNat 64 idx := (ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans hx21)
    have hco_idx : NatAt u2 (0x6000 + 32 * idx) ((co.getD idx 0 * (2 ^ c) ^ idx) % P_F) := by
      have h0 := hco idx (by omega)
      rw [if_neg (by omega)] at h0
      exact h0.of_memEq (fun k _ => (mu2 _).trans (mu1 _))
    have hsh_idx : 0x6000#64 + (BitVec.ofNat 64 idx <<< 5) = BitVec.ofNat 64 (0x6000 + 32 * idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show idx < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 0x6000 + 32 * idx < 2 ^ 64 by omega),
        show (0x6000#64 : Word).toNat = 0x6000 from rfl, Nat.shiftLeft_eq]; omega
    have hsh_rev : 0x9000#64 + (BitVec.ofNat 64 rev <<< 5) = BitVec.ofNat 64 (0x9000 + 32 * rev) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (show rev < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 0x9000 + 32 * rev < 2 ^ 64 by omega),
        show (0x9000#64 : Word).toNat = 0x9000 from rfl, Nat.shiftLeft_eq]; omega
    -- 67..79
    have hcp := symRun_safe_sound nttRevCopy (CodeAt.sub codeAt_ht_tree 67 13 (by decide)) u2 hu2_pc (by
      simp only [Result.obligsSafe, nttRevCopy.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        hu2_x18, hu2_x19, hu2_x21, hu2_x7, show (5#64 : Word).toNat % 64 = 5 from rfl,
        hsh_idx, hsh_rev, bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega),
        ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hu3_pc : (nttRevCopy.res.toState u2).pc = HT 80 := rfl
    have hu3_A : NatRegs (nttRevCopy.res.toState u2) .x10 .x11 .x12 ((co.getD idx 0 * (2 ^ c) ^ idx) % P_F) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getReg, nttRevCopy.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu2_x18, hu2_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, BitVec.add_zero]; exact hco_idx.2.1
      · simp only [Result.toState, SymState.toState_getReg, nttRevCopy.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu2_x18, hu2_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add8]; exact hco_idx.2.2.1
      · simp only [Result.toState, SymState.toState_getReg, nttRevCopy.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu2_x18, hu2_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add16]; exact hco_idx.2.2.2
    have hu3_B : NatRegs (nttRevCopy.res.toState u2) .x14 .x15 .x16 (2 ^ idx % P_F) := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getReg, nttRevCopy.res, RegFile.get, E.eval, BinOp.eval,
          BitVec.add_zero]; exact (ru2 .x23 (by decide)).trans ((ru1 .x23 (by decide)).trans hpow.1)
      · simp only [Result.toState, SymState.toState_getReg, nttRevCopy.res, RegFile.get, E.eval, BinOp.eval,
          BitVec.add_zero]; exact (ru2 .x24 (by decide)).trans ((ru1 .x24 (by decide)).trans hpow.2.1)
      · simp only [Result.toState, SymState.toState_getReg, nttRevCopy.res, RegFile.get, E.eval, BinOp.eval,
          BitVec.add_zero]; exact (ru2 .x25 (by decide)).trans ((ru1 .x25 (by decide)).trans hpow.2.2)
    have hu3_rev : NatAt (nttRevCopy.res.toState u2) (0x9000 + 32 * rev) ((co.getD idx 0 * (2 ^ c) ^ idx) % P_F) := by
      refine ⟨Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttRevCopy.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
          hu2_x18, hu2_x19, hu2_x21, hu2_x7, show (5#64 : Word).toNat % 64 = 5 from rfl,
          hsh_idx, hsh_rev, bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hco_idx.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttRevCopy.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
          hu2_x18, hu2_x19, hu2_x21, hu2_x7, show (5#64 : Word).toNat % 64 = 5 from rfl,
          hsh_idx, hsh_rev, bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hco_idx.2.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttRevCopy.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
          hu2_x18, hu2_x19, hu2_x21, hu2_x7, show (5#64 : Word).toNat % 64 = 5 from rfl,
          hsh_idx, hsh_rev, bv_add16, bv_add8, BitVec.add_zero, if_true]; exact hco_idx.2.2.2
    have hu3_mem : MemEqOutside [(0x9000 + 32 * rev, 0x9000 + 32 * (rev + 1))] u2 (nttRevCopy.res.toState u2) := fun a ha => by
      have ha' : a.toNat < 0x9000 + 32 * rev ∨ 0x9000 + 32 * (rev + 1) ≤ a.toNat :=
        ha (0x9000 + 32 * rev, 0x9000 + 32 * (rev + 1)) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttRevCopy.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
        hu2_x19, hu2_x7, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_rev, bv_add16, bv_add8, BitVec.add_zero]
      rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    have ru3 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x14, .x15, .x16] u2 (nttRevCopy.res.toState u2) := SymState.regsPreserved rfl u2 _
    generalize nttRevCopy.res.toState u2 = u3 at hcp hu3_pc hu3_A hu3_B hu3_rev hu3_mem ru3
    -- 80: call mulmod129
    obtain ⟨u4, hcall1, hu4_pc, _, hu4_ra, ru4, mu4⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 80 1 (by decide))
      (tgt := S54_PC_mulmod129) (off := BitVec.ofInt 21 (-744)) rfl (by decide) u3 hu3_pc
    have hu4_x2 : u4.getReg .x2 = 0xfffd30#64 :=
      (ru4 .x2 (by decide)).trans ((ru3 .x2 (by decide)).trans ((ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)))
    obtain ⟨u5, km1, cym1, hkm1, hcym1, hmul1, hu5_pc, hu5_A, ru5, mu5⟩ :=
      s54_mulmod129_safe u4 hu4_pc 0xfffd30 _ _ hu4_x2 (by decide) (by decide) (by decide)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        ⟨(ru4 .x10 (by decide)).trans hu3_A.1, (ru4 .x11 (by decide)).trans hu3_A.2.1, (ru4 .x12 (by decide)).trans hu3_A.2.2⟩
        ⟨(ru4 .x14 (by decide)).trans hu3_B.1, (ru4 .x15 (by decide)).trans hu3_B.2.1, (ru4 .x16 (by decide)).trans hu3_B.2.2⟩
    have hu5_pc' : u5.pc = HT 81 := by rw [hu5_pc, hu4_ra]; decide
    have hmul_eq : ((co.getD idx 0 * (2 ^ c) ^ idx) % P_F * (2 ^ idx % P_F)) % P_F =
        (co.getD idx 0 * (2 ^ (c + 1)) ^ idx) % P_F := by
      rw [Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc, ← mul_pow, pow_succ]
    rw [hmul_eq] at hu5_A
    have hu5_x18 : u5.getReg .x18 = 0x6000#64 := (ru5 .x18 (by decide)).trans ((ru4 .x18 (by decide)).trans ((ru3 .x18 (by decide)).trans hu2_x18))
    have hu5_x21 : u5.getReg .x21 = BitVec.ofNat 64 idx := (ru5 .x21 (by decide)).trans ((ru4 .x21 (by decide)).trans ((ru3 .x21 (by decide)).trans hu2_x21))
    -- 81..91
    have hmid := symRun_safe_sound nttRevMid (CodeAt.sub codeAt_ht_tree 81 11 (by decide)) u5 hu5_pc' (by
      simp only [Result.obligsSafe, nttRevMid.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        hu5_x18, hu5_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hu6_pc : (nttRevMid.res.toState u5).pc = HT 92 := rfl
    have hu5_pow : NatRegs u5 .x23 .x24 .x25 (2 ^ idx % P_F) :=
      ⟨(ru5 .x23 (by decide)).trans ((ru4 .x23 (by decide)).trans ((ru3 .x23 (by decide)).trans ((ru2 .x23 (by decide)).trans ((ru1 .x23 (by decide)).trans hpow.1)))),
       (ru5 .x24 (by decide)).trans ((ru4 .x24 (by decide)).trans ((ru3 .x24 (by decide)).trans ((ru2 .x24 (by decide)).trans ((ru1 .x24 (by decide)).trans hpow.2.1)))),
       (ru5 .x25 (by decide)).trans ((ru4 .x25 (by decide)).trans ((ru3 .x25 (by decide)).trans ((ru2 .x25 (by decide)).trans ((ru1 .x25 (by decide)).trans hpow.2.2))))⟩
    have hu6_A : NatRegs (nttRevMid.res.toState u5) .x10 .x11 .x12 (2 ^ idx % P_F) :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttRevMid.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu5_pow.1,
       by simp only [Result.toState, SymState.toState_getReg, nttRevMid.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu5_pow.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttRevMid.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu5_pow.2.2⟩
    have hu6_B : NatRegs (nttRevMid.res.toState u5) .x14 .x15 .x16 (2 ^ idx % P_F) :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttRevMid.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu5_pow.1,
       by simp only [Result.toState, SymState.toState_getReg, nttRevMid.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu5_pow.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttRevMid.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu5_pow.2.2⟩
    have hu6_co : NatAt (nttRevMid.res.toState u5) (0x6000 + 32 * idx) ((co.getD idx 0 * (2 ^ (c + 1)) ^ idx) % P_F) := by
      refine ⟨Nat.mod_lt _ (by decide), ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttRevMid.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
          hu5_x18, hu5_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hu5_A.1
      · simp only [Result.toState, SymState.toState_getMem, nttRevMid.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
          hu5_x18, hu5_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hu5_A.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttRevMid.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
          hu5_x18, hu5_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add16, bv_add8, BitVec.add_zero, if_true]; exact hu5_A.2.2
    have hu6_mem : MemEqOutside [(0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1))] u5 (nttRevMid.res.toState u5) := fun a ha => by
      have ha' : a.toNat < 0x6000 + 32 * idx ∨ 0x6000 + 32 * (idx + 1) ≤ a.toNat :=
        ha (0x6000 + 32 * idx, 0x6000 + 32 * (idx + 1)) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttRevMid.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval,
        hu5_x18, hu5_x21, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_idx, bv_add16, bv_add8, BitVec.add_zero]
      rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    have ru6 : RegsPreserved [.x5, .x10, .x11, .x12, .x14, .x15, .x16] u5 (nttRevMid.res.toState u5) := SymState.regsPreserved rfl u5 _
    generalize nttRevMid.res.toState u5 = u6 at hmid hu6_pc hu6_A hu6_B hu6_co hu6_mem ru6
    -- 92: call addmod129
    obtain ⟨u7, hcall2, hu7_pc, _, hu7_ra, ru7, mu7⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 92 1 (by decide))
      (tgt := S54_PC_addmod129) (off := BitVec.ofInt 21 (-584)) rfl (by decide) u6 hu6_pc
    obtain ⟨u8, ka, cya, hka, hcya, hadd, hu8_pc, hu8_A, ru8, mu8⟩ :=
      s54_addmod129_safe u7 hu7_pc _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        ⟨(ru7 .x10 (by decide)).trans hu6_A.1, (ru7 .x11 (by decide)).trans hu6_A.2.1, (ru7 .x12 (by decide)).trans hu6_A.2.2⟩
        ⟨(ru7 .x14 (by decide)).trans hu6_B.1, (ru7 .x15 (by decide)).trans hu6_B.2.1, (ru7 .x16 (by decide)).trans hu6_B.2.2⟩
    have hu8_pc' : u8.pc = HT 93 := by rw [hu8_pc, hu7_ra]; decide
    have hpow_eq : (2 ^ idx % P_F + 2 ^ idx % P_F) % P_F = 2 ^ (idx + 1) % P_F := by
      rw [Nat.add_mod_mod, Nat.mod_add_mod, pow_succ']; congr 1; omega
    rw [hpow_eq] at hu8_A
    have hu8_x21 : u8.getReg .x21 = BitVec.ofNat 64 idx :=
      (ru8 .x21 (by decide)).trans ((ru7 .x21 (by decide)).trans ((ru6 .x21 (by decide)).trans hu5_x21))
    have hu8_x22 : u8.getReg .x22 = 329#64 :=
      (ru8 .x22 (by decide)).trans ((ru7 .x22 (by decide)).trans ((ru6 .x22 (by decide)).trans
        ((ru5 .x22 (by decide)).trans ((ru4 .x22 (by decide)).trans ((ru3 .x22 (by decide)).trans
          ((ru2 .x22 (by decide)).trans ((ru1 .x22 (by decide)).trans hx22)))))))
    -- 93..97
    have hend := symRun_safe_sound nttRevEnd (CodeAt.sub codeAt_ht_tree 93 5 (by decide)) u8 hu8_pc' trivial
    have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := bv_add1 idx
    have hu9_pc : (nttRevEnd.res.toState u8).pc = if n = 0 then HT 98 else HT 58 := by
      simp only [Result.toState, SymState.toState_pc, nttRevEnd.res, E.eval, CmpOp.eval, BinOp.eval,
        hu8_x21, hu8_x22, hidx1, bv_ult_eq, bv_ofNat_toNat_of_lt (show idx + 1 < 2 ^ 64 by omega),
        show (329#64 : Word).toNat = 329 from rfl]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, decide_eq_false (by omega)]; decide
      · rw [if_neg hn0, decide_eq_true (by omega)]; decide
    have hu9_x21 : (nttRevEnd.res.toState u8).getReg .x21 = BitVec.ofNat 64 (idx + 1) := by
      simp only [Result.toState, SymState.toState_getReg, nttRevEnd.res, RegFile.get, E.eval, BinOp.eval, hu8_x21, hidx1]
    have hu9_pow : NatRegs (nttRevEnd.res.toState u8) .x23 .x24 .x25 (2 ^ (idx + 1) % P_F) :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttRevEnd.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu8_A.1,
       by simp only [Result.toState, SymState.toState_getReg, nttRevEnd.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu8_A.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttRevEnd.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hu8_A.2.2⟩
    have ru9 : RegsPreserved [.x21, .x23, .x24, .x25] u8 (nttRevEnd.res.toState u8) := SymState.regsPreserved rfl u8 _
    have mu9 : ∀ a, (nttRevEnd.res.toState u8).getMem a = u8.getMem a := SymState.memEq_of_nil rfl u8 _
    generalize nttRevEnd.res.toState u8 = u9 at hend hu9_pc hu9_x21 hu9_pow ru9 mu9
    have hstep_all := ((((((hbr0.trans hbr).trans hcp).trans hcall1).trans hmul1).trans hmid).trans hcall2).trans (hadd.trans hend)
    have hr9 : RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x23, .x24, .x25, .x28] ++ s54Mm129Clob ++ s54AmClob) s u9 := fun r hr =>
      (ru9 r (not_mem_sub (by decide) hr)).trans <| (ru8 r (not_mem_sub (by decide) hr)).trans <|
      (ru7 r (not_mem_sub (by decide) hr)).trans <| (ru6 r (not_mem_sub (by decide) hr)).trans <|
      (ru5 r (not_mem_sub (by decide) hr)).trans <| (ru4 r (not_mem_sub (by decide) hr)).trans <|
      (ru3 r (not_mem_sub (by decide) hr)).trans <| (ru2 r (not_mem_sub (by decide) hr)).trans <|
      ru1 r (not_mem_sub (by decide) hr)
    have hmu5' : MemEqOutside [(0xfffd00, 0xfffd30)] u4 u5 := mu5
    have hm9 : MemEqOutside [(0x6000, 0x8920), (0x9000, 0xd000), (0xfffd00, 0xfffd30)] s u9 := fun a ha => by
      have ha1 := ha (0x6000, 0x8920) (by simp)
      have ha2 := ha (0x9000, 0xd000) (by simp)
      have ha3 := ha (0xfffd00, 0xfffd30) (by simp)
      rw [mu9, mu8, mu7, hu6_mem a (by intro r hr; simp at hr; subst hr; omega),
        hmu5' a (by intro r hr; simp at hr; subst hr; exact ha3), mu4,
        hu3_mem a (by intro r hr; simp at hr; subst hr; omega), mu2, mu1]
    have hco9 : ∀ i < 329, NatAt u9 (0x6000 + 32 * i)
        (if i < idx + 1 then (co.getD i 0 * (2 ^ (c + 1)) ^ i) % P_F else (co.getD i 0 * (2 ^ c) ^ i) % P_F) := fun i hi => by
      by_cases hieq : i = idx
      · subst hieq; rw [if_pos (by omega)]
        exact hu6_co.of_memEq (fun k _ => (mu9 _).trans ((mu8 _).trans (mu7 _)))
      · have h1 := hco i hi
        have hiff : (i < idx + 1) ↔ (i < idx) := by omega
        simp only [hiff]
        refine h1.of_memEq (fun k hk => ?_)
        rw [mu9, mu8, mu7,
          hu6_mem _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hmu5' _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu4,
          hu3_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu2, mu1]
    have hA9 : ∀ j < 512, NatAt u9 (0x9000 + 32 * j)
        (if reverseIndex 9 j < idx + 1 then (co.getD (reverseIndex 9 j) 0 * (2 ^ c) ^ (reverseIndex 9 j)) % P_F else 0) := fun j hj => by
      by_cases hjeq : j = rev
      · subst hjeq
        have hinv : reverseIndex 9 rev = idx := reverseIndex_9_invol idx (by omega)
        rw [hinv, if_pos (by omega)]
        refine hu3_rev.of_memEq (fun k hk => ?_)
        rw [mu9, mu8, mu7,
          hu6_mem _ (by intro r hr; simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hmu5' _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu4]
      · have hne : reverseIndex 9 j ≠ idx := by
          intro h; apply hjeq; rw [← reverseIndex_9_invol j hj, h]
        have h1 := hA j hj
        have hiff : (reverseIndex 9 j < idx + 1) ↔ (reverseIndex 9 j < idx) := by omega
        simp only [hiff]
        refine h1.of_memEq (fun k hk => ?_)
        rw [mu9, mu8, mu7,
          hu6_mem _ (by intro r hr; simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hmu5' _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu4,
          hu3_mem _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu2, mu1]
    cases n with
    | zero =>
      rw [if_pos rfl] at hu9_pc
      have hidx_eq : idx + 1 = 329 := by omega
      rw [hidx_eq] at hco9 hA9
      refine ⟨u9, _, _, by simp only [nttBrInit.res, nttRevCopy.res, nttRevMid.res, nttRevEnd.res]; omega,
        by simp only [nttBrInit.res, nttRevCopy.res, nttRevMid.res, nttRevEnd.res]; omega, hstep_all, hu9_pc,
        fun i hi => by have := hco9 i hi; rwa [if_pos hi] at this, hA9, hr9, hm9⟩
    | succ m =>
      rw [if_neg (by omega)] at hu9_pc
      obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, hco_t, hA_t, hr_r, hm_r⟩ :=
        ih (idx + 1) u9 (by omega) (by omega) hu9_pc
          ((hr9 .x2 (by decide)).trans hx2) ((hr9 .x18 (by decide)).trans hx18)
          ((hr9 .x19 (by decide)).trans hx19) hu9_x21 ((hr9 .x22 (by decide)).trans hx22)
          hu9_pow hco9 hA9
      refine ⟨t, _, _, by simp only [nttBrInit.res, nttRevCopy.res, nttRevMid.res, nttRevEnd.res]; omega,
        by simp only [nttBrInit.res, nttRevCopy.res, nttRevMid.res, nttRevEnd.res]; omega, hstep_all.trans hsteps_r, ht_pc, hco_t, hA_t,
        hr9.trans hr_r (fun _ h => h) (fun _ h => h), hm9.trans hm_r⟩

private theorem s54_ntt_sq_loop (m : Nat) (hm : m ≤ 8) :
    ∀ (w : Nat) (s : MachineState),
      w < P_F → s.pc = (if m = 0 then HT 113 else HT 107) →
      s.getReg .x2 = 0xfffd30#64 → s.getReg .x23 = BitVec.ofNat 64 m →
      NatRegs s .x10 .x11 .x12 w →
      ∃ t steps cyc, steps ≤ 300 * m ∧ cyc ≤ 440 * m ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 113 ∧
        NatRegs t .x10 .x11 .x12 (w ^ (2 ^ m) % P_F) ∧
        RegsPreserved ([.x1, .x14, .x15, .x16, .x23] ++ s54Mm129Clob) s t ∧
        MemEqOutside [(0xfffd00, 0xfffd30)] s t := by
  induction m with
  | zero =>
    intro w s hw hpc _ _ hW
    refine ⟨s, 0, 0, by decide, by decide, SafeSteps.refl s, hpc, ?_, RegsPreserved.refl _ s, MemEqOutside.refl _ s⟩
    simpa [Nat.mod_eq_of_lt hw] using hW
  | succ m ih =>
    intro w s hw hpc hx2 hx23 hW
    rw [if_neg (by omega)] at hpc
    have hpre := symRun_safe_sound nttSqPre (CodeAt.sub codeAt_ht_tree 107 3 (by decide)) s hpc trivial
    have hu1_pc : (nttSqPre.res.toState s).pc = HT 110 := rfl
    have hu1_B : NatRegs (nttSqPre.res.toState s) .x14 .x15 .x16 w :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttSqPre.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hW.1,
       by simp only [Result.toState, SymState.toState_getReg, nttSqPre.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hW.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttSqPre.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact hW.2.2⟩
    have ru1 : RegsPreserved [.x14, .x15, .x16] s (nttSqPre.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttSqPre.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttSqPre.res.toState s = u1 at hpre hu1_pc hu1_B ru1 mu1
    obtain ⟨u2, hcall, hu2_pc, _, hu2_ra, ru2, mu2⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 110 1 (by decide))
      (tgt := S54_PC_mulmod129) (off := BitVec.ofInt 21 (-864)) rfl (by decide) u1 hu1_pc
    have hu2_x2 : u2.getReg .x2 = 0xfffd30#64 := (ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)
    obtain ⟨u3, km, cym, hkm, hcym, hmul, hu3_pc, hu3_A, ru3, mu3⟩ :=
      s54_mulmod129_safe u2 hu2_pc 0xfffd30 w w hu2_x2 (by decide) (by decide) (by decide) hw hw
        ⟨(ru2 .x10 (by decide)).trans ((ru1 .x10 (by decide)).trans hW.1),
         (ru2 .x11 (by decide)).trans ((ru1 .x11 (by decide)).trans hW.2.1),
         (ru2 .x12 (by decide)).trans ((ru1 .x12 (by decide)).trans hW.2.2)⟩
        ⟨(ru2 .x14 (by decide)).trans hu1_B.1, (ru2 .x15 (by decide)).trans hu1_B.2.1, (ru2 .x16 (by decide)).trans hu1_B.2.2⟩
    have hu3_pc' : u3.pc = HT 111 := by rw [hu3_pc, hu2_ra]; decide
    have hu3_x23 : u3.getReg .x23 = BitVec.ofNat 64 (m + 1) :=
      (ru3 .x23 (by decide)).trans ((ru2 .x23 (by decide)).trans ((ru1 .x23 (by decide)).trans hx23))
    have hpost := symRun_safe_sound nttSqPost (CodeAt.sub codeAt_ht_tree 111 2 (by decide)) u3 hu3_pc' trivial
    have hsub : BitVec.ofNat 64 (m + 1) + 18446744073709551615#64 = BitVec.ofNat 64 m := bv_sub1 m
    have hu4_pc : (nttSqPost.res.toState u3).pc = if m = 0 then HT 113 else HT 107 := by
      simp only [Result.toState, SymState.toState_pc, nttSqPost.res, E.eval, CmpOp.eval, BinOp.eval, hu3_x23, hsub]
      by_cases hm0 : m = 0
      · subst hm0; rw [if_pos rfl]; decide
      · rw [if_neg hm0]
        have hne : (BitVec.ofNat 64 m != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        rw [hne]; decide
    have hu4_x23 : (nttSqPost.res.toState u3).getReg .x23 = BitVec.ofNat 64 m := by
      simp only [Result.toState, SymState.toState_getReg, nttSqPost.res, RegFile.get, E.eval, BinOp.eval, hu3_x23, hsub]
    have ru4 : RegsPreserved [.x23] u3 (nttSqPost.res.toState u3) := SymState.regsPreserved rfl u3 _
    have mu4 : ∀ a, (nttSqPost.res.toState u3).getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
    generalize nttSqPost.res.toState u3 = u4 at hpost hu4_pc hu4_x23 ru4 mu4
    have hr4 : RegsPreserved ([.x1, .x14, .x15, .x16, .x23] ++ s54Mm129Clob) s u4 := fun r hr =>
      (ru4 r (not_mem_sub (by decide) hr)).trans <| (ru3 r (not_mem_sub (by decide) hr)).trans <|
      (ru2 r (not_mem_sub (by decide) hr)).trans <| ru1 r (not_mem_sub (by decide) hr)
    have hm4 : MemEqOutside [(0xfffd00, 0xfffd30)] s u4 := fun a ha => by
      rw [mu4, mu3 a ha, mu2, mu1]
    obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, ht_W, hr_r, hm_r⟩ :=
      ih (by omega) ((w * w) % P_F) u4 (Nat.mod_lt _ (by decide)) hu4_pc
        ((hr4 .x2 (by decide)).trans hx2) hu4_x23
        ⟨(ru4 .x10 (by decide)).trans hu3_A.1, (ru4 .x11 (by decide)).trans hu3_A.2.1, (ru4 .x12 (by decide)).trans hu3_A.2.2⟩
    have hpow_eq : ((w * w) % P_F) ^ (2 ^ m) % P_F = w ^ (2 ^ (m + 1)) % P_F := by
      have hmod := Nat.ModEq.pow (2 ^ m) (Nat.mod_modEq (w * w) P_F)
      change ((w * w) % P_F) ^ (2 ^ m) % P_F = (w * w) ^ (2 ^ m) % P_F at hmod
      rw [hmod, ← sq, ← pow_mul, ← pow_succ']
    rw [hpow_eq] at ht_W
    refine ⟨t, _, _, by simp only [nttSqPre.res, nttSqPost.res]; omega, by simp only [nttSqPre.res, nttSqPost.res]; omega,
      (((hpre.trans hcall).trans hmul).trans hpost).trans hsteps_r,
      ht_pc, ht_W, hr4.trans hr_r (fun _ h => h) (fun _ h => h), hm4.trans hm_r⟩

private theorem s54_ntt_k_loop (st j : Nat) (hst : st < 9) (hj : j < 2 ^ st)
    (tw : ZMod P) (_w_st : Nat) (n : Nat) :
    ∀ (b : Nat) (A : Nat → ZMod P) (s : MachineState),
      (b + n) * (2 * 2 ^ st) = 512 → n > 0 → s.pc = HT 124 →
      s.getReg .x2 = 0xfffce8#64 → s.getReg .x19 = 0x9000#64 →
      s.getReg .x21 = BitVec.ofNat 64 (2 ^ st) → s.getReg .x24 = BitVec.ofNat 64 (j + b * (2 * 2 ^ st)) →
      s.getReg .x25 = 512#64 →
      NatAt s 0xfffd00 tw.val →
      (∀ idx < 512, NatAt s (0x9000 + 32 * idx) (A idx).val) →
      ∃ t steps cyc, steps ≤ 390 * n ∧ cyc ≤ 530 * n ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 161 ∧
        (∀ idx < 512, NatAt t (0x9000 + 32 * idx)
          ((if idx % (2 ^ st) = j ∧ b ≤ idx / (2 * 2 ^ st) then
              let left := idx / (2 * 2 ^ st) * (2 * 2 ^ st) + j
              if idx % (2 * 2 ^ st) < 2 ^ st then A left + tw * A (left + 2 ^ st)
              else A left - tw * A (left + 2 ^ st)
            else A idx)).val) ∧
        RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x26, .x27] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s t ∧
        MemEqOutside [(0x9000, 0xd000), (0xfffcb8, 0xfffce8), (0xfffd18, 0xfffd30)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  have hh_pos : 0 < 2 ^ st := Nat.pow_pos (by decide)
  have hh_le : 2 ^ st ≤ 256 := by change 2 ^ st ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro b A s hsum _ hpc hx2 hx19 hx21 hx24 hx25 htw hA
    set h := 2 ^ st
    set k := j + b * (2 * h)
    have hk_lt : k + h < 512 := by
      have : (b + 1) * (2 * h) ≤ 512 := by nlinarith
      have : k + h = j + b * (2 * h) + h := rfl
      nlinarith
    have hsh_k : 0x9000#64 + (BitVec.ofNat 64 k <<< 5) = BitVec.ofNat 64 (0x9000 + 32 * k) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have hsh_kh : BitVec.ofNat 64 (0x9000 + 32 * k) + (BitVec.ofNat 64 h <<< 5) = BitVec.ofNat 64 (0x9000 + 32 * (k + h)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq]; omega
    -- 124..133
    have hpre := symRun_safe_sound nttKPre (CodeAt.sub codeAt_ht_tree 124 10 (by decide)) s hpc (by
      simp only [Result.obligsSafe, nttKPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        hx2, hx19, hx21, hx24, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_k, hsh_kh,
        bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨by decide, by decide, by decide, ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hu1_pc : (nttKPre.res.toState s).pc = HT 134 := rfl
    have hu1_x26 : (nttKPre.res.toState s).getReg .x26 = BitVec.ofNat 64 (0x9000 + 32 * k) := by
      simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval,
        hx19, hx24, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_k]
    have hu1_x27 : (nttKPre.res.toState s).getReg .x27 = BitVec.ofNat 64 (0x9000 + 32 * (k + h)) := by
      simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval,
        hx19, hx21, hx24, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_k, hsh_kh]
    have hu1_A : NatRegs (nttKPre.res.toState s) .x10 .x11 .x12 (A (k + h)).val := by
      have hkh := hA (k + h) hk_lt
      refine ⟨?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx19, hx21, hx24, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_k, hsh_kh, BitVec.add_zero]; exact hkh.2.1
      · simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx19, hx21, hx24, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_k, hsh_kh, bv_add8]; exact hkh.2.2.1
      · simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hx19, hx21, hx24, show (5#64 : Word).toNat % 64 = 5 from rfl, hsh_k, hsh_kh, bv_add16]; exact hkh.2.2.2
    have hu1_B : NatRegs (nttKPre.res.toState s) .x14 .x15 .x16 tw.val := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx2]
        exact htw.2.1
      · simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx2]
        exact htw.2.2.1
      · simp only [Result.toState, SymState.toState_getReg, nttKPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx2]
        exact htw.2.2.2
    have ru1 : RegsPreserved [.x5, .x10, .x11, .x12, .x14, .x15, .x16, .x26, .x27] s (nttKPre.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttKPre.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttKPre.res.toState s = u1 at hpre hu1_pc hu1_x26 hu1_x27 hu1_A hu1_B ru1 mu1
    -- 134: mulmod129
    obtain ⟨u2, hcall1, hu2_pc, _, hu2_ra, ru2, mu2⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 134 1 (by decide))
      (tgt := S54_PC_mulmod129) (off := BitVec.ofInt 21 (-960)) rfl (by decide) u1 hu1_pc
    have hu2_x2 : u2.getReg .x2 = 0xfffce8#64 := (ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)
    obtain ⟨u3, km, cym, hkm, hcym, hmul, hu3_pc, hu3_T, ru3, mu3⟩ :=
      s54_mulmod129_safe u2 hu2_pc 0xfffce8 (A (k + h)).val tw.val hu2_x2
        (by decide) (by decide) (by decide) (ZMod.val_lt _) (ZMod.val_lt _)
        ⟨(ru2 .x10 (by decide)).trans hu1_A.1, (ru2 .x11 (by decide)).trans hu1_A.2.1, (ru2 .x12 (by decide)).trans hu1_A.2.2⟩
        ⟨(ru2 .x14 (by decide)).trans hu1_B.1, (ru2 .x15 (by decide)).trans hu1_B.2.1, (ru2 .x16 (by decide)).trans hu1_B.2.2⟩
    have hu3_pc' : u3.pc = HT 135 := by rw [hu3_pc, hu2_ra]; decide
    set tval : ZMod P := tw * A (k + h)
    have htval_eq : ((A (k + h)).val * tw.val) % P_F = tval.val := by
      have hc : ((((A (k + h)).val * tw.val) % P_F : Nat) : ZMod P) = tval := by
        rw [zmod_mul_eq_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt (show ((A (k + h)).val * tw.val) % P_F < P from Nat.mod_lt _ (by decide))]
    rw [htval_eq] at hu3_T
    have hu3_x2 : u3.getReg .x2 = 0xfffce8#64 := (ru3 .x2 (by decide)).trans hu2_x2
    have hu3_x26 : u3.getReg .x26 = BitVec.ofNat 64 (0x9000 + 32 * k) := (ru3 .x26 (by decide)).trans ((ru2 .x26 (by decide)).trans hu1_x26)
    have hu3_x27 : u3.getReg .x27 = BitVec.ofNat 64 (0x9000 + 32 * (k + h)) := (ru3 .x27 (by decide)).trans ((ru2 .x27 (by decide)).trans hu1_x27)
    have hmu3' : MemEqOutside [(0xfffcb8, 0xfffce8)] u2 u3 := mu3
    have hAk3 : NatAt u3 (0x9000 + 32 * k) (A k).val :=
      (hA k (by omega)).of_memEq (fun idx hidx => by
        rw [hmu3' _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), mu2, mu1])
    -- 135..137 + 138..143
    have hmid1a := symRun_safe_sound nttKMid1a (CodeAt.sub codeAt_ht_tree 135 3 (by decide)) u3 hu3_pc' (by
      simp only [Result.obligsSafe, nttKMid1a.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu3_x2]
      exact ⟨by decide, by decide, by decide⟩)
    have hsp48 : (0xfffce8#64 : Word) + 48#64 = 0xfffd18#64 := rfl
    have hsp56 : (0xfffce8#64 : Word) + 56#64 = 0xfffd20#64 := rfl
    have hsp64 : (0xfffce8#64 : Word) + 64#64 = 0xfffd28#64 := rfl
    have hu4a_pc : (nttKMid1a.res.toState u3).pc = HT 138 := rfl
    have hu4a_tmem : NatAt (nttKMid1a.res.toState u3) 0xfffd18 tval.val := by
      refine ⟨ZMod.val_lt _, ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttKMid1a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu3_x2]
        rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact hu3_T.1
      · simp only [Result.toState, SymState.toState_getMem, nttKMid1a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu3_x2]
        rw [if_neg (by decide), if_pos (by decide)]; exact hu3_T.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttKMid1a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu3_x2]
        rw [if_pos (by decide)]; exact hu3_T.2.2
    have hu4a_mem : MemEqOutside [(0xfffd18, 0xfffd30)] u3 (nttKMid1a.res.toState u3) := fun a ha => by
      have ha' := ha (0xfffd18, 0xfffd30) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttKMid1a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu3_x2, hsp48, hsp56, hsp64]
      rw [if_neg (by intro h1; rw [h1] at ha'; simp at ha'),
        if_neg (by intro h1; rw [h1] at ha'; simp at ha'),
        if_neg (by intro h1; rw [h1] at ha'; simp at ha')]
    have ru4a : RegsPreserved [] u3 (nttKMid1a.res.toState u3) := SymState.regsPreserved rfl u3 _
    generalize nttKMid1a.res.toState u3 = u4a at hmid1a hu4a_pc hu4a_tmem hu4a_mem ru4a
    have hu4a_x26 : u4a.getReg .x26 = BitVec.ofNat 64 (0x9000 + 32 * k) := (ru4a .x26 (by decide)).trans hu3_x26
    have hAk4a : NatAt u4a (0x9000 + 32 * k) (A k).val :=
      hAk3.of_memEq (fun idx hidx => hu4a_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmid1b := symRun_safe_sound nttKMid1b (CodeAt.sub codeAt_ht_tree 138 6 (by decide)) u4a hu4a_pc (by
      simp only [Result.obligsSafe, nttKMid1b.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu4a_x26,
        bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hu4_pc : (nttKMid1b.res.toState u4a).pc = HT 144 := rfl
    have hu4_A : NatRegs (nttKMid1b.res.toState u4a) .x10 .x11 .x12 (A k).val :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttKMid1b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu4a_x26, BitVec.add_zero]; exact hAk4a.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid1b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu4a_x26, bv_add8]; exact hAk4a.2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid1b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu4a_x26, bv_add16]; exact hAk4a.2.2.2⟩
    have hu4_B : NatRegs (nttKMid1b.res.toState u4a) .x14 .x15 .x16 tval.val :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttKMid1b.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact (ru4a .x10 (by decide)).trans hu3_T.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid1b.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact (ru4a .x11 (by decide)).trans hu3_T.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid1b.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; exact (ru4a .x12 (by decide)).trans hu3_T.2.2⟩
    have ru4b : RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] u4a (nttKMid1b.res.toState u4a) := SymState.regsPreserved rfl u4a _
    have mu4b : ∀ a, (nttKMid1b.res.toState u4a).getMem a = u4a.getMem a := SymState.memEq_of_nil rfl u4a _
    generalize nttKMid1b.res.toState u4a = u4 at hmid1b hu4_pc hu4_A hu4_B ru4b mu4b
    have hmid1 := hmid1a.trans hmid1b
    have hu4_tmem : NatAt u4 0xfffd18 tval.val := hu4a_tmem.of_memEq (fun _ _ => mu4b _)
    have hu4_mem : MemEqOutside [(0xfffd18, 0xfffd30)] u3 u4 := fun a ha => (mu4b a).trans (hu4a_mem a ha)
    have ru4 : RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] u3 u4 := fun r hr => (ru4b r hr).trans (ru4a r (by simp))
    -- 144: submod129
    obtain ⟨u5, hcall2, hu5_pc, _, hu5_ra, ru5, mu5⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 144 1 (by decide))
      (tgt := S54_PC_submod129) (off := BitVec.ofInt 21 (-680)) rfl (by decide) u4 hu4_pc
    obtain ⟨u6, ks, cys, hks, hcys, hsub, hu6_pc, hu6_S, ru6, mu6⟩ :=
      s54_submod129_safe u5 hu5_pc (A k).val tval.val (ZMod.val_lt _) (ZMod.val_lt _)
        ⟨(ru5 .x10 (by decide)).trans hu4_A.1, (ru5 .x11 (by decide)).trans hu4_A.2.1, (ru5 .x12 (by decide)).trans hu4_A.2.2⟩
        ⟨(ru5 .x14 (by decide)).trans hu4_B.1, (ru5 .x15 (by decide)).trans hu4_B.2.1, (ru5 .x16 (by decide)).trans hu4_B.2.2⟩
    have hu6_pc' : u6.pc = HT 145 := by rw [hu6_pc, hu5_ra]; decide
    have hsub_eq : ((A k).val + P_F - tval.val) % P_F = (A k - tval).val := by
      have hc : ((((A k).val + P_F - tval.val) % P_F : Nat) : ZMod P) = A k - tval := by
        rw [zmod_sub_eq_mod (a := (A k).val) (b := tval.val) (ZMod.val_lt _) (ZMod.val_lt _),
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt (show ((A k).val + P_F - tval.val) % P_F < P from Nat.mod_lt _ (by decide))]
    rw [hsub_eq] at hu6_S
    have hu6_x2 : u6.getReg .x2 = 0xfffce8#64 := (ru6 .x2 (by decide)).trans ((ru5 .x2 (by decide)).trans ((ru4 .x2 (by decide)).trans hu3_x2))
    have hu6_x26 : u6.getReg .x26 = BitVec.ofNat 64 (0x9000 + 32 * k) := (ru6 .x26 (by decide)).trans ((ru5 .x26 (by decide)).trans ((ru4 .x26 (by decide)).trans hu3_x26))
    have hu6_x27 : u6.getReg .x27 = BitVec.ofNat 64 (0x9000 + 32 * (k + h)) := (ru6 .x27 (by decide)).trans ((ru5 .x27 (by decide)).trans ((ru4 .x27 (by decide)).trans hu3_x27))
    have hAk6 : NatAt u6 (0x9000 + 32 * k) (A k).val :=
      hAk3.of_memEq (fun idx hidx => by
        rw [mu6, mu5, hu4_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)])
    have hT6 : NatAt u6 0xfffd18 tval.val :=
      hu4_tmem.of_memEq (fun _ _ => (mu6 _).trans (mu5 _))
    -- 145..147 + 148..153
    have hmid2a := symRun_safe_sound nttKMid2a (CodeAt.sub codeAt_ht_tree 145 3 (by decide)) u6 hu6_pc' (by
      simp only [Result.obligsSafe, nttKMid2a.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu6_x27,
        bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hu7a_pc : (nttKMid2a.res.toState u6).pc = HT 148 := rfl
    have hu7a_kh : NatAt (nttKMid2a.res.toState u6) (0x9000 + 32 * (k + h)) (A k - tval).val := by
      refine ⟨ZMod.val_lt _, ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttKMid2a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu6_x27,
          bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h1; have := congrArg BitVec.toNat h1; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_neg (by intro h1; have := congrArg BitVec.toNat h1; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hu6_S.1
      · simp only [Result.toState, SymState.toState_getMem, nttKMid2a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu6_x27,
          bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h1; have := congrArg BitVec.toNat h1; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hu6_S.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttKMid2a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu6_x27,
          bv_add16, bv_add8, BitVec.add_zero, if_true]; exact hu6_S.2.2
    have hu7a_mem : MemEqOutside [(0x9000 + 32 * (k + h), 0x9000 + 32 * (k + h + 1))] u6 (nttKMid2a.res.toState u6) := fun a ha => by
      have ha' := ha (0x9000 + 32 * (k + h), 0x9000 + 32 * (k + h + 1)) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttKMid2a.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu6_x27,
        bv_add16, bv_add8, BitVec.add_zero]
      rw [if_neg (by intro h1; rw [h1, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h1; rw [h1, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h1; rw [h1, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    have ru7a : RegsPreserved [] u6 (nttKMid2a.res.toState u6) := SymState.regsPreserved rfl u6 _
    generalize nttKMid2a.res.toState u6 = u7a at hmid2a hu7a_pc hu7a_kh hu7a_mem ru7a
    have hu7a_x2 : u7a.getReg .x2 = 0xfffce8#64 := (ru7a .x2 (by decide)).trans hu6_x2
    have hu7a_x26 : u7a.getReg .x26 = BitVec.ofNat 64 (0x9000 + 32 * k) := (ru7a .x26 (by decide)).trans hu6_x26
    have hAk7a : NatAt u7a (0x9000 + 32 * k) (A k).val :=
      hAk6.of_memEq (fun idx hidx => hu7a_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hT7a : NatAt u7a 0xfffd18 tval.val :=
      hT6.of_memEq (fun idx hidx => hu7a_mem _ (by intro r hr; simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmid2b := symRun_safe_sound nttKMid2b (CodeAt.sub codeAt_ht_tree 148 6 (by decide)) u7a hu7a_pc (by
      simp only [Result.obligsSafe, nttKMid2b.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu7a_x2, hu7a_x26,
        bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨by decide, by decide, by decide, ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hu7_pc : (nttKMid2b.res.toState u7a).pc = HT 154 := rfl
    have hu7_A : NatRegs (nttKMid2b.res.toState u7a) .x10 .x11 .x12 (A k).val :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttKMid2b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7a_x26, BitVec.add_zero]; exact hAk7a.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid2b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7a_x26, bv_add8]; exact hAk7a.2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid2b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7a_x26, bv_add16]; exact hAk7a.2.2.2⟩
    have hu7_B : NatRegs (nttKMid2b.res.toState u7a) .x14 .x15 .x16 tval.val :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttKMid2b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7a_x2, hsp48]; exact hT7a.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid2b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7a_x2, hsp56]; exact hT7a.2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttKMid2b.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hu7a_x2, hsp64]; exact hT7a.2.2.2⟩
    have ru7b : RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] u7a (nttKMid2b.res.toState u7a) := SymState.regsPreserved rfl u7a _
    have mu7b : ∀ a, (nttKMid2b.res.toState u7a).getMem a = u7a.getMem a := SymState.memEq_of_nil rfl u7a _
    generalize nttKMid2b.res.toState u7a = u7 at hmid2b hu7_pc hu7_A hu7_B ru7b mu7b
    have hmid2 := hmid2a.trans hmid2b
    have hu7_kh : NatAt u7 (0x9000 + 32 * (k + h)) (A k - tval).val := hu7a_kh.of_memEq (fun _ _ => mu7b _)
    have hu7_mem : MemEqOutside [(0x9000 + 32 * (k + h), 0x9000 + 32 * (k + h + 1))] u6 u7 := fun a ha => (mu7b a).trans (hu7a_mem a ha)
    have ru7 : RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] u6 u7 := fun r hr => (ru7b r hr).trans (ru7a r (by simp))
    -- 154: addmod129
    obtain ⟨u8, hcall3, hu8_pc, _, hu8_ra, ru8, mu8⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 154 1 (by decide))
      (tgt := S54_PC_addmod129) (off := BitVec.ofInt 21 (-832)) rfl (by decide) u7 hu7_pc
    obtain ⟨u9, ka, cya, hka, hcya, hadd, hu9_pc, hu9_A, ru9, mu9⟩ :=
      s54_addmod129_safe u8 hu8_pc (A k).val tval.val (ZMod.val_lt _) (ZMod.val_lt _)
        ⟨(ru8 .x10 (by decide)).trans hu7_A.1, (ru8 .x11 (by decide)).trans hu7_A.2.1, (ru8 .x12 (by decide)).trans hu7_A.2.2⟩
        ⟨(ru8 .x14 (by decide)).trans hu7_B.1, (ru8 .x15 (by decide)).trans hu7_B.2.1, (ru8 .x16 (by decide)).trans hu7_B.2.2⟩
    have hu9_pc' : u9.pc = HT 155 := by rw [hu9_pc, hu8_ra]; decide
    have hadd_eq : ((A k).val + tval.val) % P_F = (A k + tval).val := by
      have hc : ((((A k).val + tval.val) % P_F : Nat) : ZMod P) = A k + tval := by
        rw [zmod_add_eq_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt (show ((A k).val + tval.val) % P_F < P from Nat.mod_lt _ (by decide))]
    rw [hadd_eq] at hu9_A
    have hu9_x26 : u9.getReg .x26 = BitVec.ofNat 64 (0x9000 + 32 * k) :=
      (ru9 .x26 (by decide)).trans ((ru8 .x26 (by decide)).trans ((ru7 .x26 (by decide)).trans hu6_x26))
    have hu9_x21 : u9.getReg .x21 = BitVec.ofNat 64 h :=
      (ru9 .x21 (by decide)).trans ((ru8 .x21 (by decide)).trans ((ru7 .x21 (by decide)).trans
        ((ru6 .x21 (by decide)).trans ((ru5 .x21 (by decide)).trans ((ru4 .x21 (by decide)).trans
          ((ru3 .x21 (by decide)).trans ((ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans hx21))))))))
    have hu9_x24 : u9.getReg .x24 = BitVec.ofNat 64 k :=
      (ru9 .x24 (by decide)).trans ((ru8 .x24 (by decide)).trans ((ru7 .x24 (by decide)).trans
        ((ru6 .x24 (by decide)).trans ((ru5 .x24 (by decide)).trans ((ru4 .x24 (by decide)).trans
          ((ru3 .x24 (by decide)).trans ((ru2 .x24 (by decide)).trans ((ru1 .x24 (by decide)).trans hx24))))))))
    have hu9_x25 : u9.getReg .x25 = 512#64 :=
      (ru9 .x25 (by decide)).trans ((ru8 .x25 (by decide)).trans ((ru7 .x25 (by decide)).trans
        ((ru6 .x25 (by decide)).trans ((ru5 .x25 (by decide)).trans ((ru4 .x25 (by decide)).trans
          ((ru3 .x25 (by decide)).trans ((ru2 .x25 (by decide)).trans ((ru1 .x25 (by decide)).trans hx25))))))))
    -- 155..160
    have hpost := symRun_safe_sound nttKPost (CodeAt.sub codeAt_ht_tree 155 6 (by decide)) u9 hu9_pc' (by
      simp only [Result.obligsSafe, nttKPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu9_x26,
        bv_add16, bv_add8, BitVec.add_zero]
      exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
    have hknext_lt : j + (b + 1) * (2 * h) < 2 ^ 64 := by
      have : (b + 1) * (2 * h) ≤ 512 := (Nat.mul_le_mul_right _ (show b + 1 ≤ b + (n + 1) by omega)).trans (le_of_eq hsum)
      omega
    have hknext : BitVec.ofNat 64 k + (BitVec.ofNat 64 h <<< 1) = BitVec.ofNat 64 (j + (b + 1) * (2 * h)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hknext_lt, Nat.shiftLeft_eq]
      have : j + (b + 1) * (2 * h) = k + h * 2 := by dsimp only [k]; ring
      omega
    have hu10_pc : (nttKPost.res.toState u9).pc = if n = 0 then HT 161 else HT 124 := by
      simp only [Result.toState, SymState.toState_pc, nttKPost.res, E.eval, CmpOp.eval, BinOp.eval,
        hu9_x24, hu9_x21, hu9_x25, show (1#64 : Word).toNat % 64 = 1 from rfl, hknext, bv_ult_eq,
        bv_ofNat_toNat_of_lt hknext_lt,
        show (512#64 : Word).toNat = 512 from rfl]
      by_cases hn0 : n = 0
      · subst hn0
        have hsum1 : (b + 1) * (2 * h) = 512 := by simpa using hsum
        have hge : 512 ≤ j + (b + 1) * (2 * h) := by omega
        rw [if_pos rfl, decide_eq_false (by omega)]; decide
      · have hle2 : (b + 2) * (2 * h) ≤ 512 := by
          have : b + 2 ≤ b + (n + 1) := by omega
          exact (Nat.mul_le_mul_right _ this).trans (le_of_eq hsum)
        have hlt2 : j + (b + 1) * (2 * h) < 512 := by
          have : (b + 2) * (2 * h) = (b + 1) * (2 * h) + 2 * h := by ring
          omega
        rw [if_neg hn0, decide_eq_true hlt2]; decide
    have hu10_x24 : (nttKPost.res.toState u9).getReg .x24 = BitVec.ofNat 64 (j + (b + 1) * (2 * h)) := by
      simp only [Result.toState, SymState.toState_getReg, nttKPost.res, RegFile.get, E.eval, BinOp.eval,
        hu9_x24, hu9_x21, show (1#64 : Word).toNat % 64 = 1 from rfl, hknext]
    have hu10_k : NatAt (nttKPost.res.toState u9) (0x9000 + 32 * k) (A k + tval).val := by
      refine ⟨ZMod.val_lt _, ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttKPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu9_x26,
          bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h1; have := congrArg BitVec.toNat h1; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_neg (by intro h1; have := congrArg BitVec.toNat h1; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hu9_A.1
      · simp only [Result.toState, SymState.toState_getMem, nttKPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu9_x26,
          bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h1; have := congrArg BitVec.toNat h1; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
          if_true]; exact hu9_A.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttKPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu9_x26,
          bv_add16, bv_add8, BitVec.add_zero, if_true]; exact hu9_A.2.2
    have hu10_mem : MemEqOutside [(0x9000 + 32 * k, 0x9000 + 32 * (k + 1))] u9 (nttKPost.res.toState u9) := fun a ha => by
      have ha' := ha (0x9000 + 32 * k, 0x9000 + 32 * (k + 1)) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttKPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu9_x26,
        bv_add16, bv_add8, BitVec.add_zero]
      rw [if_neg (by intro h1; rw [h1, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h1; rw [h1, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
        if_neg (by intro h1; rw [h1, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    have ru10 : RegsPreserved [.x5, .x24] u9 (nttKPost.res.toState u9) := SymState.regsPreserved rfl u9 _
    generalize nttKPost.res.toState u9 = u10 at hpost hu10_pc hu10_x24 hu10_k hu10_mem ru10
    have hstep_all := (((((((hpre.trans hcall1).trans hmul).trans hmid1).trans hcall2).trans hsub).trans hmid2).trans hcall3).trans (hadd.trans hpost)
    have hr10 : RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x26, .x27] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s u10 := fun r hr =>
      (ru10 r (not_mem_sub (by decide) hr)).trans <| (ru9 r (not_mem_sub (by decide) hr)).trans <|
      (ru8 r (not_mem_sub (by decide) hr)).trans <| (ru7 r (not_mem_sub (by decide) hr)).trans <|
      (ru6 r (not_mem_sub (by decide) hr)).trans <| (ru5 r (not_mem_sub (by decide) hr)).trans <|
      (ru4 r (not_mem_sub (by decide) hr)).trans <| (ru3 r (not_mem_sub (by decide) hr)).trans <|
      (ru2 r (not_mem_sub (by decide) hr)).trans <| ru1 r (not_mem_sub (by decide) hr)
    have hm10 : MemEqOutside [(0x9000, 0xd000), (0xfffcb8, 0xfffce8), (0xfffd18, 0xfffd30)] s u10 := fun a ha => by
      have ha1 := ha (0x9000, 0xd000) (by simp)
      have ha2 := ha (0xfffcb8, 0xfffce8) (by simp)
      have ha3 := ha (0xfffd18, 0xfffd30) (by simp)
      rw [hu10_mem a (by intro r hr; simp at hr; subst hr; omega), mu9, mu8,
        hu7_mem a (by intro r hr; simp at hr; subst hr; omega), mu6, mu5,
        hu4_mem a (by intro r hr; simp at hr; subst hr; exact ha3),
        hmu3' a (by intro r hr; simp at hr; subst hr; exact ha2), mu2, mu1]
    -- Updated array A'
    let A' : Nat → ZMod P := fun idx =>
      if idx = k then A k + tval else if idx = k + h then A k - tval else A idx
    have hA10 : ∀ idx < 512, NatAt u10 (0x9000 + 32 * idx) (A' idx).val := fun idx hidx => by
      dsimp only [A']
      by_cases h1 : idx = k
      · subst h1; rw [if_pos rfl]; exact hu10_k
      · rw [if_neg h1]
        by_cases h2 : idx = k + h
        · subst h2; rw [if_pos rfl]
          exact hu7_kh.of_memEq (fun i hi => by
            rw [hu10_mem _ (by intro r hr; simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), mu9, mu8])
        · rw [if_neg h2]
          exact (hA idx hidx).of_memEq (fun i hi => by
            rw [hu10_mem _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              mu9, mu8,
              hu7_mem _ (by intro r hr; simp at hr; subst hr; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              mu6, mu5,
              hu4_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hmu3' _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              mu2, mu1])
    have hidx_eq : ∀ idx < 512,
        (idx % h = j ∧ idx / (2 * h) = b) ↔ (idx = k ∨ idx = k + h) := fun idx _ => by
      constructor
      · intro ⟨hmod, hdiv⟩
        have hdm := Nat.div_add_mod idx (2 * h)
        rw [Nat.mul_comm (2 * h)] at hdm
        have hrem : idx % (2 * h) < 2 * h := Nat.mod_lt _ (by omega)
        have hmod2 : (idx % (2 * h)) % h = j := by
          have : idx % (2 * h) % h = idx % h := Nat.mod_mod_of_dvd idx ⟨2, by omega⟩
          rw [this, hmod]
        have hdv : idx / (2 * h) * (2 * h) = b * (2 * h) := by rw [hdiv]
        have hkdef : k = j + b * (2 * h) := rfl
        by_cases hlt : idx % (2 * h) < h
        · left; have : idx % (2 * h) = j := by rw [← hmod2, Nat.mod_eq_of_lt hlt]
          omega
        · right
          have hsubm : (idx % (2 * h)) % h = (idx % (2 * h) - h) % h := Nat.mod_eq_sub_mod (by omega)
          have hmod3 : (idx % (2 * h) - h) % h = idx % (2 * h) - h := Nat.mod_eq_of_lt (by omega)
          have : idx % (2 * h) - h = j := by rw [← hmod2, hsubm, hmod3]
          omega
      · rintro (rfl | rfl)
        · dsimp only [k]; refine ⟨?_, ?_⟩
          · rw [show j + b * (2 * h) = j + (2 * b) * h by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          · rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · dsimp only [k]; refine ⟨?_, ?_⟩
          · rw [show j + b * (2 * h) + h = j + (2 * b + 1) * h by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
          · rw [show j + b * (2 * h) + h = (j + h) + b * (2 * h) by ring,
              Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    cases n with
    | zero =>
      rw [if_pos rfl] at hu10_pc
      refine ⟨u10, _, _, by simp only [nttKPre.res, nttKMid1a.res, nttKMid1b.res, nttKMid2a.res, nttKMid2b.res, nttKPost.res]; omega,
        by simp only [nttKPre.res, nttKMid1a.res, nttKMid1b.res, nttKMid2a.res, nttKMid2b.res, nttKPost.res]; omega, hstep_all, hu10_pc, ?_, hr10, hm10⟩
      intro idx hidx
      have hdiv_le : idx / (2 * h) ≤ b := by
        have : (b + 1) * (2 * h) = 512 := by omega
        have : idx < (b + 1) * (2 * h) := by omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr this)
      have h10 := hA10 idx hidx
      suffices heq : A' idx = (if idx % h = j ∧ b ≤ idx / (2 * h) then
          let left := idx / (2 * h) * (2 * h) + j
          if idx % (2 * h) < h then A left + tw * A (left + h) else A left - tw * A (left + h)
        else A idx) by rw [← heq]; exact h10
      dsimp only [A']
      by_cases hc : idx % h = j ∧ b ≤ idx / (2 * h)
      · rw [if_pos hc]
        have hdeq : idx / (2 * h) = b := by omega
        have hleft : idx / (2 * h) * (2 * h) + j = k := by rw [hdeq]; ring
        rw [hleft]
        rcases (hidx_eq idx hidx).mp ⟨hc.1, hdeq⟩ with rfl | rfl
        · rw [if_pos rfl, if_pos (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega)]
        · rw [if_neg (by omega), if_pos rfl, if_neg (by
            rw [show j + b * (2 * h) + h = (j + h) + b * (2 * h) by ring, Nat.add_mul_mod_self_right,
              Nat.mod_eq_of_lt (by omega)]; omega)]
      · rw [if_neg hc]
        have hne1 : idx ≠ k := by intro heq; apply hc; have := (hidx_eq idx hidx).mpr (Or.inl heq); exact ⟨this.1, by omega⟩
        have hne2 : idx ≠ k + h := by intro heq; apply hc; have := (hidx_eq idx hidx).mpr (Or.inr heq); exact ⟨this.1, by omega⟩
        rw [if_neg hne1, if_neg hne2]
    | succ m =>
      rw [if_neg (by omega)] at hu10_pc
      have htw10 : NatAt u10 0xfffd00 tw.val :=
        htw.of_memEq (fun i hi => hm10 _ (by
          intro r hr
          rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffce8) ∨ r = (0xfffd18, 0xfffd30)) with rfl | rfl | rfl <;>
            (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
      obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, hAt, hr_r, hm_r⟩ :=
        ih (b + 1) A' u10 (by rw [show b + 1 + (m + 1) = b + (m + 1 + 1) by omega]; exact hsum) (by omega) hu10_pc
          ((hr10 .x2 (by decide)).trans hx2) ((hr10 .x19 (by decide)).trans hx19)
          ((hr10 .x21 (by decide)).trans hx21) hu10_x24 ((hr10 .x25 (by decide)).trans hx25)
          htw10 hA10
      refine ⟨t, _, _, by simp only [nttKPre.res, nttKMid1a.res, nttKMid1b.res, nttKMid2a.res, nttKMid2b.res, nttKPost.res]; omega,
        by simp only [nttKPre.res, nttKMid1a.res, nttKMid1b.res, nttKMid2a.res, nttKMid2b.res, nttKPost.res]; omega, hstep_all.trans hsteps_r, ht_pc, ?_,
        hr10.trans hr_r (fun _ h => h) (fun _ h => h), hm10.trans hm_r⟩
      intro idx hidx
      have ht_i := hAt idx hidx
      suffices heq :
          (if idx % h = j ∧ b + 1 ≤ idx / (2 * h) then
            let left := idx / (2 * h) * (2 * h) + j
            if idx % (2 * h) < h then A' left + tw * A' (left + h) else A' left - tw * A' (left + h)
          else A' idx) =
          (if idx % h = j ∧ b ≤ idx / (2 * h) then
            let left := idx / (2 * h) * (2 * h) + j
            if idx % (2 * h) < h then A left + tw * A (left + h) else A left - tw * A (left + h)
          else A idx) by rw [← heq]; exact ht_i
      by_cases hc1 : idx % h = j ∧ b + 1 ≤ idx / (2 * h)
      · rw [if_pos hc1]; conv_rhs => rw [if_pos ⟨hc1.1, by omega⟩]
        set left := idx / (2 * h) * (2 * h) + j
        have hgt : k + h < left := by
          have h1 : (b + 1) * (2 * h) ≤ idx / (2 * h) * (2 * h) := Nat.mul_le_mul_right _ hc1.2
          have h2 : k + h = b * (2 * h) + j + h := by dsimp only [k]; ring
          have h3 : (b + 1) * (2 * h) = b * (2 * h) + 2 * h := by ring
          omega
        have hAl : A' left = A left := by dsimp only [A']; rw [if_neg (by omega), if_neg (by omega)]
        have hAr : A' (left + h) = A (left + h) := by dsimp only [A']; rw [if_neg (by omega), if_neg (by omega)]
        dsimp only; rw [hAl, hAr]
      · rw [if_neg hc1]
        by_cases hc2 : idx % h = j ∧ b ≤ idx / (2 * h)
        · rw [if_pos hc2]
          have hdeq : idx / (2 * h) = b := by omega
          have hleft : idx / (2 * h) * (2 * h) + j = k := by rw [hdeq]; ring
          rw [hleft]; dsimp only [A']
          rcases (hidx_eq idx hidx).mp ⟨hc2.1, hdeq⟩ with rfl | rfl
          · rw [if_pos rfl, if_pos (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega)]
          · rw [if_neg (by omega), if_pos rfl, if_neg (by
              rw [show j + b * (2 * h) + h = (j + h) + b * (2 * h) by ring, Nat.add_mul_mod_self_right,
                Nat.mod_eq_of_lt (by omega)]; omega)]
        · rw [if_neg hc2]; dsimp only [A']
          have hne1 : idx ≠ k := by intro heq; apply hc2; have := (hidx_eq idx hidx).mpr (Or.inl heq); exact ⟨this.1, by omega⟩
          have hne2 : idx ≠ k + h := by intro heq; apply hc2; have := (hidx_eq idx hidx).mpr (Or.inr heq); exact ⟨this.1, by omega⟩
          rw [if_neg hne1, if_neg hne2]

private theorem s54_ntt_j_loop (st : Nat) (hst : st < 9) (A : Nat → ZMod P) (n : Nat) :
    ∀ (j : Nat) (s : MachineState),
      j + n = 2 ^ st → n > 0 → s.pc = HT 122 →
      s.getReg .x2 = 0xfffce8#64 → s.getReg .x19 = 0x9000#64 →
      s.getReg .x21 = BitVec.ofNat 64 (2 ^ st) → s.getReg .x23 = BitVec.ofNat 64 j →
      NatAt s 0xfffce8 ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val →
      NatAt s 0xfffd00 ((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val →
      (∀ idx < 512, NatAt s (0x9000 + 32 * idx)
        (if idx % (2 ^ st) < j then stage 9 (htRoot 3 : ZMod P) st A idx else A idx).val) →
      ∃ t steps cyc, steps ≤ (390 * (256 / 2 ^ st) + 320) * n ∧ cyc ≤ (530 * (256 / 2 ^ st) + 460) * n ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 173 ∧
        (∀ idx < 512, NatAt t (0x9000 + 32 * idx) (stage 9 (htRoot 3 : ZMod P) st A idx).val) ∧
        RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x27] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s t ∧
        MemEqOutside [(0x9000, 0xd000), (0xfffcb8, 0xfffce8), (0xfffd00, 0xfffd30)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  have hh_pos : 0 < 2 ^ st := Nat.pow_pos (by decide)
  have hh_le : 2 ^ st ≤ 256 := by change 2 ^ st ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hblk_cnt : (256 / 2 ^ st) * (2 * 2 ^ st) = 512 := by
    have hdvd : 2 ^ st ∣ 256 := Nat.pow_dvd_pow 2 (show st ≤ 8 by omega)
    have h1 := Nat.div_mul_cancel hdvd
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc, h1]
  have hblk_pos : 0 < 256 / 2 ^ st := Nat.div_pos hh_le hh_pos
  have hpow_div : 2 ^ 9 / (2 * 2 ^ st) = 2 ^ (8 - st) := by
    have : 2 * 2 ^ st * 2 ^ (8 - st) = 2 ^ 9 := by
      rw [mul_assoc, ← pow_add, show st + (8 - st) = 8 by omega]; decide
    exact Nat.div_eq_of_eq_mul_right (by omega) this.symm
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro j s hsum _ hpc hx2 hx19 hx21 hx23 hwst htw hA
    -- 122..123
    have hj0 := symRun_safe_sound nttJInit (CodeAt.sub codeAt_ht_tree 122 2 (by decide)) s hpc trivial
    have hu1_pc : (nttJInit.res.toState s).pc = HT 124 := rfl
    have hu1_x24 : (nttJInit.res.toState s).getReg .x24 = BitVec.ofNat 64 (j + 0 * (2 * 2 ^ st)) := by
      simp only [Result.toState, SymState.toState_getReg, nttJInit.res, RegFile.get, E.eval, BinOp.eval, hx23, BitVec.add_zero]
      simp
    have hu1_x25 : (nttJInit.res.toState s).getReg .x25 = 512#64 := rfl
    have ru1 : RegsPreserved [.x24, .x25] s (nttJInit.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttJInit.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttJInit.res.toState s = u1 at hj0 hu1_pc hu1_x24 hu1_x25 ru1 mu1
    -- k-loop
    let Acur : Nat → ZMod P := fun idx => if idx % (2 ^ st) < j then stage 9 (htRoot 3 : ZMod P) st A idx else A idx
    obtain ⟨u2, stk, cyk, hstk, hcyk, hsteps_k, hu2_pc, hu2_A, ru2, mu2⟩ :=
      s54_ntt_k_loop st j hst (by omega) ((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st)))
        ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val (256 / 2 ^ st) 0 Acur u1
        (by simpa using hblk_cnt) hblk_pos hu1_pc
        ((ru1 .x2 (by decide)).trans hx2) ((ru1 .x19 (by decide)).trans hx19)
        ((ru1 .x21 (by decide)).trans hx21) hu1_x24 hu1_x25
        (htw.of_memEq (fun _ _ => mu1 _))
        (fun idx hidx => (hA idx hidx).of_memEq (fun _ _ => mu1 _))
    have hu2_x2 : u2.getReg .x2 = 0xfffce8#64 := (ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)
    have htw2 : NatAt u2 0xfffd00 ((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val :=
      htw.of_memEq (fun i hi => (mu2 _ (by
        intro r hr
        rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffce8) ∨ r = (0xfffd18, 0xfffd30)) with rfl | rfl | rfl <;>
          (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (mu1 _))
    have hwst2 : NatAt u2 0xfffce8 ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val :=
      hwst.of_memEq (fun i hi => (mu2 _ (by
        intro r hr
        rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffce8) ∨ r = (0xfffd18, 0xfffd30)) with rfl | rfl | rfl <;>
          (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (mu1 _))
    -- 161..166
    have htwpre := symRun_safe_sound nttTwPre (CodeAt.sub codeAt_ht_tree 161 6 (by decide)) u2 hu2_pc (by
      simp only [Result.obligsSafe, nttTwPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu2_x2]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
    have hu3_pc : (nttTwPre.res.toState u2).pc = HT 167 := rfl
    have hu3_A : NatRegs (nttTwPre.res.toState u2) .x10 .x11 .x12 ((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttTwPre.res, RegFile.get, E.eval, Addr.eval, hu2_x2]; exact htw2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttTwPre.res, RegFile.get, E.eval, Addr.eval, hu2_x2]; exact htw2.2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttTwPre.res, RegFile.get, E.eval, Addr.eval, hu2_x2]; exact htw2.2.2.2⟩
    have hu3_B : NatRegs (nttTwPre.res.toState u2) .x14 .x15 .x16 ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val :=
      ⟨by simp only [Result.toState, SymState.toState_getReg, nttTwPre.res, RegFile.get, E.eval, Addr.eval, hu2_x2]; exact hwst2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttTwPre.res, RegFile.get, E.eval, Addr.eval, hu2_x2]; exact hwst2.2.2.1,
       by simp only [Result.toState, SymState.toState_getReg, nttTwPre.res, RegFile.get, E.eval, Addr.eval, hu2_x2]; exact hwst2.2.2.2⟩
    have ru3 : RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] u2 (nttTwPre.res.toState u2) := SymState.regsPreserved rfl u2 _
    have mu3 : ∀ a, (nttTwPre.res.toState u2).getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    generalize nttTwPre.res.toState u2 = u3 at htwpre hu3_pc hu3_A hu3_B ru3 mu3
    -- 167: mulmod129
    obtain ⟨u4, hcall, hu4_pc, _, hu4_ra, ru4, mu4⟩ := s54_call_safe (CodeAt.sub codeAt_ht_tree 167 1 (by decide))
      (tgt := S54_PC_mulmod129) (off := BitVec.ofInt 21 (-1092)) rfl (by decide) u3 hu3_pc
    have hu4_x2 : u4.getReg .x2 = 0xfffce8#64 := (ru4 .x2 (by decide)).trans ((ru3 .x2 (by decide)).trans hu2_x2)
    obtain ⟨u5, km, cym, hkm, hcym, hmul, hu5_pc, hu5_A, ru5, mu5⟩ :=
      s54_mulmod129_safe u4 hu4_pc 0xfffce8
        ((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val
        ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val hu4_x2
        (by decide) (by decide) (by decide) (ZMod.val_lt _) (ZMod.val_lt _)
        ⟨(ru4 .x10 (by decide)).trans hu3_A.1, (ru4 .x11 (by decide)).trans hu3_A.2.1, (ru4 .x12 (by decide)).trans hu3_A.2.2⟩
        ⟨(ru4 .x14 (by decide)).trans hu3_B.1, (ru4 .x15 (by decide)).trans hu3_B.2.1, (ru4 .x16 (by decide)).trans hu3_B.2.2⟩
    have hu5_pc' : u5.pc = HT 168 := by rw [hu5_pc, hu4_ra]; decide
    have htw_next : (((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val * ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val) % P_F =
        ((htRoot 3 : ZMod P) ^ ((j + 1) * 2 ^ (8 - st))).val := by
      have hc : (((((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val * ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val) % P_F : Nat) : ZMod P) =
          (htRoot 3 : ZMod P) ^ ((j + 1) * 2 ^ (8 - st)) := by
        rw [zmod_mul_eq_mod, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← pow_add, show j * 2 ^ (8 - st) + 2 ^ (8 - st) = (j + 1) * 2 ^ (8 - st) by ring]
      rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt (show (((htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st))).val * ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val) % P_F < P from Nat.mod_lt _ (by decide))]
    rw [htw_next] at hu5_A
    have hu5_x2 : u5.getReg .x2 = 0xfffce8#64 := (ru5 .x2 (by decide)).trans hu4_x2
    have hu5_x21 : u5.getReg .x21 = BitVec.ofNat 64 (2 ^ st) :=
      (ru5 .x21 (by decide)).trans ((ru4 .x21 (by decide)).trans ((ru3 .x21 (by decide)).trans ((ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans hx21))))
    have hu5_x23 : u5.getReg .x23 = BitVec.ofNat 64 j :=
      (ru5 .x23 (by decide)).trans ((ru4 .x23 (by decide)).trans ((ru3 .x23 (by decide)).trans ((ru2 .x23 (by decide)).trans ((ru1 .x23 (by decide)).trans hx23))))
    -- 168..172
    have htwpost := symRun_safe_sound nttTwPost (CodeAt.sub codeAt_ht_tree 168 5 (by decide)) u5 hu5_pc' (by
      simp only [Result.obligsSafe, nttTwPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu5_x2]
      exact ⟨by decide, by decide, by decide⟩)
    have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := bv_add1 j
    have hu6_pc : (nttTwPost.res.toState u5).pc = if n = 0 then HT 173 else HT 122 := by
      simp only [Result.toState, SymState.toState_pc, nttTwPost.res, E.eval, CmpOp.eval, BinOp.eval,
        hu5_x23, hu5_x21, hj1, bv_ult_eq, bv_ofNat_toNat_of_lt (show j + 1 < 2 ^ 64 by omega),
        bv_ofNat_toNat_of_lt (show 2 ^ st < 2 ^ 64 by omega)]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, decide_eq_false (by omega)]; decide
      · rw [if_neg hn0, decide_eq_true (by omega)]; decide
    have hu6_x23 : (nttTwPost.res.toState u5).getReg .x23 = BitVec.ofNat 64 (j + 1) := by
      simp only [Result.toState, SymState.toState_getReg, nttTwPost.res, RegFile.get, E.eval, BinOp.eval, hu5_x23, hj1]
    have hu6_tw : NatAt (nttTwPost.res.toState u5) 0xfffd00 ((htRoot 3 : ZMod P) ^ ((j + 1) * 2 ^ (8 - st))).val := by
      refine ⟨ZMod.val_lt _, ?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getMem, nttTwPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu5_x2]
        rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact hu5_A.1
      · simp only [Result.toState, SymState.toState_getMem, nttTwPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu5_x2]
        rw [if_neg (by decide), if_pos (by decide)]; exact hu5_A.2.1
      · simp only [Result.toState, SymState.toState_getMem, nttTwPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu5_x2]
        rw [if_pos (by decide)]; exact hu5_A.2.2
    have hu6_mem : MemEqOutside [(0xfffd00, 0xfffd18)] u5 (nttTwPost.res.toState u5) := fun a ha => by
      have ha' := ha (0xfffd00, 0xfffd18) (by simp)
      simp only [Result.toState, SymState.toState_getMem, nttTwPost.res, memEval_cons, memEval_nil, Addr.eval, E.eval, hu5_x2]
      rw [if_neg (by intro h; rw [h] at ha'; simp at ha'),
        if_neg (by intro h; rw [h] at ha'; simp at ha'),
        if_neg (by intro h; rw [h] at ha'; simp at ha')]
    have ru6 : RegsPreserved [.x23] u5 (nttTwPost.res.toState u5) := SymState.regsPreserved rfl u5 _
    generalize nttTwPost.res.toState u5 = u6 at htwpost hu6_pc hu6_x23 hu6_tw hu6_mem ru6
    have hstep_all := ((((hj0.trans hsteps_k).trans htwpre).trans hcall).trans hmul).trans htwpost
    have hr6 : RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x27] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s u6 := fun r hr =>
      (ru6 r (not_mem_sub (by decide) hr)).trans <| (ru5 r (not_mem_sub (by decide) hr)).trans <|
      (ru4 r (not_mem_sub (by decide) hr)).trans <| (ru3 r (not_mem_sub (by decide) hr)).trans <|
      (ru2 r (not_mem_sub (by decide) hr)).trans <| ru1 r (not_mem_sub (by decide) hr)
    have hmu5' : MemEqOutside [(0xfffcb8, 0xfffce8)] u4 u5 := mu5
    have hm6 : MemEqOutside [(0x9000, 0xd000), (0xfffcb8, 0xfffce8), (0xfffd00, 0xfffd30)] s u6 := fun a ha => by
      have ha1 := ha (0x9000, 0xd000) (by simp)
      have ha2 := ha (0xfffcb8, 0xfffce8) (by simp)
      have ha3 := ha (0xfffd00, 0xfffd30) (by simp)
      rw [hu6_mem a (by intro r hr; simp at hr; subst hr; omega),
        hmu5' a (by intro r hr; simp at hr; subst hr; exact ha2), mu4, mu3,
        mu2 a (by intro r hr; rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffce8) ∨ r = (0xfffd18, 0xfffd30)) with rfl | rfl | rfl; exact ha1; exact ha2; omega),
        mu1]
    have hA6 : ∀ idx < 512, NatAt u6 (0x9000 + 32 * idx)
        (if idx % (2 ^ st) < j + 1 then stage 9 (htRoot 3 : ZMod P) st A idx else A idx).val := fun idx hidx => by
      have h2 := (hu2_A idx hidx).of_memEq (fun i hi => by
        rw [hu6_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          hmu5' _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu4, mu3])
      suffices heq : (if idx % 2 ^ st = j ∧ 0 ≤ idx / (2 * 2 ^ st) then
          let left := idx / (2 * 2 ^ st) * (2 * 2 ^ st) + j
          if idx % (2 * 2 ^ st) < 2 ^ st then Acur left + (htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st)) * Acur (left + 2 ^ st)
          else Acur left - (htRoot 3 : ZMod P) ^ (j * 2 ^ (8 - st)) * Acur (left + 2 ^ st)
        else Acur idx) =
        (if idx % (2 ^ st) < j + 1 then stage 9 (htRoot 3 : ZMod P) st A idx else A idx) by rw [← heq]; exact h2
      by_cases hjeq : idx % (2 ^ st) = j
      · rw [if_pos ⟨hjeq, Nat.zero_le _⟩]
        conv_rhs => rw [if_pos (by omega)]
        set left := idx / (2 * 2 ^ st) * (2 * 2 ^ st) + j
        have hlmod : left % (2 ^ st) = j := by
          rw [show left = j + (2 * (idx / (2 * 2 ^ st))) * 2 ^ st by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hrmod : (left + 2 ^ st) % (2 ^ st) = j := by
          rw [show left + 2 ^ st = j + (2 * (idx / (2 * 2 ^ st)) + 1) * 2 ^ st by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hAl : Acur left = A left := by dsimp only [Acur]; rw [hlmod, if_neg (by omega)]
        have hAr : Acur (left + 2 ^ st) = A (left + 2 ^ st) := by dsimp only [Acur]; rw [hrmod, if_neg (by omega)]
        dsimp only; rw [hAl, hAr]; unfold stage; dsimp only; rw [hjeq, hpow_div]
      · rw [if_neg (by intro h; exact hjeq h.1)]
        dsimp only [Acur]
        have hiff : (idx % 2 ^ st < j) ↔ (idx % 2 ^ st < j + 1) := by omega
        simp only [hiff]
    cases n with
    | zero =>
      rw [if_pos rfl] at hu6_pc
      have hj_eq : j + 1 = 2 ^ st := by omega
      rw [hj_eq] at hA6
      refine ⟨u6, _, _, by simp only [nttJInit.res, nttTwPre.res, nttTwPost.res]; omega,
        by simp only [nttJInit.res, nttTwPre.res, nttTwPost.res]; omega, hstep_all, hu6_pc,
        fun idx hidx => by have := hA6 idx hidx; rwa [if_pos (Nat.mod_lt _ hh_pos)] at this,
        hr6, hm6⟩
    | succ m =>
      rw [if_neg (by omega)] at hu6_pc
      have hwst6 : NatAt u6 0xfffce8 ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val :=
        hwst.of_memEq (fun i hi => hm6 _ (by
          intro r hr
          rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffce8) ∨ r = (0xfffd00, 0xfffd30)) with rfl | rfl | rfl <;>
            (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
      obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, hAt, hr_r, hm_r⟩ :=
        ih (j + 1) u6 (by omega) (by omega) hu6_pc
          ((hr6 .x2 (by decide)).trans hx2) ((hr6 .x19 (by decide)).trans hx19)
          ((hr6 .x21 (by decide)).trans hx21) hu6_x23 hwst6 hu6_tw hA6
      refine ⟨t, _, _, by simp only [nttJInit.res, nttTwPre.res, nttTwPost.res]; rw [Nat.mul_succ]; omega,
        by simp only [nttJInit.res, nttTwPre.res, nttTwPost.res]; rw [Nat.mul_succ]; omega, hstep_all.trans hsteps_r, ht_pc, hAt,
        hr6.trans hr_r (fun _ h => h) (fun _ h => h), hm6.trans hm_r⟩

private theorem s54_ntt_stages (a : Nat → ZMod P) (n : Nat) :
    ∀ (st : Nat) (s : MachineState),
      st + n = 9 → n > 0 → s.pc = HT 100 →
      s.getReg .x2 = 0xfffd30#64 → s.getReg .x19 = 0x9000#64 →
      s.getReg .x21 = BitVec.ofNat 64 (2 ^ st) → s.getReg .x22 = BitVec.ofNat 64 (8 - st) →
      s.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64) →
      s.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64) →
      (∀ idx < 512, NatAt s (0x9000 + 32 * idx) (passes 9 (htRoot 3 : ZMod P) a st idx).val) →
      ∃ t steps cyc, steps ≤ 185000 * n ∧ cyc ≤ 260000 * n ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 178 ∧
        (∀ idx < 512, NatAt t (0x9000 + 32 * idx) (dit 9 (htRoot 3 : ZMod P) a idx).val) ∧
        RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x27] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s t ∧
        MemEqOutside [(0x9000, 0xd000), (0xfffcb8, 0xfffd30)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro st s hsum _ hpc hx2 hx19 hx21 hx22 hr0 hr1 hA
    have hst : st < 9 := by omega
    have hh_pos : 0 < 2 ^ st := Nat.pow_pos (by decide)
    have hh_le : 2 ^ st ≤ 256 := by change 2 ^ st ≤ 2 ^ 8; exact Nat.pow_le_pow_right (by decide) (by omega)
    -- 100..106
    have hld := symRun_safe_sound nttRootLd (CodeAt.sub codeAt_ht_tree 100 7 (by decide)) s hpc (by
      simp only [Result.obligsSafe, nttRootLd.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
    have hu1_pc : (nttRootLd.res.toState s).pc = if 8 - st = 0 then HT 113 else HT 107 := by
      simp only [Result.toState, SymState.toState_pc, nttRootLd.res, E.eval, CmpOp.eval, BinOp.eval, hx22, BitVec.add_zero]
      by_cases hm0 : 8 - st = 0
      · rw [if_pos hm0, hm0]; decide
      · rw [if_neg hm0]
        have hne : (BitVec.ofNat 64 (8 - st) == 0#64) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
        rw [hne]; decide
    have hu1_x23 : (nttRootLd.res.toState s).getReg .x23 = BitVec.ofNat 64 (8 - st) := by
      simp only [Result.toState, SymState.toState_getReg, nttRootLd.res, RegFile.get, E.eval, BinOp.eval, hx22, BitVec.add_zero]
    have hu1_W : NatRegs (nttRootLd.res.toState s) .x10 .x11 .x12 (htRoot 3) := by
      have hlt := htRoot3_lt_2_128
      refine ⟨?_, ?_, ?_⟩
      · simp only [Result.toState, SymState.toState_getReg, nttRootLd.res, RegFile.get, E.eval, Addr.eval]
        exact hr0
      · simp only [Result.toState, SymState.toState_getReg, nttRootLd.res, RegFile.get, E.eval, Addr.eval]
        exact hr1
      · simp only [Result.toState, SymState.toState_getReg, nttRootLd.res, RegFile.get, E.eval]
        rw [Nat.div_eq_of_lt hlt]
    have ru1 : RegsPreserved [.x5, .x10, .x11, .x12, .x23] s (nttRootLd.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttRootLd.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttRootLd.res.toState s = u1 at hld hu1_pc hu1_x23 hu1_W ru1 mu1
    -- 107..112: square 8 - st times
    obtain ⟨u2, stsq, cysq, hstsq, hcysq, hsteps_sq, hu2_pc, hu2_W, ru2, mu2⟩ :=
      s54_ntt_sq_loop (8 - st) (by omega) (htRoot 3) u1 htRoot3_lt_P hu1_pc
        ((ru1 .x2 (by decide)).trans hx2) hu1_x23 hu1_W
    have hw_val : (htRoot 3 ^ 2 ^ (8 - st)) % P_F = ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val := by
      have hc : ((((htRoot 3 ^ 2 ^ (8 - st)) % P_F : Nat) : ZMod P)) = (htRoot 3 : ZMod P) ^ (2 ^ (8 - st)) := by
        rw [show (((htRoot 3 ^ 2 ^ (8 - st)) % P_F : Nat) : ZMod P) = ((htRoot 3 ^ 2 ^ (8 - st) : Nat) : ZMod P) from ZMod.natCast_mod _ P]
        push_cast; rfl
      rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt (show (htRoot 3 ^ 2 ^ (8 - st)) % P_F < P from Nat.mod_lt _ (by decide))]
    rw [hw_val] at hu2_W
    have hu2_x2 : u2.getReg .x2 = 0xfffd30#64 := (ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)
    -- 113..121
    have hsub72 : (0xfffd30#64 : Word) + 18446744073709551544#64 = 0xfffce8#64 := rfl
    have hsub64 : (0xfffd30#64 : Word) + 18446744073709551552#64 = 0xfffcf0#64 := rfl
    have hsub56 : (0xfffd30#64 : Word) + 18446744073709551560#64 = 0xfffcf8#64 := rfl
    have hsub48 : (0xfffd30#64 : Word) + 18446744073709551568#64 = 0xfffd00#64 := rfl
    have hsub40 : (0xfffd30#64 : Word) + 18446744073709551576#64 = 0xfffd08#64 := rfl
    have hsub32 : (0xfffd30#64 : Word) + 18446744073709551584#64 = 0xfffd10#64 := rfl
    have hstpre := symRun_safe_sound nttStPre (CodeAt.sub codeAt_ht_tree 113 9 (by decide)) u2 hu2_pc (by
      simp only [Result.obligsSafe, nttStPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        hu2_x2, hsub72, hsub64, hsub56, hsub48, hsub40, hsub32, BitVec.add_zero]
      exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩)
    have hu3_pc : (nttStPre.res.toState u2).pc = HT 122 := rfl
    have hu3_x2 : (nttStPre.res.toState u2).getReg .x2 = 0xfffce8#64 := by
      simp only [Result.toState, SymState.toState_getReg, nttStPre.res, RegFile.get, E.eval, BinOp.eval, hu2_x2, hsub72]
    have hu3_x23 : (nttStPre.res.toState u2).getReg .x23 = BitVec.ofNat 64 0 := rfl
    have hu3_getMem : ∀ a : Word, (nttStPre.res.toState u2).getMem a =
        if a = 0xfffd10#64 then 0#64 else if a = 0xfffd08#64 then 0#64 else
        if a = 0xfffd00#64 then 1#64 else if a = 0xfffcf8#64 then u2.getReg .x12 else
        if a = 0xfffcf0#64 then u2.getReg .x11 else if a = 0xfffce8#64 then u2.getReg .x10 else u2.getMem a := by
      intro a
      simp only [Result.toState, SymState.toState_getMem, nttStPre.res, memEval_cons, memEval_nil,
        Addr.eval, E.eval, BinOp.eval, hu2_x2, hsub72, hsub64, hsub56, hsub48, hsub40, hsub32]
    have hu3_wst : NatAt (nttStPre.res.toState u2) 0xfffce8 ((htRoot 3 : ZMod P) ^ (2 ^ (8 - st))).val := by
      refine ⟨ZMod.val_lt _, ?_, ?_, ?_⟩
      · rw [hu3_getMem, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact hu2_W.1
      · rw [hu3_getMem, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact hu2_W.2.1
      · rw [hu3_getMem, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; exact hu2_W.2.2
    have hu3_tw : NatAt (nttStPre.res.toState u2) 0xfffd00 ((htRoot 3 : ZMod P) ^ (0 * 2 ^ (8 - st))).val := by
      have h1 : ((htRoot 3 : ZMod P) ^ (0 * 2 ^ (8 - st))).val = 1 := by
        rw [Nat.zero_mul, pow_zero]; exact ZMod.val_one P
      rw [h1]
      refine ⟨by decide, ?_, ?_, ?_⟩
      · rw [hu3_getMem, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      · rw [hu3_getMem, if_neg (by decide), if_pos (by decide)]; rfl
      · rw [hu3_getMem, if_pos (by decide)]; rfl
    have hu3_mem : MemEqOutside [(0xfffce8, 0xfffd18)] u2 (nttStPre.res.toState u2) := fun a ha => by
      have ha' := ha (0xfffce8, 0xfffd18) (by simp)
      rw [hu3_getMem,
        if_neg (by intro h; rw [h] at ha'; exact absurd ha' (by decide)),
        if_neg (by intro h; rw [h] at ha'; exact absurd ha' (by decide)),
        if_neg (by intro h; rw [h] at ha'; exact absurd ha' (by decide)),
        if_neg (by intro h; rw [h] at ha'; exact absurd ha' (by decide)),
        if_neg (by intro h; rw [h] at ha'; exact absurd ha' (by decide)),
        if_neg (by intro h; rw [h] at ha'; exact absurd ha' (by decide))]
    have ru3 : RegsPreserved [.x2, .x5, .x23] u2 (nttStPre.res.toState u2) := SymState.regsPreserved rfl u2 _
    generalize nttStPre.res.toState u2 = u3 at hstpre hu3_pc hu3_x2 hu3_x23 hu3_wst hu3_tw hu3_mem ru3
    -- j-loop
    have hA3 : ∀ idx < 512, NatAt u3 (0x9000 + 32 * idx)
        (if idx % (2 ^ st) < 0 then stage 9 (htRoot 3 : ZMod P) st (passes 9 (htRoot 3 : ZMod P) a st) idx
          else passes 9 (htRoot 3 : ZMod P) a st idx).val := fun idx hidx => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact (hA idx hidx).of_memEq (fun i hi => by
        rw [hu3_mem _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
          mu2 _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), mu1])
    obtain ⟨u4, stj, cyj, hstj, hcyj, hsteps_j, hu4_pc, hu4_A, ru4, mu4⟩ :=
      s54_ntt_j_loop st hst (passes 9 (htRoot 3 : ZMod P) a st) (2 ^ st) 0 u3 (by omega) hh_pos hu3_pc
        hu3_x2 ((ru3 .x19 (by decide)).trans ((ru2 .x19 (by decide)).trans ((ru1 .x19 (by decide)).trans hx19)))
        ((ru3 .x21 (by decide)).trans ((ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans hx21)))
        hu3_x23 hu3_wst hu3_tw hA3
    have hu4_x2 : u4.getReg .x2 = 0xfffce8#64 := (ru4 .x2 (by decide)).trans hu3_x2
    have hu4_x21 : u4.getReg .x21 = BitVec.ofNat 64 (2 ^ st) :=
      (ru4 .x21 (by decide)).trans ((ru3 .x21 (by decide)).trans ((ru2 .x21 (by decide)).trans ((ru1 .x21 (by decide)).trans hx21)))
    have hu4_x22 : u4.getReg .x22 = BitVec.ofNat 64 (8 - st) :=
      (ru4 .x22 (by decide)).trans ((ru3 .x22 (by decide)).trans ((ru2 .x22 (by decide)).trans ((ru1 .x22 (by decide)).trans hx22)))
    -- 173..177
    have hstpost := symRun_safe_sound nttStPost (CodeAt.sub codeAt_ht_tree 173 5 (by decide)) u4 hu4_pc trivial
    have hh2 : BitVec.ofNat 64 (2 ^ st) <<< 1 = BitVec.ofNat 64 (2 ^ (st + 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by rw [pow_succ]; omega), Nat.shiftLeft_eq, pow_succ]
      exact Nat.mod_eq_of_lt (by omega)
    have hu5_pc : (nttStPost.res.toState u4).pc = if n = 0 then HT 178 else HT 100 := by
      simp only [Result.toState, SymState.toState_pc, nttStPost.res, E.eval, CmpOp.eval, BinOp.eval,
        hu4_x21, show (1#64 : Word).toNat % 64 = 1 from rfl, hh2, bv_ult_eq,
        bv_ofNat_toNat_of_lt (show 2 ^ (st + 1) < 2 ^ 64 by rw [pow_succ]; omega),
        show (512#64 : Word).toNat = 512 from rfl]
      by_cases hn0 : n = 0
      · subst hn0; have : st = 8 := by omega
        subst this; rw [if_pos rfl, decide_eq_false (by decide)]; decide
      · rw [if_neg hn0, decide_eq_true (by
          have : 2 ^ (st + 1) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega); omega)]; decide
    have hu5_x2 : (nttStPost.res.toState u4).getReg .x2 = 0xfffd30#64 := by
      simp only [Result.toState, SymState.toState_getReg, nttStPost.res, RegFile.get, E.eval, BinOp.eval, hu4_x2]; decide
    have hu5_x21 : (nttStPost.res.toState u4).getReg .x21 = BitVec.ofNat 64 (2 ^ (st + 1)) := by
      simp only [Result.toState, SymState.toState_getReg, nttStPost.res, RegFile.get, E.eval, BinOp.eval, hu4_x21,
        show (1#64 : Word).toNat % 64 = 1 from rfl, hh2]
    have hu5_x22 : n ≠ 0 → (nttStPost.res.toState u4).getReg .x22 = BitVec.ofNat 64 (8 - (st + 1)) := fun hn0 => by
      simp only [Result.toState, SymState.toState_getReg, nttStPost.res, RegFile.get, E.eval, BinOp.eval, hu4_x22]
      rw [show 8 - st = (8 - (st + 1)) + 1 by omega, bv_sub1]
    have ru5 : RegsPreserved [.x2, .x5, .x21, .x22] u4 (nttStPost.res.toState u4) := SymState.regsPreserved rfl u4 _
    have mu5 : ∀ a, (nttStPost.res.toState u4).getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
    generalize nttStPost.res.toState u4 = u5 at hstpost hu5_pc hu5_x2 hu5_x21 hu5_x22 ru5 mu5
    have hstep_all := (((hld.trans hsteps_sq).trans hstpre).trans hsteps_j).trans hstpost
    have hr5 : RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x27] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s u5 := fun r hr => by
      by_cases hx2r : r = .x2
      · subst hx2r; exact hu5_x2.trans hx2.symm
      · exact (ru5 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h | h; exact hx2r h; exact hr (by simp [h]); exact hr (by simp [h]); exact hr (by simp [h]))).trans <|
          (ru4 r (not_mem_sub (by decide) hr)).trans <|
          (ru3 r (by intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h; exact hx2r h; exact hr (by simp [h]); exact hr (by simp [h]))).trans <|
          (ru2 r (not_mem_sub (by decide) hr)).trans <|
          ru1 r (not_mem_sub (by decide) hr)
    have hm5 : MemEqOutside [(0x9000, 0xd000), (0xfffcb8, 0xfffd30)] s u5 := fun a ha => by
      have ha1 := ha (0x9000, 0xd000) (by simp)
      have ha2 := ha (0xfffcb8, 0xfffd30) (by simp)
      rw [mu5,
        mu4 a (by intro r hr; rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffce8) ∨ r = (0xfffd00, 0xfffd30)) with rfl | rfl | rfl; exact ha1; omega; omega),
        hu3_mem a (by intro r hr; simp at hr; subst hr; omega),
        mu2 a (by intro r hr; simp at hr; subst hr; omega), mu1]
    have hmul_b : (256 / 2 ^ st) * 2 ^ st = 256 := Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (show st ≤ 8 by omega))
    have hst_bound : (390 * (256 / 2 ^ st) + 320) * 2 ^ st ≤ 182000 := by
      rw [Nat.add_mul, Nat.mul_assoc, hmul_b]; omega
    have hcy_bound : (530 * (256 / 2 ^ st) + 460) * 2 ^ st ≤ 255000 := by
      rw [Nat.add_mul, Nat.mul_assoc, hmul_b]; omega
    have hA5 : ∀ idx < 512, NatAt u5 (0x9000 + 32 * idx) (passes 9 (htRoot 3 : ZMod P) a (st + 1) idx).val :=
      fun idx hidx => (hu4_A idx hidx).of_memEq (fun _ _ => mu5 _)
    cases n with
    | zero =>
      rw [if_pos rfl] at hu5_pc
      have hst9 : st + 1 = 9 := by omega
      rw [hst9] at hA5
      refine ⟨u5, _, _, by simp only [nttRootLd.res, nttStPre.res, nttStPost.res]; omega,
        by simp only [nttRootLd.res, nttStPre.res, nttStPost.res]; omega, hstep_all, hu5_pc, hA5, hr5, hm5⟩
    | succ m =>
      rw [if_neg (by omega)] at hu5_pc
      obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, hAt, hr_r, hm_r⟩ :=
        ih (st + 1) u5 (by omega) (by omega) hu5_pc hu5_x2
          ((hr5 .x19 (by decide)).trans hx19) hu5_x21 (hu5_x22 (by omega))
          ((hm5 0xfffff0#64 (by intro r hr; rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl <;> decide)).trans hr0)
          ((hm5 0xfffff8#64 (by intro r hr; rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl <;> decide)).trans hr1)
          hA5
      refine ⟨t, _, _, by simp only [nttRootLd.res, nttStPre.res, nttStPost.res]; omega,
        by simp only [nttRootLd.res, nttStPre.res, nttStPost.res]; omega, hstep_all.trans hsteps_r, ht_pc, hAt,
        hr5.trans hr_r (fun _ h => h) (fun _ h => h), hm5.trans hm_r⟩

private theorem s54_ntt_out_loop (f : Nat → Nat) (n : Nat) :
    ∀ (idx outIdx : Nat) (s : MachineState),
      idx + n = 512 → n > 0 → outIdx ≤ 9064 → s.pc = HT 182 →
      s.getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * idx) → s.getReg .x6 = 0xd000#64 →
      s.getReg .x7 = 0x451c0#64 → s.getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * outIdx) →
      (∀ j < 512, NatAt s (0x9000 + 32 * j) (f j)) →
      ∃ t steps cyc, steps ≤ 10 * n + 1 ∧ cyc ≤ 10 * n + 1 ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 192 ∧
        t.getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * min (outIdx + n) 9064) ∧
        (∀ j < n, outIdx + j < 9064 → NatAt t (0x10000 + 24 * (outIdx + j)) (f (idx + j))) ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x20] s t ∧
        MemEqOutside [(0x10000 + 24 * outIdx, 0x451c0)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction n with
  | zero =>
    intro idx outIdx s _ hpos _ _ _ _ _ _ _
    omega
  | succ n ih =>
    intro idx outIdx s hsum _ hout hpc hx5 hx6 hx7 hx20 hf
    -- 182: bgeu x20, x7, HT 192
    have hchk := symRun_safe_sound nttOutChk (CodeAt.sub codeAt_ht_tree 182 1 (by decide)) s hpc trivial
    have hu1_pc : (nttOutChk.res.toState s).pc = if outIdx = 9064 then HT 192 else HT 183 := by
      simp only [Result.toState, SymState.toState_pc, nttOutChk.res, E.eval, CmpOp.eval, hx20, hx7,
        bv_ult_eq, bv_ofNat_toNat_of_lt (show 0x10000 + 24 * outIdx < 2 ^ 64 by omega),
        show (0x451c0#64 : Word).toNat = 0x451c0 from rfl]
      by_cases h9064 : outIdx = 9064
      · subst h9064; rw [if_pos rfl, decide_eq_false (by decide)]; decide
      · rw [if_neg h9064, decide_eq_true (by omega)]; decide
    have ru1 : RegsPreserved [] s (nttOutChk.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttOutChk.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttOutChk.res.toState s = u1 at hchk hu1_pc ru1 mu1
    by_cases h9064 : outIdx = 9064
    · subst h9064
      rw [if_pos rfl] at hu1_pc
      refine ⟨u1, _, _, by simp only [nttOutChk.res]; omega, by simp only [nttOutChk.res]; omega, hchk, hu1_pc,
        by rw [ru1 .x20 (by decide), hx20, Nat.min_eq_right (by omega)],
        (fun j _ hlt => by omega),
        fun r _ => ru1 r (by simp), fun a _ => mu1 a⟩
    · rw [if_neg h9064] at hu1_pc
      have hu1_x5 : u1.getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * idx) := (ru1 .x5 (by decide)).trans hx5
      have hu1_x6 : u1.getReg .x6 = 0xd000#64 := (ru1 .x6 (by decide)).trans hx6
      have hu1_x20 : u1.getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * outIdx) := (ru1 .x20 (by decide)).trans hx20
      have hbody := symRun_safe_sound nttOutBody (CodeAt.sub codeAt_ht_tree 183 9 (by decide)) u1 hu1_pc (by
        simp only [Result.obligsSafe, nttOutBody.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu1_x5, hu1_x20,
          bv_add16, bv_add8, BitVec.add_zero]
        exact ⟨ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega),
          ok_lo (by omega) (by omega), ok_lo (by omega) (by omega), ok_lo (by omega) (by omega)⟩)
      have hx5_add : BitVec.ofNat 64 (0x9000 + 32 * idx) + 32#64 = BitVec.ofNat 64 (0x9000 + 32 * (idx + 1)) := by
        rw [bv_add32]; rfl
      have hx20_add : BitVec.ofNat 64 (0x10000 + 24 * outIdx) + 24#64 = BitVec.ofNat 64 (0x10000 + 24 * (outIdx + 1)) := by
        rw [bv_add24]; rfl
      have hu2_pc : (nttOutBody.res.toState u1).pc = if n = 0 then HT 192 else HT 182 := by
        simp only [Result.toState, SymState.toState_pc, nttOutBody.res, E.eval, CmpOp.eval, BinOp.eval,
          hu1_x5, hu1_x6, hx5_add, bv_ult_eq, bv_ofNat_toNat_of_lt (show 0x9000 + 32 * (idx + 1) < 2 ^ 64 by omega),
          show (0xd000#64 : Word).toNat = 0xd000 from rfl]
        by_cases hn0 : n = 0
        · rw [if_pos hn0, decide_eq_false (by omega)]; decide
        · rw [if_neg hn0, decide_eq_true (by omega)]; decide
      have hu2_x5 : (nttOutBody.res.toState u1).getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * (idx + 1)) := by
        simp only [Result.toState, SymState.toState_getReg, nttOutBody.res, RegFile.get, E.eval, BinOp.eval, hu1_x5, hx5_add]
      have hu2_x20 : (nttOutBody.res.toState u1).getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * (outIdx + 1)) := by
        simp only [Result.toState, SymState.toState_getReg, nttOutBody.res, RegFile.get, E.eval, BinOp.eval, hu1_x20, hx20_add]
      have hfi := (hf idx (by omega)).of_memEq (fun _ _ => mu1 _)
      have hu2_nat : NatAt (nttOutBody.res.toState u1) (0x10000 + 24 * outIdx) (f idx) := by
        refine ⟨hfi.1, ?_, ?_, ?_⟩
        · simp only [Result.toState, SymState.toState_getMem, nttOutBody.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, hu1_x5, hu1_x20, bv_add16, bv_add8, BitVec.add_zero]
          rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
            if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
            if_true]; exact hfi.2.1
        · simp only [Result.toState, SymState.toState_getMem, nttOutBody.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, hu1_x5, hu1_x20, bv_add16, bv_add8, BitVec.add_zero]
          rw [if_neg (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega),
            if_true]; exact hfi.2.2.1
        · simp only [Result.toState, SymState.toState_getMem, nttOutBody.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, hu1_x5, hu1_x20, bv_add16, bv_add8, BitVec.add_zero]
          rw [if_true]; exact hfi.2.2.2
      have hu2_mem : MemEqOutside [(0x10000 + 24 * outIdx, 0x10000 + 24 * (outIdx + 1))] u1 (nttOutBody.res.toState u1) := fun a ha => by
        have ha' := ha (0x10000 + 24 * outIdx, 0x10000 + 24 * (outIdx + 1)) (by simp)
        simp only [Result.toState, SymState.toState_getMem, nttOutBody.res, memEval_cons, memEval_nil, Addr.eval, E.eval, BinOp.eval, hu1_x20, bv_add16, bv_add8, BitVec.add_zero]
        rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
          if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega),
          if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
      have ru2 : RegsPreserved [.x5, .x10, .x11, .x12, .x20] u1 (nttOutBody.res.toState u1) := SymState.regsPreserved rfl u1 _
      generalize nttOutBody.res.toState u1 = u2 at hbody hu2_pc hu2_x5 hu2_x20 hu2_nat hu2_mem ru2
      have hr2 : RegsPreserved [.x5, .x10, .x11, .x12, .x20] s u2 := fun r hr => (ru2 r hr).trans (ru1 r (by simp))
      have hm2 : MemEqOutside [(0x10000 + 24 * outIdx, 0x10000 + 24 * (outIdx + 1))] s u2 := fun a ha => (hu2_mem a ha).trans (mu1 a)
      cases n with
      | zero =>
        rw [if_pos rfl] at hu2_pc
        refine ⟨u2, _, _, by simp only [nttOutChk.res, nttOutBody.res]; omega,
          by simp only [nttOutChk.res, nttOutBody.res]; omega, hchk.trans hbody, hu2_pc,
          by rw [hu2_x20, Nat.min_eq_left (by omega)],
          (fun j hj _ => by obtain rfl : j = 0 := (by omega); simpa using hu2_nat),
          hr2, fun a ha => hm2 a (by intro r hr; simp at hr; subst hr; have := ha (0x10000 + 24 * outIdx, 0x451c0) (by simp); omega)⟩
      | succ m =>
        rw [if_neg (by omega)] at hu2_pc
        have hf2 : ∀ j < 512, NatAt u2 (0x9000 + 32 * j) (f j) := fun j hj =>
          (hf j hj).of_memEq (fun i hi => hm2 _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, ht_x20, hnat_r, hr_r, hm_r⟩ :=
          ih (idx + 1) (outIdx + 1) u2 (by omega) (by omega) (by omega) hu2_pc hu2_x5
            ((hr2 .x6 (by decide)).trans hx6) ((hr2 .x7 (by decide)).trans hx7) hu2_x20 hf2
        refine ⟨t, _, _, by simp only [nttOutChk.res, nttOutBody.res]; omega,
          by simp only [nttOutChk.res, nttOutBody.res]; omega, (hchk.trans hbody).trans hsteps_r, ht_pc,
          by rw [ht_x20]; congr 1; omega, ?_,
          hr2.trans hr_r (fun _ h => h) (fun _ h => h), fun a ha => by
            have ha' := ha (0x10000 + 24 * outIdx, 0x451c0) (by simp)
            exact (hm_r a (by intro r hr; simp at hr; subst hr; omega)).trans
              (hm2 a (by intro r hr; simp at hr; subst hr; omega))⟩
        intro j hj hlt
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          exact hu2_nat.of_memEq (fun i hi => hm_r _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        | succ j' =>
          have h1 := hnat_r j' (by omega) (by omega)
          rwa [show outIdx + 1 + j' = outIdx + (j' + 1) by omega, show idx + 1 + j' = idx + (j' + 1) by omega] at h1

private theorem s54_ntt_cosets (co : List Nat) (hlen : co.length = 329) (n : Nat) :
    ∀ (c : Nat) (s : MachineState),
      c + n = 18 → n > 0 → s.pc = HT 46 →
      s.getReg .x2 = 0xfffd30#64 → s.getReg .x8 = BitVec.ofNat 64 c →
      s.getReg .x9 = 18#64 → s.getReg .x18 = 0x6000#64 → s.getReg .x19 = 0x9000#64 →
      s.getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * min (512 * c) 9064) →
      s.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64) →
      s.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64) →
      (∀ i < 329, NatAt s (0x6000 + 32 * i) ((co.getD i 0 * (2 ^ c) ^ i) % P_F)) →
      ∃ t steps cyc, steps ≤ 1820000 * n ∧ cyc ≤ 2540000 * n ∧
        SafeSteps s54KgImage s steps cyc t ∧
        t.pc = HT 194 ∧
        (∀ idx, 512 * c ≤ idx → idx < 9064 →
          NatAt t (0x10000 + 24 * idx) (polyAt (2 ^ (idx / 512) * htRoot 3 ^ (idx % 512) % P_F) co)) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s t ∧
        MemEqOutside [(0x6000, 0x8920), (0x9000, 0xd000), (0x10000 + 24 * min (512 * c) 9064, 0x451c0), (0xfffcb8, 0xfffd30)] s t := by
  induction n with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
    intro c s hsum _ hpc hx2 hx8 hx9 hx18 hx19 hx20 hr0 hr1 hco
    -- 46..47 + 48..52: zero [0x9000, 0xd000)
    have hz0 := symRun_safe_sound nttZInit (CodeAt.sub codeAt_ht_tree 46 2 (by decide)) s hpc trivial
    have hu1_pc : (nttZInit.res.toState s).pc = HT 48 := rfl
    have hu1_x5 : (nttZInit.res.toState s).getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * 0) := by
      simp only [Result.toState, SymState.toState_getReg, nttZInit.res, RegFile.get, E.eval, BinOp.eval, hx19, BitVec.add_zero]
    have hu1_x6 : (nttZInit.res.toState s).getReg .x6 = 0xd000#64 := rfl
    have ru1 : RegsPreserved [.x5, .x6] s (nttZInit.res.toState s) := SymState.regsPreserved rfl s _
    have mu1 : ∀ a, (nttZInit.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
    generalize nttZInit.res.toState s = u1 at hz0 hu1_pc hu1_x5 hu1_x6 ru1 mu1
    obtain ⟨u2, hzl, hu2_pc, hu2_zero, ru2, mu2⟩ :=
      s54_ntt_zero_loop 512 0 u1 rfl (by decide) hu1_pc hu1_x5 hu1_x6
    -- 53..57 + 58..97: bit-reverse & twist
    have hr0' := symRun_safe_sound nttRevInit (CodeAt.sub codeAt_ht_tree 53 5 (by decide)) u2 hu2_pc trivial
    have hu3_pc : (nttRevInit.res.toState u2).pc = HT 58 := rfl
    have hu3_x21 : (nttRevInit.res.toState u2).getReg .x21 = BitVec.ofNat 64 0 := rfl
    have hu3_x22 : (nttRevInit.res.toState u2).getReg .x22 = 329#64 := rfl
    have hu3_pow : NatRegs (nttRevInit.res.toState u2) .x23 .x24 .x25 (2 ^ 0 % P_F) := ⟨rfl, rfl, rfl⟩
    have ru3 : RegsPreserved [.x21, .x22, .x23, .x24, .x25] u2 (nttRevInit.res.toState u2) := SymState.regsPreserved rfl u2 _
    have mu3 : ∀ a, (nttRevInit.res.toState u2).getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
    generalize nttRevInit.res.toState u2 = u3 at hr0' hu3_pc hu3_x21 hu3_x22 hu3_pow ru3 mu3
    have hco3 : ∀ i < 329, NatAt u3 (0x6000 + 32 * i)
        (if i < 0 then (co.getD i 0 * (2 ^ (c + 1)) ^ i) % P_F else (co.getD i 0 * (2 ^ c) ^ i) % P_F) := fun i hi => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact (hco i hi).of_memEq (fun k hk => by
        rw [mu3, mu2 _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), mu1])
    have hA3 : ∀ j < 512, NatAt u3 (0x9000 + 32 * j)
        (if reverseIndex 9 j < 0 then (co.getD (reverseIndex 9 j) 0 * (2 ^ c) ^ (reverseIndex 9 j)) % P_F else 0) := fun j hj => by
      simp only [Nat.not_lt_zero, ↓reduceIte]
      exact (hu2_zero j (Nat.zero_le _) hj).of_memEq (fun _ _ => mu3 _)
    obtain ⟨u4, strev, cyrev, hstrev, hcyrev, hsteps_rev, hu4_pc, hu4_co, hu4_A, ru4, mu4⟩ :=
      s54_ntt_rev_loop co c 329 0 u3 rfl (by decide) hu3_pc
        ((ru3 .x2 (by decide)).trans ((ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)))
        ((ru3 .x18 (by decide)).trans ((ru2 .x18 (by decide)).trans ((ru1 .x18 (by decide)).trans hx18)))
        ((ru3 .x19 (by decide)).trans ((ru2 .x19 (by decide)).trans ((ru1 .x19 (by decide)).trans hx19)))
        hu3_x21 hu3_x22 hu3_pow hco3 hA3
    -- 98..99 + 100..177: 9 DIT stages
    have hdit0 := symRun_safe_sound nttDitInit (CodeAt.sub codeAt_ht_tree 98 2 (by decide)) u4 hu4_pc trivial
    have hu5_pc : (nttDitInit.res.toState u4).pc = HT 100 := rfl
    have hu5_x21 : (nttDitInit.res.toState u4).getReg .x21 = BitVec.ofNat 64 (2 ^ 0) := rfl
    have hu5_x22 : (nttDitInit.res.toState u4).getReg .x22 = BitVec.ofNat 64 (8 - 0) := rfl
    have ru5 : RegsPreserved [.x21, .x22] u4 (nttDitInit.res.toState u4) := SymState.regsPreserved rfl u4 _
    have mu5 : ∀ a, (nttDitInit.res.toState u4).getMem a = u4.getMem a := SymState.memEq_of_nil rfl u4 _
    generalize nttDitInit.res.toState u4 = u5 at hdit0 hu5_pc hu5_x21 hu5_x22 ru5 mu5
    let a_c : Nat → ZMod P := fun k => if k < 329 then (co.getD k 0 : ZMod P) * ((2 : ZMod P) ^ c) ^ k else 0
    have hA5 : ∀ idx < 512, NatAt u5 (0x9000 + 32 * idx) (passes 9 (htRoot 3 : ZMod P) a_c 0 idx).val := fun idx hidx => by
      have h4 := (hu4_A idx hidx).of_memEq (fun _ _ => mu5 _)
      suffices heq : (if reverseIndex 9 idx < 329 then (co.getD (reverseIndex 9 idx) 0 * (2 ^ c) ^ reverseIndex 9 idx) % P_F else 0) =
          (passes 9 (htRoot 3 : ZMod P) a_c 0 idx).val by rw [← heq]; exact h4
      dsimp only [passes, a_c]
      split_ifs with hlt
      · have hc : ((((co.getD (reverseIndex 9 idx) 0 * (2 ^ c) ^ reverseIndex 9 idx) % P_F : Nat) : ZMod P)) =
            (co.getD (reverseIndex 9 idx) 0 : ZMod P) * ((2 : ZMod P) ^ c) ^ reverseIndex 9 idx := by
          rw [show (((co.getD (reverseIndex 9 idx) 0 * (2 ^ c) ^ reverseIndex 9 idx) % P_F : Nat) : ZMod P) =
              ((co.getD (reverseIndex 9 idx) 0 * (2 ^ c) ^ reverseIndex 9 idx : Nat) : ZMod P) from ZMod.natCast_mod _ P]
          push_cast; rfl
        rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt (show (co.getD (reverseIndex 9 idx) 0 * (2 ^ c) ^ reverseIndex 9 idx) % P_F < P from Nat.mod_lt _ (by decide))]
      · simp
    have hro5 : u5.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64) ∧
        u5.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64) := by
      have hkeep : ∀ a : Word, 0xfffff0 ≤ a.toNat → u5.getMem a = s.getMem a := fun a ha => by
        rw [mu5, mu4 a (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0xfffd00, 0xfffd30)) with rfl | rfl | rfl <;> omega),
          mu3, mu2 a (by intro r hr; simp at hr; subst hr; omega), mu1]
      exact ⟨(hkeep 0xfffff0#64 (by decide)).trans hr0, (hkeep 0xfffff8#64 (by decide)).trans hr1⟩
    obtain ⟨u6, stdit, cydit, hstdit, hcydit, hsteps_dit, hu6_pc, hu6_A, ru6, mu6⟩ :=
      s54_ntt_stages a_c 9 0 u5 rfl (by decide) hu5_pc
        ((ru5 .x2 (by decide)).trans ((ru4 .x2 (by decide)).trans ((ru3 .x2 (by decide)).trans ((ru2 .x2 (by decide)).trans ((ru1 .x2 (by decide)).trans hx2)))))
        ((ru5 .x19 (by decide)).trans ((ru4 .x19 (by decide)).trans ((ru3 .x19 (by decide)).trans ((ru2 .x19 (by decide)).trans ((ru1 .x19 (by decide)).trans hx19)))))
        hu5_x21 hu5_x22 hro5.1 hro5.2 hA5
    -- 178..181 + 182..191: copy to 0x10000
    have hout0 := symRun_safe_sound nttOutInit (CodeAt.sub codeAt_ht_tree 178 4 (by decide)) u6 hu6_pc trivial
    have hu7_pc : (nttOutInit.res.toState u6).pc = HT 182 := rfl
    have hu7_x5 : (nttOutInit.res.toState u6).getReg .x5 = BitVec.ofNat 64 (0x9000 + 32 * 0) := by
      simp only [Result.toState, SymState.toState_getReg, nttOutInit.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
      rw [ru6 .x19 (by decide), ru5 .x19 (by decide), ru4 .x19 (by decide), ru3 .x19 (by decide), ru2 .x19 (by decide), ru1 .x19 (by decide), hx19]
    have hu7_x6 : (nttOutInit.res.toState u6).getReg .x6 = 0xd000#64 := rfl
    have hu7_x7 : (nttOutInit.res.toState u6).getReg .x7 = 0x451c0#64 := rfl
    have ru7 : RegsPreserved [.x5, .x6, .x7] u6 (nttOutInit.res.toState u6) := SymState.regsPreserved rfl u6 _
    have mu7 : ∀ a, (nttOutInit.res.toState u6).getMem a = u6.getMem a := SymState.memEq_of_nil rfl u6 _
    generalize nttOutInit.res.toState u6 = u7 at hout0 hu7_pc hu7_x5 hu7_x6 hu7_x7 ru7 mu7
    have hu7_x20 : u7.getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * min (512 * c) 9064) :=
      (ru7 .x20 (by decide)).trans ((ru6 .x20 (by decide)).trans ((ru5 .x20 (by decide)).trans
        ((ru4 .x20 (by decide)).trans ((ru3 .x20 (by decide)).trans ((ru2 .x20 (by decide)).trans ((ru1 .x20 (by decide)).trans hx20))))))
    obtain ⟨u8, stout, cyout, hstout, hcyout, hsteps_out, hu8_pc, hu8_x20, hu8_nat, ru8, mu8⟩ :=
      s54_ntt_out_loop (fun j => polyAt (2 ^ c * htRoot 3 ^ j % P_F) co) 512 0 (min (512 * c) 9064) u7 rfl (by decide) (Nat.min_le_right _ _)
        hu7_pc hu7_x5 hu7_x6 hu7_x7 hu7_x20
        (fun j hj => by
          have h := (hu6_A j hj).of_memEq (fun _ _ => mu7 _)
          rwa [dit_eq_polyAt co hlen c j hj] at h)
    have hmin_eq : min (min (512 * c) 9064 + 512) 9064 = min (512 * (c + 1)) 9064 := by omega
    rw [hmin_eq] at hu8_x20
    -- 192..193: next coset
    have hu8_x8 : u8.getReg .x8 = BitVec.ofNat 64 c :=
      (ru8 .x8 (by decide)).trans ((ru7 .x8 (by decide)).trans ((ru6 .x8 (by decide)).trans ((ru5 .x8 (by decide)).trans
        ((ru4 .x8 (by decide)).trans ((ru3 .x8 (by decide)).trans ((ru2 .x8 (by decide)).trans ((ru1 .x8 (by decide)).trans hx8)))))))
    have hu8_x9 : u8.getReg .x9 = 18#64 :=
      (ru8 .x9 (by decide)).trans ((ru7 .x9 (by decide)).trans ((ru6 .x9 (by decide)).trans ((ru5 .x9 (by decide)).trans
        ((ru4 .x9 (by decide)).trans ((ru3 .x9 (by decide)).trans ((ru2 .x9 (by decide)).trans ((ru1 .x9 (by decide)).trans hx9)))))))
    have hnxt := symRun_safe_sound nttCosNext (CodeAt.sub codeAt_ht_tree 192 2 (by decide)) u8 hu8_pc trivial
    have hc1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := bv_add1 c
    have hu9_pc : (nttCosNext.res.toState u8).pc = if n = 0 then HT 194 else HT 46 := by
      simp only [Result.toState, SymState.toState_pc, nttCosNext.res, E.eval, CmpOp.eval, BinOp.eval,
        hu8_x8, hu8_x9, hc1, bv_ult_eq, bv_ofNat_toNat_of_lt (show c + 1 < 2 ^ 64 by omega),
        show (18#64 : Word).toNat = 18 from rfl]
      by_cases hn0 : n = 0
      · rw [if_pos hn0, decide_eq_false (by omega)]; decide
      · rw [if_neg hn0, decide_eq_true (by omega)]; decide
    have hu9_x8 : (nttCosNext.res.toState u8).getReg .x8 = BitVec.ofNat 64 (c + 1) := by
      simp only [Result.toState, SymState.toState_getReg, nttCosNext.res, RegFile.get, E.eval, BinOp.eval, hu8_x8, hc1]
    have ru9 : RegsPreserved [.x8] u8 (nttCosNext.res.toState u8) := SymState.regsPreserved rfl u8 _
    have mu9 : ∀ a, (nttCosNext.res.toState u8).getMem a = u8.getMem a := SymState.memEq_of_nil rfl u8 _
    generalize nttCosNext.res.toState u8 = u9 at hnxt hu9_pc hu9_x8 ru9 mu9
    have hstep_all := ((((((hz0.trans hzl).trans hr0').trans hsteps_rev).trans hdit0).trans hsteps_dit).trans hout0).trans (hsteps_out.trans hnxt)
    have hr9 : RegsPreserved ([.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] ++ s54Mm129Clob ++ s54AmClob ++ s54SmClob) s u9 := fun r hr =>
      (ru9 r (not_mem_sub (by decide) hr)).trans <| (ru8 r (not_mem_sub (by decide) hr)).trans <|
      (ru7 r (not_mem_sub (by decide) hr)).trans <| (ru6 r (not_mem_sub (by decide) hr)).trans <|
      (ru5 r (not_mem_sub (by decide) hr)).trans <| (ru4 r (not_mem_sub (by decide) hr)).trans <|
      (ru3 r (not_mem_sub (by decide) hr)).trans <| (ru2 r (not_mem_sub (by decide) hr)).trans <|
      ru1 r (not_mem_sub (by decide) hr)
    have hm9 : MemEqOutside [(0x6000, 0x8920), (0x9000, 0xd000), (0x10000 + 24 * min (512 * c) 9064, 0x451c0), (0xfffcb8, 0xfffd30)] s u9 := fun a ha => by
      have ha1 := ha (0x6000, 0x8920) (by simp)
      have ha2 := ha (0x9000, 0xd000) (by simp)
      have ha3 := ha (0x10000 + 24 * min (512 * c) 9064, 0x451c0) (by simp)
      have ha4 := ha (0xfffcb8, 0xfffd30) (by simp)
      rw [mu9, mu8 a (by intro r hr; simp at hr; subst hr; exact ha3), mu7,
        mu6 a (by intro r hr; rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl; exact ha2; exact ha4),
        mu5,
        mu4 a (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0xfffd00, 0xfffd30)) with rfl | rfl | rfl; exact ha1; exact ha2; omega),
        mu3, mu2 a (by intro r hr; simp at hr; subst hr; omega), mu1]
    have hthis_cos : ∀ idx, 512 * c ≤ idx → idx < 512 * (c + 1) → idx < 9064 →
        NatAt u9 (0x10000 + 24 * idx) (polyAt (2 ^ (idx / 512) * htRoot 3 ^ (idx % 512) % P_F) co) := fun idx hlo hhi hlt => by
      have hmin : min (512 * c) 9064 = 512 * c := Nat.min_eq_left (by omega)
      have hj : idx - 512 * c < 512 := by omega
      have hdiv : idx / 512 = c := by omega
      have hmod : idx % 512 = idx - 512 * c := by omega
      have h8 := (hu8_nat (idx - 512 * c) hj (by omega)).of_memEq (fun _ _ => mu9 _)
      rw [hmin, show 512 * c + (idx - 512 * c) = idx by omega, Nat.zero_add] at h8
      rwa [hdiv, hmod]
    cases n with
    | zero =>
      rw [if_pos rfl] at hu9_pc
      refine ⟨u9, _, _, by simp only [nttZInit.res, nttRevInit.res, nttDitInit.res, nttOutInit.res, nttCosNext.res]; omega,
        by simp only [nttZInit.res, nttRevInit.res, nttDitInit.res, nttOutInit.res, nttCosNext.res]; omega, hstep_all, hu9_pc,
        fun idx hlo hlt => hthis_cos idx hlo (by omega) hlt, hr9, hm9⟩
    | succ m =>
      rw [if_neg (by omega)] at hu9_pc
      have hco9 : ∀ i < 329, NatAt u9 (0x6000 + 32 * i) ((co.getD i 0 * (2 ^ (c + 1)) ^ i) % P_F) := fun i hi =>
        (hu4_co i hi).of_memEq (fun k hk => by
          rw [mu9, mu8 _ (by intro r hr; simp at hr; subst hr; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
            mu7, mu6 _ (by intro r hr; rcases (by simpa using hr : r = (0x9000, 0xd000) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl <;> (left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            mu5])
      obtain ⟨t, st_r, cy_r, hst_r, hcy_r, hsteps_r, ht_pc, hnat_r, hr_r, hm_r⟩ :=
        ih (c + 1) u9 (by omega) (by omega) hu9_pc
          ((hr9 .x2 (by decide)).trans hx2) hu9_x8 ((hr9 .x9 (by decide)).trans hx9)
          ((hr9 .x18 (by decide)).trans hx18) ((hr9 .x19 (by decide)).trans hx19)
          ((ru9 .x20 (by decide)).trans hu8_x20)
          ((hm9 0xfffff0#64 (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0x10000 + 24 * min (512 * c) 9064, 0x451c0) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl | rfl | rfl <;> (first | decide | (right; change 0x451c0 ≤ 0xfffff0; decide)))).trans hr0)
          ((hm9 0xfffff8#64 (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0x10000 + 24 * min (512 * c) 9064, 0x451c0) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl | rfl | rfl <;> (first | decide | (right; change 0x451c0 ≤ 0xfffff8; decide)))).trans hr1)
          hco9
      refine ⟨t, _, _, by simp only [nttZInit.res, nttRevInit.res, nttDitInit.res, nttOutInit.res, nttCosNext.res]; omega,
        by simp only [nttZInit.res, nttRevInit.res, nttDitInit.res, nttOutInit.res, nttCosNext.res]; omega, hstep_all.trans hsteps_r, ht_pc, ?_,
        hr9.trans hr_r (fun _ h => h) (fun _ h => h), fun a ha => by
          have ha1 := ha (0x6000, 0x8920) (by simp)
          have ha2 := ha (0x9000, 0xd000) (by simp)
          have ha3 := ha (0x10000 + 24 * min (512 * c) 9064, 0x451c0) (by simp)
          have ha4 := ha (0xfffcb8, 0xfffd30) (by simp)
          rw [hm_r a (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0x10000 + 24 * min (512 * (c + 1)) 9064, 0x451c0) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl | rfl | rfl; exact ha1; exact ha2; omega; exact ha4),
            hm9 a ha]⟩
      intro idx hlo hlt
      by_cases hltc : idx < 512 * (c + 1)
      · have hcur := hthis_cos idx hlo hltc hlt
        exact hcur.of_memEq (fun k hk => hm_r _ (by
          intro r hr
          rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0x10000 + 24 * min (512 * (c + 1)) 9064, 0x451c0) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl | rfl | rfl <;>
            (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
      · exact hnat_r idx (by omega) hlt

theorem s54_ht_ntt_safe (s : MachineState) (co : List Nat) (hlen : co.length = 329)
    (hpc : s.pc = HT 41) (hx2 : s.getReg .x2 = 0xfffd30#64) (hx3 : s.getReg .x3 = 0x1000#64)
    (hr0 : s.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64))
    (hr1 : s.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64))
    (hco : ∀ i < 329, NatAt s (0x6000 + 32 * i) (co.getD i 0)) :
    ∃ t steps cyc, steps ≤ 33000000 ∧ cyc ≤ 46000000 ∧
      SafeSteps s54KgImage s steps cyc t ∧
      t.pc = HT 194 ∧ t.getReg .x2 = 0xfffd30#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      (∀ lf < 412, ∀ ch < 22, NodeAt t (BitVec.ofNat 64 (0x10000 + 24 * (22 * lf + ch))) (startOf 3 co lf ch)) ∧
      MemEqOutside [(0x6000, 0x8920), (0x9000, 0xd000), (0x10000, 0x451c0), (0xfffcb8, 0xfffd30)] s t := by
  have hinit := symRun_safe_sound nttInit (CodeAt.sub codeAt_ht_tree 41 5 (by decide)) s hpc trivial
  have hu0_pc : (nttInit.res.toState s).pc = HT 46 := rfl
  have hu0_x8 : (nttInit.res.toState s).getReg .x8 = BitVec.ofNat 64 0 := rfl
  have hu0_x9 : (nttInit.res.toState s).getReg .x9 = 18#64 := rfl
  have hu0_x18 : (nttInit.res.toState s).getReg .x18 = 0x6000#64 := rfl
  have hu0_x19 : (nttInit.res.toState s).getReg .x19 = 0x9000#64 := rfl
  have hu0_x20 : (nttInit.res.toState s).getReg .x20 = BitVec.ofNat 64 (0x10000 + 24 * min (512 * 0) 9064) := rfl
  have ru0 : RegsPreserved [.x8, .x9, .x18, .x19, .x20] s (nttInit.res.toState s) := SymState.regsPreserved rfl s _
  have mu0 : ∀ a, (nttInit.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  generalize nttInit.res.toState s = u0 at hinit hu0_pc hu0_x8 hu0_x9 hu0_x18 hu0_x19 hu0_x20 ru0 mu0
  have hco0 : ∀ i < 329, NatAt u0 (0x6000 + 32 * i) ((co.getD i 0 * (2 ^ 0) ^ i) % P_F) := fun i hi => by
    have h1 := (hco i hi).of_memEq (fun _ _ => mu0 _)
    simp only [pow_zero, one_pow, Nat.mul_one, Nat.mod_eq_of_lt h1.1]
    exact h1
  obtain ⟨t, st, cy, hst, hcy, hsteps, ht_pc, hnat, hrt, hmt⟩ :=
    s54_ntt_cosets co hlen 18 0 u0 rfl (by decide) hu0_pc
      ((ru0 .x2 (by decide)).trans hx2) hu0_x8 hu0_x9 hu0_x18 hu0_x19 hu0_x20
      ((mu0 _).trans hr0) ((mu0 _).trans hr1) hco0
  refine ⟨t, _, _, by simp only [nttInit.res]; omega, by simp only [nttInit.res]; omega, hinit.trans hsteps, ht_pc,
    (hrt .x2 (by decide)).trans ((ru0 .x2 (by decide)).trans hx2),
    (hrt .x3 (by decide)).trans ((ru0 .x3 (by decide)).trans hx3), ?_,
    fun a ha => (hmt a (by simpa using ha)).trans (mu0 a)⟩
  intro lf hlf ch hch
  have hidx : 22 * lf + ch < 9064 := by omega
  have h1 := hnat (22 * lf + ch) (Nat.zero_le _) hidx
  have hpt : 2 ^ ((22 * lf + ch) / 512) * htRoot 3 ^ ((22 * lf + ch) % 512) % P_F = htPoint 3 lf ch := by
    unfold htPoint htL htSize; simp only [Nat.mul_comm lf 22]; rfl
  rw [hpt] at h1
  exact h1.toNodeAt

/-! ### 4. `CODE_run_fold_chain` (`86w @ 0x1798`) — 3-Tier Pair Staging & 42-Step Chain Walk -/

shrincs_block rfcDisp0     := symRun {} ((CODE_run_fold_chain.drop  0).take  3) (RFC  0)  6
shrincs_block rfcDisp13    := symRun {} ((CODE_run_fold_chain.drop  3).take  1) (RFC  3)  4
shrincs_block rfcSet13     := symRun {} ((CODE_run_fold_chain.drop  4).take  6) (RFC  4) 10
shrincs_block rfcDisp17    := symRun {} ((CODE_run_fold_chain.drop 10).take  2) (RFC 10)  4
shrincs_block rfcSet17     := symRun {} ((CODE_run_fold_chain.drop 12).take  6) (RFC 12) 10
shrincs_block rfcDisp19    := symRun {} ((CODE_run_fold_chain.drop 18).take  2) (RFC 18)  4
shrincs_block rfcSet19     := symRun {} ((CODE_run_fold_chain.drop 20).take  5) (RFC 20) 10
shrincs_block rfcPairHi    := symRun {} ((CODE_run_fold_chain.drop 25).take  3) (RFC 25)  6
shrincs_block rfcPairW0    := symRun {} ((CODE_run_fold_chain.drop 28).take  2) (RFC 28)  4
shrincs_block rfcPairW1    := symRun {} ((CODE_run_fold_chain.drop 30).take  2) (RFC 30)  4
shrincs_block rfcPairW2    := symRun {} ((CODE_run_fold_chain.drop 32).take  2) (RFC 32)  4
shrincs_block rfcPairW3    := symRun {} ((CODE_run_fold_chain.drop 34).take  2) (RFC 34)  4
shrincs_block rfcPairNxt   := symRun {} ((CODE_run_fold_chain.drop 36).take  5) (RFC 36)  8
shrincs_block rfcPtrHi     := symRun {} ((CODE_run_fold_chain.drop 41).take  7) (RFC 41) 10
shrincs_block rfcPtrLo     := symRun {} ((CODE_run_fold_chain.drop 48).take  1) (RFC 48)  4
shrincs_block rfcLoopInit  := symRun {} ((CODE_run_fold_chain.drop 49).take  9) (RFC 49) 12
shrincs_block rfcStepPre   := symRun {} ((CODE_run_fold_chain.drop 58).take  2) (RFC 58)  4
shrincs_block rfcDec17     := symRun {} ((CODE_run_fold_chain.drop 61).take  1) (RFC 61)  4
shrincs_block rfcStepStore := symRun {} ((CODE_run_fold_chain.drop 62).take  7) (RFC 62) 10
shrincs_block rfcStepPost  := symRun {} ((CODE_run_fold_chain.drop 70).take 12) (RFC 70) 16
shrincs_block rfcRet       := symRun {} ((CODE_run_fold_chain.drop 82).take  3) (RFC 82)  6

private def hiBitsOf (v : S54F.Table) : Nat → Nat
  | 0 => 0
  | c + 1 => hiBitsOf v c ||| (nodeHiBit (v c 42) <<< c)

private theorem hiBitsOf_lt (v : S54F.Table) (c : Nat) : hiBitsOf v c < 2 ^ c := by
  induction c with
  | zero => simp [hiBitsOf]
  | succ c ih =>
    rw [hiBitsOf, Nat.shiftLeft_eq]
    have hbit := nodeHiBit_lt2 (v c 42)
    have h1 : nodeHiBit (v c 42) * 2 ^ c < 2 ^ (c + 1) := by
      rw [pow_succ]
      rcases (by omega : nodeHiBit (v c 42) = 0 ∨ nodeHiBit (v c 42) = 1) with h | h <;>
        (rw [h]; have := Nat.one_le_two_pow (n := c); omega)
    exact Nat.or_lt_two_pow (ih.trans (Nat.pow_lt_pow_right (by decide) (by omega))) h1

private theorem hiBitsOf_testBit (v : S54F.Table) (c k : Nat) :
    (hiBitsOf v c).testBit k = (decide (k < c) && (nodeHiBit (v k 42)).testBit 0) := by
  induction c with
  | zero => simp [hiBitsOf]
  | succ c ih =>
    rw [hiBitsOf, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
    by_cases hkc : k < c
    · have h1 : decide (k < c + 1) = true := decide_eq_true (by omega)
      have h2 : decide (k < c) = true := decide_eq_true hkc
      have h3 : decide (c ≤ k) = false := decide_eq_false (by omega)
      rw [h1, h2, h3]; simp only [Bool.true_and, Bool.false_and, Bool.or_false]
    · by_cases hkeq : k = c
      · subst hkeq
        simp [Nat.sub_self]
      · have h1 : decide (k < c + 1) = false := decide_eq_false (by omega)
        have h2 : decide (k < c) = false := decide_eq_false hkc
        have h3 : k - c ≥ 1 := by omega
        have hbit : (nodeHiBit (v c 42)).testBit (k - c) = false := by
          have := nodeHiBit_lt2 (v c 42)
          exact Nat.testBit_eq_false_of_lt (by
            have hpow : 2 ≤ 2 ^ (k - c) := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (k - c) := Nat.pow_le_pow_right (by decide) h3
            omega)
        rw [h1, h2, hbit]; simp only [Bool.false_and, Bool.and_false, Bool.or_false]

private theorem hiBit_testBit0 (x : Node) : (nodeHiBit x).testBit 0 = decide (nodeHiBit x = 1) := by
  have := nodeHiBit_lt2 x
  rcases (by omega : nodeHiBit x = 0 ∨ nodeHiBit x = 1) with h | h <;> rw [h] <;> decide

private theorem hiBitsOf_pair2 (v : S54F.Table) (c k : Nat) (hk : k < c) :
    ((hiBitsOf v c >>> k) &&& 3) =
      nodeHiBit (v k 42) + 2 * (if k + 1 < c then nodeHiBit (v (k + 1) 42) else 0) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  have hb0 := nodeHiBit_lt2 (v k 42)
  have hb1 : (if k + 1 < c then nodeHiBit (v (k + 1) 42) else 0) < 2 := by
    split_ifs; exact nodeHiBit_lt2 _; decide
  rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with rfl | rfl | hb2
  · rw [hiBitsOf_testBit, Nat.add_zero, decide_eq_true hk, Bool.true_and, hiBit_testBit0]
    simp only [show (3 : Nat).testBit 0 = true from rfl, Bool.and_true]
    generalize nodeHiBit (v k 42) = x at hb0 ⊢
    generalize (if k + 1 < c then nodeHiBit (v (k + 1) 42) else 0) = y at hb1 ⊢
    interval_cases x <;> interval_cases y <;> decide
  · rw [hiBitsOf_testBit, show (3 : Nat).testBit 1 = true from rfl, Bool.and_true]
    by_cases hk1 : k + 1 < c
    · rw [decide_eq_true hk1, Bool.true_and, if_pos hk1, hiBit_testBit0]
      rw [if_pos hk1] at hb1
      generalize nodeHiBit (v k 42) = x at hb0 ⊢
      generalize nodeHiBit (v (k + 1) 42) = y at hb1 ⊢
      interval_cases x <;> interval_cases y <;> decide
    · rw [decide_eq_false hk1, Bool.false_and, if_neg hk1, Nat.mul_zero, Nat.add_zero]
      generalize nodeHiBit (v k 42) = x at hb0 ⊢
      interval_cases x <;> decide
  · have h3 : (3 : Nat).testBit b = false := Nat.testBit_eq_false_of_lt (by
      calc 3 < 2 ^ 2 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2)
    have hsum : nodeHiBit (v k 42) + 2 * (if k + 1 < c then nodeHiBit (v (k + 1) 42) else 0) < 2 ^ b := by
      have : 4 ≤ 2 ^ b := by calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
      omega
    rw [h3, Bool.and_false, Nat.testBit_eq_false_of_lt hsum]

private theorem hiBitsOf_top3 (v : S54F.Table) :
    hiBitsOf v 22 >>> 19 = hiMaskOf (Survive.Fold91.row91 3 |>.roots v) := by
  have hroots : (Survive.Fold91.row91 3).roots v = [v 19 42, v 20 42, v 21 42] := rfl
  rw [hroots]
  have hm : hiMaskOf [v 19 42, v 20 42, v 21 42] =
      nodeHiBit (v 19 42) + 2 * nodeHiBit (v 20 42) + 4 * nodeHiBit (v 21 42) := by
    simp [hiMaskOf]; ring
  rw [hm]
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_shiftRight, hiBitsOf_testBit]
  have h19 := nodeHiBit_lt2 (v 19 42)
  have h20 := nodeHiBit_lt2 (v 20 42)
  have h21 := nodeHiBit_lt2 (v 21 42)
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | rfl | hb3
  · rw [decide_eq_true (by decide), Bool.true_and, hiBit_testBit0]
    generalize nodeHiBit (v 19 42) = a at h19 ⊢; generalize nodeHiBit (v 20 42) = c at h20 ⊢; generalize nodeHiBit (v 21 42) = d at h21 ⊢
    interval_cases a <;> interval_cases c <;> interval_cases d <;> decide
  · rw [decide_eq_true (by decide), Bool.true_and, hiBit_testBit0]
    generalize nodeHiBit (v 19 42) = a at h19 ⊢; generalize nodeHiBit (v 20 42) = c at h20 ⊢; generalize nodeHiBit (v 21 42) = d at h21 ⊢
    interval_cases a <;> interval_cases c <;> interval_cases d <;> decide
  · rw [decide_eq_true (by decide), Bool.true_and, hiBit_testBit0]
    generalize nodeHiBit (v 19 42) = a at h19 ⊢; generalize nodeHiBit (v 20 42) = c at h20 ⊢; generalize nodeHiBit (v 21 42) = d at h21 ⊢
    interval_cases a <;> interval_cases c <;> interval_cases d <;> decide
  · rw [decide_eq_false (by omega), Bool.false_and]
    have hlt : nodeHiBit (v 19 42) + 2 * nodeHiBit (v 20 42) + 4 * nodeHiBit (v 21 42) < 2 ^ b := by
      have : 8 ≤ 2 ^ b := by calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
      omega
    exact (Nat.testBit_eq_false_of_lt hlt).symm

private theorem paddedFoldTable_row91_3_len : (paddedFoldTable (row91 3)).length = 1552 := by
  rw [← ShrincsGolfCandidate.S2769.Machine.FoldGen.tabWords_odd3,
    ShrincsGolfCandidate.S2769.Machine.FoldGen.wordsLE_length',
    ShrincsGolfCandidate.S2769.Machine.FoldGen.pairWords_length,
    ShrincsGolfCandidate.S2769.Machine.FoldGen.tabCells_length _ _ _ (by decide)]
  rfl

private theorem dataAt_row91_3_keep {s t : MachineState} {base : Nat}
    (hro : DataAt (paddedFoldTable (row91 3)) base s)
    (hm : ∀ i, 8 * i < 1552 → t.getMem (BitVec.ofNat 64 (base + 8 * i)) = s.getMem (BitVec.ofNat 64 (base + 8 * i))) :
    DataAt (paddedFoldTable (row91 3)) base t := fun i hi =>
  (hm i (paddedFoldTable_row91_3_len ▸ hi)).trans (hro i hi)

private theorem bv_sub_ofNat_eq {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem getHalfword_mem_shift (s : MachineState) (p d : Word)
    (hbo : byteOffset (p + d) = byteOffset p)
    (hal : alignToDword (p + d) - d = alignToDword p) :
    ({ s with mem := fun a => s.getMem (a - d) } : MachineState).getHalfword (p + d) =
      s.getHalfword p := by
  unfold MachineState.getHalfword MachineState.getMem
  dsimp only
  rw [hbo, hal]

/-- `lhu` from our unpacked fold table at `0x3900` equals `sourceAt (row91 3) c st`. -/
private theorem s54_fold_lhu {s : MachineState}
    (ro : DataAt (paddedFoldTable (Survive.Fold91.row91 3)) 0x3900 s) {c st n : Nat}
    (hc : c < 22) (lo : 13 ≤ c) (height : st + (n + 1) = 42) :
    let ptr := BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (n + 1) * 4)
    safeAccessValid ptr 2 = true ∧
    (s.getHalfword ptr).zeroExtend 64 = BitVec.ofNat 64 (Survive.Fold91.sourceAt (Survive.Fold91.row91 3) c st) ∧
    ptr + 18446744073709551612#64 = BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + n * 4) := by
  intro ptr
  have htb3 : Survive.Fold91.tabBase 3 = 0xff3c90 := rfl
  let Δ : Word := BitVec.ofNat 64 0xff0390
  have hptr_toNat : ptr.toNat = 0x3900 + (c - 13) * 172 + (n + 1) * 4 := by
    clear ro; exact bv_ofNat_toNat_of_lt (by omega)
  have hptrΔ_eq : ptr + Δ = BitVec.ofNat 64 (0xff3c90 + (c - 13) * 172 + (n + 1) * 4) := by
    clear ro
    rw [show ptr + Δ = BitVec.ofNat 64 ((0x3900 + (c - 13) * 172 + (n + 1) * 4) + 0xff0390) from bv_ofNat_add _ _]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hptrΔ_toNat : (ptr + Δ).toNat = 0xff3c90 + (c - 13) * 172 + (n + 1) * 4 := by
    clear ro; rw [hptrΔ_eq, bv_ofNat_toNat_of_lt (by omega)]
  have hptr_eq : Survive.Fold91.pointerBase (Survive.Fold91.tabBase 3) 3 c (n + 1) = ptr + Δ := by
    clear ro
    rw [hptrΔ_eq]
    unfold Survive.Fold91.pointerBase Survive.Fold91.tabOffset
    rw [htb3, show (Survive.Fold91.row91 3).plain = 13 from rfl,
      show htW ((3 : Fin 4) : Nat) = 43 from rfl]
    exact congrArg (BitVec.ofNat 64) (by omega)
  let s' : MachineState := { s with mem := fun a => s.getMem (a - Δ) }
  have hro' : DataAt (paddedFoldTable (Survive.Fold91.row91 3)) (Survive.Fold91.tabBase 3) s' := by
    intro i hi
    have hi' : 8 * i < 1552 := paddedFoldTable_row91_3_len ▸ hi
    have hsub : BitVec.ofNat 64 (Survive.Fold91.tabBase 3 + 8 * i) - Δ = BitVec.ofNat 64 (0x3900 + 8 * i) := by
      clear hi ro
      rw [htb3, bv_sub_ofNat_eq (by omega) (by omega)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    exact (congrArg s.getMem hsub).trans (ro i hi)
  have hlu := Survive.Fold91.lookup_source_base 3 (Survive.Fold91.tabBounds 3) hro' (by exact hc) lo
    (show st + (n + 1) = (Survive.Fold91.row91 3).top c from height)
  have hbo : byteOffset (ptr + Δ) = byteOffset ptr := by
    clear ro hro' hlu
    rw [byteOffset_eq, byteOffset_eq, hptrΔ_toNat, hptr_toNat]; omega
  have hΔ : Δ.toNat = 0xff0390 := bv_ofNat_toNat_of_lt (by decide)
  have hal : alignToDword (ptr + Δ) - Δ = alignToDword ptr := by
    clear ro hro' hlu
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, alignToDword_toNat, alignToDword_toNat, hptrΔ_toNat, hptr_toNat, hΔ]
    omega
  have hhw : s'.getHalfword (ptr + Δ) = s.getHalfword ptr :=
    getHalfword_mem_shift s ptr Δ hbo hal
  refine ⟨safeAccessValid_of_nat ptr 2
      (by clear ro hro' hlu; rw [hptr_toNat]; unfold MEMORY_BYTES; omega)
      (by clear ro hro' hlu; rw [hptr_toNat]; omega)
      (.inl (by clear ro hro' hlu; rw [hptr_toNat]; unfold VM_LO; omega)),
    by rw [← hhw, ← hptr_eq]; exact hlu.2.1, ?_⟩
  clear ro hro' hlu
  have hadd : ptr = BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + n * 4) + 4#64 := by
    rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
  rw [hadd, BitVec.add_assoc, show (4#64 : Word) + 18446744073709551612#64 = 0#64 by decide, BitVec.add_zero]

/-- Loop `25..40` of `CODE_run_fold_chain`: copies `cnt` pair blocks starting at pair `p0`
from chain-end slots `k0, k0+1, ...` (`1552 + 16*k` off `x3 = 0x1000`) to `pairA p0, ...`. -/
private theorem s54_rfc_stage_pairs (v : S54F.Table) (c : Nat) (hc : c ≤ 22) (cnt : Nat) :
    ∀ (p0 k0 : Nat) (s : MachineState),
      p0 + cnt ≤ 10 → cnt > 0 → k0 + 2 * cnt ≤ 20 →
      s.pc = RFC 25 →
      s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * k0) →
      s.getReg .x7 = BitVec.ofNat 64 (pairA p0) →
      s.getReg .x30 = BitVec.ofNat 64 (hiBitsOf v c >>> k0) →
      s.getReg .x29 = BitVec.ofNat 64 cnt →
      (∀ k, k0 ≤ k → k < k0 + 2 * cnt →
        Survive.Fold91.lowAt s (0x1610 + 16 * k) (if k < c then v k 42 else 0)) →
      ∃ t, SafeSteps s54KgImage s (16 * cnt) (16 * cnt) t ∧
        t.pc = RFC 41 ∧
        (∀ j < cnt,
          let k := k0 + 2 * j
          t.getMem (BitVec.ofNat 64 (pairA (p0 + j))) =
            Survive.Fold91.upperPair (if k < c then v k 42 else 0) (if k + 1 < c then v (k + 1) 42 else 0) ∧
          Survive.Fold91.lowAt t (pairA (p0 + j) + 40) (if k < c then v k 42 else 0) ∧
          Survive.Fold91.lowAt t (pairA (p0 + j) + 56) (if k + 1 < c then v (k + 1) 42 else 0)) ∧
        RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(pairA p0, pairA (p0 + cnt))] s t ∧
        (∀ p < 10, t.getMem (BitVec.ofNat 64 (pairA p + 16)) = s.getMem (BitVec.ofNat 64 (pairA p + 16))) := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  induction cnt with
  | zero => intro _ _ _ _ h; omega
  | succ cnt ih =>
    intro p0 k0 s hp0 _ hk0 hpc hx28 hx7 hx30 hx29 hslots
    have hlo : ∀ {a : Nat}, a % 8 = 0 → a + 8 ≤ 0x4000 → safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
      fun h8 hhi => safeAccessValid_of_align8 h8 (by omega) (.inl (by omega))
    -- 25..27: store hi word at 0(x7)
    have hhi := symRun_safe_sound rfcPairHi (CodeAt.sub codeAt_run_fold_chain 25 3 (by decide)) s hpc (by
      simp only [Result.obligsSafe, rfcPairHi.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx7, BitVec.add_zero]
      exact hlo (by unfold pairA; omega) (by unfold pairA; omega))
    obtain ⟨u1, hu1_eq⟩ : ∃ u, u = rfcPairHi.res.toState s := ⟨_, rfl⟩
    rw [← hu1_eq] at hhi
    have hu1_pc : u1.pc = RFC 28 := hu1_eq ▸ rfl
    have hu1_rp : RegsPreserved [.x31] s u1 := fun r hr => hu1_eq ▸ SymState.regsPreserved rfl s _ r hr
    have hu1_x7 : u1.getReg .x7 = BitVec.ofNat 64 (pairA p0) := (hu1_rp .x7 (by decide)).trans hx7
    have hu1_x28 : u1.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * k0) := (hu1_rp .x28 (by decide)).trans hx28
    have hu1_getMem : ∀ a, u1.getMem a = if a = BitVec.ofNat 64 (pairA p0) then
        ((BitVec.ofNat 64 (hiBitsOf v c >>> k0) &&& 3#64) <<< 41) else s.getMem a := fun a => by
      rw [hu1_eq]
      simp only [Result.toState, SymState.toState_getMem, rfcPairHi.res, memEval_cons, memEval_nil,
        Addr.eval, E.eval, BinOp.eval, hx7, hx30, BitVec.add_zero]; rfl
    -- 28..35: four 2-insn copy steps (1552..1576 off x28 -> 40..64 off x7)
    have ha28_0 : BitVec.ofNat 64 (0x1000 + 16 * k0) + 1552#64 = BitVec.ofNat 64 (0x1610 + 16 * k0) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have ha28_1 : BitVec.ofNat 64 (0x1000 + 16 * k0) + 1560#64 = BitVec.ofNat 64 (0x1610 + 16 * k0 + 8) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have ha28_2 : BitVec.ofNat 64 (0x1000 + 16 * k0) + 1568#64 = BitVec.ofNat 64 (0x1610 + 16 * (k0 + 1)) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have ha28_3 : BitVec.ofNat 64 (0x1000 + 16 * k0) + 1576#64 = BitVec.ofNat 64 (0x1610 + 16 * (k0 + 1) + 8) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have ha7_0 : BitVec.ofNat 64 (pairA p0) + 40#64 = BitVec.ofNat 64 (pairA p0 + 40) := bv_ofNat_add _ 40
    have ha7_1 : BitVec.ofNat 64 (pairA p0) + 48#64 = BitVec.ofNat 64 (pairA p0 + 48) := bv_ofNat_add _ 48
    have ha7_2 : BitVec.ofNat 64 (pairA p0) + 56#64 = BitVec.ofNat 64 (pairA p0 + 56) := bv_ofNat_add _ 56
    have ha7_3 : BitVec.ofNat 64 (pairA p0) + 64#64 = BitVec.ofNat 64 (pairA p0 + 64) := bv_ofNat_add _ 64
    have hw0 := symRun_safe_sound rfcPairW0 (CodeAt.sub codeAt_run_fold_chain 28 2 (by decide)) u1 hu1_pc (by
      simp only [Result.obligsSafe, rfcPairW0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu1_x28, hu1_x7, ha28_0, ha7_0]
      exact ⟨hlo (by unfold pairA; omega) (by unfold pairA; omega), hlo (by omega) (by omega)⟩)
    obtain ⟨u2, hu2_eq⟩ : ∃ u, u = rfcPairW0.res.toState u1 := ⟨_, rfl⟩
    rw [← hu2_eq] at hw0
    have hu2_pc : u2.pc = RFC 30 := hu2_eq ▸ rfl
    have hu2_rp : RegsPreserved [.x31] u1 u2 := fun r hr => hu2_eq ▸ SymState.regsPreserved rfl u1 _ r hr
    have hu2_x28 : u2.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * k0) := (hu2_rp .x28 (by decide)).trans hu1_x28
    have hu2_x7 : u2.getReg .x7 = BitVec.ofNat 64 (pairA p0) := (hu2_rp .x7 (by decide)).trans hu1_x7
    have hw1 := symRun_safe_sound rfcPairW1 (CodeAt.sub codeAt_run_fold_chain 30 2 (by decide)) u2 hu2_pc (by
      simp only [Result.obligsSafe, rfcPairW1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu2_x28, hu2_x7, ha28_1, ha7_1]
      exact ⟨hlo (by unfold pairA; omega) (by unfold pairA; omega), hlo (by omega) (by omega)⟩)
    obtain ⟨u3, hu3_eq⟩ : ∃ u, u = rfcPairW1.res.toState u2 := ⟨_, rfl⟩
    rw [← hu3_eq] at hw1
    have hu3_pc : u3.pc = RFC 32 := hu3_eq ▸ rfl
    have hu3_rp : RegsPreserved [.x31] u2 u3 := fun r hr => hu3_eq ▸ SymState.regsPreserved rfl u2 _ r hr
    have hu3_x28 : u3.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * k0) := (hu3_rp .x28 (by decide)).trans hu2_x28
    have hu3_x7 : u3.getReg .x7 = BitVec.ofNat 64 (pairA p0) := (hu3_rp .x7 (by decide)).trans hu2_x7
    have hw2 := symRun_safe_sound rfcPairW2 (CodeAt.sub codeAt_run_fold_chain 32 2 (by decide)) u3 hu3_pc (by
      simp only [Result.obligsSafe, rfcPairW2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu3_x28, hu3_x7, ha28_2, ha7_2]
      exact ⟨hlo (by unfold pairA; omega) (by unfold pairA; omega), hlo (by omega) (by omega)⟩)
    obtain ⟨u4, hu4_eq⟩ : ∃ u, u = rfcPairW2.res.toState u3 := ⟨_, rfl⟩
    rw [← hu4_eq] at hw2
    have hu4_pc : u4.pc = RFC 34 := hu4_eq ▸ rfl
    have hu4_rp : RegsPreserved [.x31] u3 u4 := fun r hr => hu4_eq ▸ SymState.regsPreserved rfl u3 _ r hr
    have hu4_x28 : u4.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * k0) := (hu4_rp .x28 (by decide)).trans hu3_x28
    have hu4_x7 : u4.getReg .x7 = BitVec.ofNat 64 (pairA p0) := (hu4_rp .x7 (by decide)).trans hu3_x7
    have hw3 := symRun_safe_sound rfcPairW3 (CodeAt.sub codeAt_run_fold_chain 34 2 (by decide)) u4 hu4_pc (by
      simp only [Result.obligsSafe, rfcPairW3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu4_x28, hu4_x7, ha28_3, ha7_3]
      exact ⟨hlo (by unfold pairA; omega) (by unfold pairA; omega), hlo (by omega) (by omega)⟩)
    obtain ⟨u5, hu5_eq⟩ : ∃ u, u = rfcPairW3.res.toState u4 := ⟨_, rfl⟩
    rw [← hu5_eq] at hw3
    have hu5_pc : u5.pc = RFC 36 := hu5_eq ▸ rfl
    have hu5_rp : RegsPreserved [.x31] u4 u5 := fun r hr => hu5_eq ▸ SymState.regsPreserved rfl u4 _ r hr
    have hu5_all_rp : RegsPreserved [.x31] s u5 := fun r hr =>
      (hu5_rp r hr).trans ((hu4_rp r hr).trans ((hu3_rp r hr).trans ((hu2_rp r hr).trans (hu1_rp r hr))))
    have hu5_x28 : u5.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * k0) := (hu5_all_rp .x28 (by decide)).trans hx28
    have hu5_x7 : u5.getReg .x7 = BitVec.ofNat 64 (pairA p0) := (hu5_all_rp .x7 (by decide)).trans hx7
    have hu5_x30 : u5.getReg .x30 = BitVec.ofNat 64 (hiBitsOf v c >>> k0) := (hu5_all_rp .x30 (by decide)).trans hx30
    have hu5_x29 : u5.getReg .x29 = BitVec.ofNat 64 (cnt + 1) := (hu5_all_rp .x29 (by decide)).trans hx29
    -- 36..40: update loop vars & branch
    have hnxt := symRun_safe_sound rfcPairNxt (CodeAt.sub codeAt_run_fold_chain 36 5 (by decide)) u5 hu5_pc trivial
    obtain ⟨u6, hu6_eq⟩ : ∃ u, u = rfcPairNxt.res.toState u5 := ⟨_, rfl⟩
    rw [← hu6_eq] at hnxt
    have hsteps1 : SafeSteps s54KgImage s 16 16 u6 :=
      SafeSteps.of_eq (((((hhi.trans hw0).trans hw1).trans hw2).trans hw3).trans hnxt)
        (by simp only [rfcPairHi.res, rfcPairW0.res, rfcPairW1.res, rfcPairW2.res, rfcPairW3.res, rfcPairNxt.res])
        (by simp only [rfcPairHi.res, rfcPairW0.res, rfcPairW1.res, rfcPairW2.res, rfcPairW3.res, rfcPairNxt.res])
    have hu6_mem : ∀ a : Word, u6.getMem a =
        if a = BitVec.ofNat 64 (pairA p0 + 64) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * (k0 + 1) + 8))
        else if a = BitVec.ofNat 64 (pairA p0 + 56) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * (k0 + 1)))
        else if a = BitVec.ofNat 64 (pairA p0 + 48) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * k0 + 8))
        else if a = BitVec.ofNat 64 (pairA p0 + 40) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * k0))
        else if a = BitVec.ofNat 64 (pairA p0) then ((BitVec.ofNat 64 (hiBitsOf v c >>> k0) &&& 3#64) <<< 41)
        else s.getMem a := by
      have hne_s : ∀ {x y : Nat}, x < 0x2000 → 0x3600 ≤ y → y < 0x4000 →
          BitVec.ofNat 64 x ≠ BitVec.ofNat 64 y := fun hx hy1 hy2 =>
        Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)
      have hm2 : ∀ a, u2.getMem a = if a = BitVec.ofNat 64 (pairA p0 + 40) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * k0)) else u1.getMem a := fun a => by
        rw [hu2_eq]
        simp only [Result.toState, SymState.toState_getMem, rfcPairW0.res, memEval_cons, memEval_nil,
          Addr.eval, E.eval, BinOp.eval, hu1_x28, hu1_x7, ha28_0, ha7_0, hu1_getMem]
        rw [if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega))]
      have hm3 : ∀ a, u3.getMem a = if a = BitVec.ofNat 64 (pairA p0 + 48) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * k0 + 8)) else u2.getMem a := fun a => by
        rw [hu3_eq]
        simp only [Result.toState, SymState.toState_getMem, rfcPairW1.res, memEval_cons, memEval_nil,
          Addr.eval, E.eval, BinOp.eval, hu2_x28, hu2_x7, ha28_1, ha7_1, hm2, hu1_getMem]
        rw [if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega))]
      have hm4 : ∀ a, u4.getMem a = if a = BitVec.ofNat 64 (pairA p0 + 56) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * (k0 + 1))) else u3.getMem a := fun a => by
        rw [hu4_eq]
        simp only [Result.toState, SymState.toState_getMem, rfcPairW2.res, memEval_cons, memEval_nil,
          Addr.eval, E.eval, BinOp.eval, hu3_x28, hu3_x7, ha28_2, ha7_2, hm3, hm2, hu1_getMem]
        rw [if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega))]
      have hm5 : ∀ a, u5.getMem a = if a = BitVec.ofNat 64 (pairA p0 + 64) then s.getMem (BitVec.ofNat 64 (0x1610 + 16 * (k0 + 1) + 8)) else u4.getMem a := fun a => by
        rw [hu5_eq]
        simp only [Result.toState, SymState.toState_getMem, rfcPairW3.res, memEval_cons, memEval_nil,
          Addr.eval, E.eval, BinOp.eval, hu4_x28, hu4_x7, ha28_3, ha7_3, hm4, hm3, hm2, hu1_getMem]
        rw [if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (hne_s (by omega) (by unfold pairA; omega) (by unfold pairA; omega))]
      intro a
      have hm6 : u6.getMem a = u5.getMem a := hu6_eq ▸ rfl
      rw [hm6, hm5, hm4, hm3, hm2, hu1_getMem]
    have hhi_eq : ((BitVec.ofNat 64 (hiBitsOf v c >>> k0) &&& 3#64) <<< 41) =
        Survive.Fold91.upperPair (if k0 < c then v k0 42 else 0) (if k0 + 1 < c then v (k0 + 1) 42 else 0) := by
      have hmask : (BitVec.ofNat 64 (hiBitsOf v c >>> k0) &&& 3#64) =
          BitVec.ofNat 64 ((hiBitsOf v c >>> k0) &&& 3) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
        have h3 : 3 % 2 ^ 64 = 3 := by decide
        rw [h3, Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (by decide)),
          show (hiBitsOf v c >>> k0) % 2 ^ 64 &&& 3 = (hiBitsOf v c >>> k0) &&& 3 by
            apply Nat.eq_of_testBit_eq; intro b; simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
            by_cases hb : b < 64
            · simp [hb]
            · have : (3 : Nat).testBit b = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 3 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [this]]
      rw [hmask]
      by_cases hkc : k0 < c
      · rw [if_pos hkc, hiBitsOf_pair2 v c k0 hkc]
        have h0 := nodeHiBit_lt2 (v k0 42)
        have h1 : nodeHiBit (if k0 + 1 < c then v (k0 + 1) 42 else 0) =
            if k0 + 1 < c then nodeHiBit (v (k0 + 1) 42) else 0 := by
          split_ifs <;> rfl
        rw [Survive.Fold91.upperPair, h1]
        have hb1 : (if k0 + 1 < c then nodeHiBit (v (k0 + 1) 42) else 0) < 2 := by
          split_ifs; exact nodeHiBit_lt2 _; decide
        generalize nodeHiBit (v k0 42) = x at h0 ⊢
        generalize (if k0 + 1 < c then nodeHiBit (v (k0 + 1) 42) else 0) = y at hb1 ⊢
        interval_cases x <;> interval_cases y <;> decide
      · rw [if_neg hkc, if_neg (by omega)]
        have hzero : hiBitsOf v c >>> k0 = 0 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact Nat.div_eq_of_lt ((hiBitsOf_lt v c).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hzero]; decide
    have hthis_pair :
        u6.getMem (BitVec.ofNat 64 (pairA p0)) =
          Survive.Fold91.upperPair (if k0 < c then v k0 42 else 0) (if k0 + 1 < c then v (k0 + 1) 42 else 0) ∧
        Survive.Fold91.lowAt u6 (pairA p0 + 40) (if k0 < c then v k0 42 else 0) ∧
        Survive.Fold91.lowAt u6 (pairA p0 + 56) (if k0 + 1 < c then v (k0 + 1) 42 else 0) := by
      have hs0 := hslots k0 (Nat.le_refl _) (by omega)
      have hs1 := hslots (k0 + 1) (by omega) (by omega)
      refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [hu6_mem,
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_pos rfl, hhi_eq]
      · rw [hu6_mem,
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_pos rfl]; exact hs0.1
      · rw [hu6_mem,
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_pos rfl]; exact hs0.2
      · rw [hu6_mem,
          if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
          if_pos rfl]; exact hs1.1
      · rw [hu6_mem, if_pos rfl]; exact hs1.2
    have htree1 : ∀ p < 10, u6.getMem (BitVec.ofNat 64 (pairA p + 16)) = s.getMem (BitVec.ofNat 64 (pairA p + 16)) := by
      intro p hp
      rw [hu6_mem,
        if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
        if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
        if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
        if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)),
        if_neg (Survive.Fold91.ofNat_ne (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega))]
    have hm1 : MemEqOutside [(pairA p0, pairA (p0 + 1))] s u6 := fun a ha => by
      have ha' := ha (pairA p0, pairA (p0 + 1)) (by simp)
      rw [hu6_mem]
      repeat rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by unfold pairA; omega)] at ha'; unfold pairA at ha'; omega)]
    have hr1 : RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u6 := fun r hr => by
      have r6 : RegsPreserved [.x7, .x28, .x29, .x30] u5 u6 := fun r' hr' => hu6_eq ▸ SymState.regsPreserved rfl u5 _ r' hr'
      exact (r6 r (not_mem_sub (by decide) hr)).trans (hu5_all_rp r (not_mem_sub (by decide) hr))
    have hsub1_29 : BitVec.ofNat 64 (cnt + 1) + 18446744073709551615#64 = BitVec.ofNat 64 cnt := bv_sub1 cnt
    have hu6_pc : u6.pc = if cnt = 0 then RFC 41 else RFC 25 := by
      rw [hu6_eq]
      simp only [Result.toState, SymState.toState_pc, rfcPairNxt.res, E.eval, CmpOp.eval, BinOp.eval,
        hu5_x29, hsub1_29]
      by_cases h0 : cnt = 0
      · subst h0; rw [if_pos rfl]; decide
      · rw [if_neg h0]
        have hne : (BitVec.ofNat 64 cnt != 0#64) = true := by
          simp only [bne_iff_ne, ne_eq]; exact Survive.Fold91.ofNat_ne (by omega) (by decide) h0
        rw [hne]; decide
    cases cnt with
    | zero =>
      rw [if_pos rfl] at hu6_pc
      refine ⟨u6, hsteps1, hu6_pc, fun j hj => by obtain rfl : j = 0 := (by omega); simpa using hthis_pair, hr1, hm1, htree1⟩
    | succ m =>
      rw [if_neg (by omega)] at hu6_pc
      have hu6_x28 : u6.getReg .x28 = BitVec.ofNat 64 (0x1000 + 16 * (k0 + 2)) := by
        rw [hu6_eq]
        simp only [Result.toState, SymState.toState_getReg, rfcPairNxt.res, RegFile.get, E.eval, BinOp.eval,
          hu5_x28, bv_add32]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hu6_x7 : u6.getReg .x7 = BitVec.ofNat 64 (pairA (p0 + 1)) := by
        rw [hu6_eq]
        simp only [Result.toState, SymState.toState_getReg, rfcPairNxt.res, RegFile.get, E.eval, BinOp.eval,
          hu5_x7, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by unfold pairA; omega)
      have hu6_x30 : u6.getReg .x30 = BitVec.ofNat 64 (hiBitsOf v c >>> (k0 + 2)) := by
        rw [hu6_eq]
        simp only [Result.toState, SymState.toState_getReg, rfcPairNxt.res, RegFile.get, E.eval, BinOp.eval,
          hu5_x30, show (2#64 : Word).toNat % 64 = 2 from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
        have hlt_c : hiBitsOf v c < 2 ^ 64 :=
          (hiBitsOf_lt v c).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
        have hlt0 : hiBitsOf v c >>> k0 < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt_c
        have hlt2 : hiBitsOf v c >>> (k0 + 2) < 2 ^ 64 := by
          rw [Nat.shiftRight_eq_div_pow]
          exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt_c
        rw [Nat.mod_eq_of_lt hlt0, Nat.mod_eq_of_lt hlt2, Nat.shiftRight_eq_div_pow,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]
      have hu6_x29 : u6.getReg .x29 = BitVec.ofNat 64 (m + 1) := by
        rw [hu6_eq]
        simp only [Result.toState, SymState.toState_getReg, rfcPairNxt.res, RegFile.get, E.eval, BinOp.eval,
          hu5_x29, hsub1_29]
      have hu6_slots : ∀ k, k0 + 2 ≤ k → k < k0 + 2 + 2 * (m + 1) →
          Survive.Fold91.lowAt u6 (0x1610 + 16 * k) (if k < c then v k 42 else 0) := by
        intro k hk1 hk2
        have hs := hslots k (by omega) (by omega)
        have hke : ∀ a : Nat, a < 0x2000 → u6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha =>
          hm1 _ (by intro r hr; rcases (by simpa using hr : r = (pairA p0, pairA (p0 + 1))) with rfl
                    rw [bv_ofNat_toNat_of_lt (by omega)]; unfold pairA; omega)
        exact ⟨(hke _ (by omega)).trans hs.1, (hke _ (by omega)).trans hs.2⟩
      obtain ⟨t, hsteps2, ht_pc, ht_pairs, hr2, hm2, htree2⟩ :=
        ih (p0 + 1) (k0 + 2) u6 (by omega) (by omega) (by omega) hu6_pc hu6_x28 hu6_x7 hu6_x30 hu6_x29 hu6_slots
      refine ⟨t, SafeSteps.of_eq (hsteps1.trans hsteps2) (by omega) (by omega), ht_pc, ?_,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h), ?_, fun p hp => (htree2 p hp).trans (htree1 p hp)⟩
      · intro j hj
        cases j with
        | zero =>
          have hkeep : ∀ a : Nat, a < pairA (p0 + 1) → t.getMem (BitVec.ofNat 64 a) = u6.getMem (BitVec.ofNat 64 a) :=
            fun a ha => hm2 _ (by intro r hr; rcases (by simpa using hr : r = (pairA (p0 + 1), pairA (p0 + 1 + (m + 1)))) with rfl
                                  rw [bv_ofNat_toNat_of_lt (by unfold pairA at ha; omega)]; omega)
          simp only [Nat.add_zero, Nat.mul_zero]
          refine ⟨(hkeep _ (by unfold pairA; omega)).trans hthis_pair.1,
            ⟨(hkeep _ (by unfold pairA; omega)).trans hthis_pair.2.1.1,
             (hkeep _ (by unfold pairA; omega)).trans hthis_pair.2.1.2⟩,
            ⟨(hkeep _ (by unfold pairA; omega)).trans hthis_pair.2.2.1,
             (hkeep _ (by unfold pairA; omega)).trans hthis_pair.2.2.2⟩⟩
        | succ j' =>
          have h := ht_pairs j' (by omega)
          have hp_eq : p0 + 1 + j' = p0 + (j' + 1) := by omega
          have hk_eq : k0 + 2 + 2 * j' = k0 + 2 * (j' + 1) := by omega
          simpa only [hp_eq, hk_eq] using h
      · intro a ha
        have ha' := ha (pairA p0, pairA (p0 + (m + 2))) (by simp)
        have ha1 : a.toNat < pairA p0 ∨ pairA (p0 + 1) ≤ a.toNat := by unfold pairA at ha' ⊢; omega
        have ha2 : a.toNat < pairA (p0 + 1) ∨ pairA (p0 + 1 + (m + 1)) ≤ a.toNat := by unfold pairA at ha' ⊢; omega
        rw [hm2 a (by intro r hr; rcases (by simpa using hr : r = (pairA (p0 + 1), pairA (p0 + 1 + (m + 1)))) with rfl; exact ha2),
            hm1 a (by intro r hr; rcases (by simpa using hr : r = (pairA p0, pairA (p0 + 1))) with rfl; exact ha1)]

/-- Number of pair blocks staged prior to executing chain `c` (`0..21`). -/
private def stagedPairs (c : Nat) : Nat :=
  if c < 13 then 0 else if c < 17 then 7 else if c < 19 then 9 else 10

private theorem row91_3_ix_staged :
    ∀ c, 13 ≤ c → c < 22 → ∀ st < 42,
      let i := (row91 3).ix c st
      i < stagedPairs c ∧ (row91 3).left i < c ∧ (¬ (row91 3).pad i → (row91 3).left i + 1 < c) := by
  decide +kernel

private theorem row91_3_pair_bounds :
    ∀ i < 10,
      ((i < 7 → (row91 3).left i = 2 * i ∧ ((row91 3).pad i ↔ i = 6)) ∧
       (7 ≤ i → i < 9 → (row91 3).left i = 13 + 2 * (i - 7) ∧ ¬ (row91 3).pad i) ∧
       (i = 9 → (row91 3).left i = 17 ∧ ¬ (row91 3).pad i)) := by
  decide +kernel

/-- Fold-buffer invariant for `s54KgImage` at chain `c` (`0..22`). -/
private structure S54FoldBufs (c : Nat) (v : S54F.Table) (s : MachineState) : Prop where
  ro : DataAt (paddedFoldTable (row91 3)) 0x3900 s
  z0ff8 : s.getMem 0x0ff8#64 = 0#64
  treeWord : s.getMem 0x1008#64 = 0#64
  zeros : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64
  trees : ∀ i < 10, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64
  staged : ∀ i < stagedPairs c, Survive.Fold91.PairAt (row91 3) 0 c v i s

private theorem s54FoldBufs_keep {c : Nat} (hc : c < 22) {v : S54F.Table} {s t : MachineState}
    (hb : S54FoldBufs c v s)
    (hclean : ∀ a : Word, (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) →
      (∀ st < 42, let src := sourceAt (row91 3) c st
        a.toNat ≠ src ∧ a.toNat ≠ src + 16 ∧ a.toNat ≠ src + 24) →
      t.getMem a = s.getMem a) :
    S54FoldBufs c v t := by
  have hmb := mem_bytes_val_ht
  have hix : ∀ c', 13 ≤ c' → c' < 22 → ∀ st' < 42, (row91 3).ix c' st' < 10 := by decide +kernel
  have hsrc_cases : ∀ st < 42, sourceAt (row91 3) c st = 0x1000 ∨
      ∃ j < 10, sourceAt (row91 3) c st = pairA j + 8 := by
    intro st hst
    unfold sourceAt
    split
    · exact .inl rfl
    next hge =>
      have hpl : (row91 3).plain = 13 := rfl
      exact .inr ⟨(row91 3).ix c st, hix c (by omega) hc st hst, rfl⟩
  have hkeep_nat : ∀ a : Nat, a < MEMORY_BYTES →
      (a < 0x1040 ∨ 0x1060 ≤ a) →
      (a ≠ 0x1000 ∧ a ≠ 0x1010 ∧ a ≠ 0x1018) →
      (∀ j < 10, a ≠ pairA j + 8 ∧ a ≠ pairA j + 24 ∧ a ≠ pairA j + 32) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a hlt h1 h2 h3 => by
    apply hclean (BitVec.ofNat 64 a)
    · rw [bv_ofNat_toNat_of_lt (by omega)]; exact h1
    · intro st hst
      rw [bv_ofNat_toNat_of_lt (by omega)]
      rcases hsrc_cases st hst with hs | ⟨j, hj, hs⟩
      · rw [hs]; exact h2
      · rw [hs]; exact h3 j hj
  have hkeep_off : ∀ a : Nat, a < MEMORY_BYTES →
      (a < 0x1000 ∨ (0x1060 ≤ a ∧ a < 0x3600) ∨ 0x38d0 ≤ a) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a hlt hr =>
    hkeep_nat a hlt (by omega) (by omega) (fun j hj => by unfold pairA; omega)
  have hkeep_pair : ∀ i < 10, ∀ off ∈ ([0, 16, 40, 48, 56, 64] : List Nat),
      t.getMem (BitVec.ofNat 64 (pairA i + off)) = s.getMem (BitVec.ofNat 64 (pairA i + off)) := by
    intro i hi off hoff
    have hoff' : off = 0 ∨ off = 16 ∨ off = 40 ∨ off = 48 ∨ off = 56 ∨ off = 64 := by simpa using hoff
    apply hkeep_nat (pairA i + off) (by unfold pairA; omega) (by unfold pairA; omega) (by unfold pairA; omega)
    intro j hj; unfold pairA; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dataAt_row91_3_keep hb.ro fun i hi => hkeep_off (0x3900 + 8 * i) (by omega) (by omega)
  · exact (hkeep_off 0x0ff8 (by omega) (by omega)).trans hb.z0ff8
  · exact (hkeep_nat 0x1008 (by omega) (by omega) (by omega) (fun j hj => by unfold pairA; omega)).trans hb.treeWord
  · intro i hi
    exact (hkeep_nat (0x1020 + 8 * i) (by omega) (by omega) (by omega) (fun j hj => by unfold pairA; omega)).trans (hb.zeros i hi)
  · intro i hi
    exact (hkeep_pair i hi 16 (by simp)).trans (hb.trees i hi)
  · intro i hi
    have hi10 : i < 10 := by unfold stagedPairs at hi; split_ifs at hi <;> omega
    have hp := hb.staged i hi
    refine ⟨(hkeep_pair i hi10 16 (by simp)).trans hp.treeWord,
      fun h => ⟨(hkeep_pair i hi10 40 (by simp)).trans (hp.fst h).1,
                (hkeep_pair i hi10 48 (by simp)).trans (hp.fst h).2⟩,
      fun h => ⟨(hkeep_pair i hi10 56 (by simp)).trans (hp.snd h).1,
                (hkeep_pair i hi10 64 (by simp)).trans (hp.snd h).2⟩,
      fun h => (hkeep_pair i hi10 0 (by simp)).trans (hp.bits h)⟩

private theorem s54_upper_step_or (x y z : Node) :
    (upperPair y z ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) =
      BitVec.ofNat 64 (hiMaskOf [x, y, z]) <<< 40 := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by
    simp [hiMaskOf]; ring
  rw [hm, upperPair]
  have hx := nodeHiBit_lt2 x; have hy := nodeHiBit_lt2 y; have hz := nodeHiBit_lt2 z
  generalize nodeHiBit x = a at *; generalize nodeHiBit y = b at *; generalize nodeHiBit z = d at *
  interval_cases a <;> interval_cases b <;> interval_cases d <;> decide

private theorem s54_rfc_walk_loop (lf c : Nat) (hlf : lf < 412) (hc : c < 22) (v : S54F.Table) :
    ∀ (n st : Nat) (x : Node) (s : MachineState),
      st + n = 42 → n > 0 →
      s.pc = RFC 58 →
      S54FoldBufs c v s →
      s.getReg .x3 = 0x1000#64 →
      s.getReg .x5 = 0#64 →
      s.getReg .x7 = 1#64 <<< 33 →
      s.getReg .x11 = 64#64 →
      s.getReg .x12 = ADDR_HOUT →
      s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c st 0 →
      s.getReg .x14 = 135#64 →
      s.getReg .x16 = BitVec.ofNat 64 n →
      s.getReg .x17 = (if c < 13 then 0#64 else BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + n * 4)) →
      NodeRegs s .x28 .x29 .x30 x →
      SafeSimRun s54KgImage s ((row91 3).walkM (address 0 lf) v c n st x) (24 * n)
        (fun t w k =>
          t.pc = RFC 82 ∧
          NodeRegs t .x28 .x29 .x30 (w 42) ∧
          S54FoldBufs c v t ∧
          RegsPreserved [.x6, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
          Cost k (28 * n) n) := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ m ih =>
    intro st x s hsum _ hpc hbuf hx3 hx5 hx7 hx11 hx12 hx13 hx14 hx16 hx17 hnode
    have hlo : ∀ {a : Nat}, a % 8 = 0 → a + 8 ≤ 0x4000 → safeAccessValid (BitVec.ofNat 64 a) 8 = true :=
      fun h8 hhi => safeAccessValid_of_align8 h8 (by omega) (.inl (by omega))
    -- 58..61: compute `x10 = sourceAt (row91 3) c st` and update `x17`
    have hpre_step : ∃ u2 k0, k0 ≤ 4 ∧ SafeSteps s54KgImage s k0 k0 u2 ∧
        u2.pc = RFC 62 ∧
        u2.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 3) c st) ∧
        u2.getReg .x17 = (if c < 13 then 0#64 else BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + m * 4)) ∧
        RegsPreserved [.x10, .x17] s u2 ∧
        (∀ a, u2.getMem a = s.getMem a) := by
      have h1 := symRun_safe_sound rfcStepPre (CodeAt.sub codeAt_run_fold_chain 58 2 (by decide)) s hpc trivial
      set u1 := rfcStepPre.res.toState s
      have hr1 : RegsPreserved [.x10] s u1 := SymState.regsPreserved rfl s _
      by_cases hc13 : c < 13
      · rw [if_pos hc13] at hx17
        have hu1_pc : u1.pc = RFC 62 := by
          simp only [u1, Result.toState, SymState.toState_pc, rfcStepPre.res, E.eval, CmpOp.eval, hx17]; rfl
        have hu1_x10 : u1.getReg .x10 = BitVec.ofNat 64 (sourceAt (row91 3) c st) := by
          rw [sourceAt, if_pos (show c < (row91 3).plain from hc13)]
          simp only [u1, Result.toState, SymState.toState_getReg, rfcStepPre.res, RegFile.get, E.eval, BinOp.eval, hx3]
        exact ⟨u1, 2, by decide, SafeSteps.of_eq h1 (by decide) (by decide), hu1_pc, hu1_x10,
          by rw [if_pos hc13]; exact (hr1 .x17 (by decide)).trans hx17,
          fun r hr => hr1 r (not_mem_sub (by decide) hr), fun _ => rfl⟩
      · rw [if_neg hc13] at hx17
        have h17_ne : BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (m + 1) * 4) ≠ 0#64 :=
          Survive.Fold91.ofNat_ne (by omega) (by decide) (by omega)
        have hu1_pc : u1.pc = RFC 60 := by
          simp only [u1, Result.toState, SymState.toState_pc, rfcStepPre.res, E.eval, CmpOp.eval, hx17,
            show (BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (m + 1) * 4) == 0#64) = false from beq_false_of_ne h17_ne]
          decide
        have hu1_x17 : u1.getReg .x17 = BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (m + 1) * 4) :=
          (hr1 .x17 (by decide)).trans hx17
        obtain ⟨hacc, hlhu, hdec⟩ := s54_fold_lhu hbuf.ro hc (by omega) hsum
        -- Instruction 60: `lhu x10, 0(x17)`
        have hcode60 : CodeAt s54KgImage (RFC 60) [0x0008d503#32] :=
          CodeAt.sub codeAt_run_fold_chain 60 1 (by decide)
        have hf60 : fetch s54KgImage u1 = some (.base (.LHU .x10 .x17 0#12)) := by
          rw [CodeAt.fetch_at hcode60 0 0x0008d503#32 rfl u1 (hu1_pc.trans (BitVec.add_zero _).symm)]; rfl
        set u1b := (u1.setReg .x10 (BitVec.ofNat 64 (sourceAt (row91 3) c st))).setPC (RFC 61)
        have hs60 : ordinaryStep u1 (.base (.LHU .x10 .x17 0#12)) = some u1b := by
          have hmem_v : memoryArgumentsValid u1 (.LHU .x10 .x17 0#12) = true := by
            unfold memoryArgumentsValid
            simp only [memAccess, hu1_x17, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
            exact safeAccessValid_accessValid hacc
          simp only [ordinaryStep, hmem_v, ↓reduceIte, execInstrBr,
            show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hu1_x17]
          have hgh : u1.getHalfword (BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (m + 1) * 4)) =
              s.getHalfword (BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (m + 1) * 4)) := rfl
          rw [hgh, hlhu, hu1_pc, show RFC 60 + 4 = RFC 61 from rfl]
        have hsafe60 : SafeInstr u1 (.base (.LHU .x10 .x17 0#12)) := by
          simp only [SafeInstr, memAccess, hu1_x17, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
          exact safeAccessValid_safeWord hacc
        have hstep60 : SafeSteps s54KgImage u1 1 1 u1b :=
          SafeSteps.step hf60 hs60 hsafe60 (SafeSteps.refl _)
        have hstep61 := symRun_safe_sound rfcDec17 (CodeAt.sub codeAt_run_fold_chain 61 1 (by decide)) u1b rfl trivial
        set u2 := rfcDec17.res.toState u1b
        have hr60 : RegsPreserved [.x10] u1 u1b :=
          setReg_regsPreserved (clob := [.x10]) (rd := .x10) (by decide) u1 _
        have hr61 : RegsPreserved [.x17] u1b u2 := SymState.regsPreserved rfl u1b _
        refine ⟨u2, 4, le_rfl,
          SafeSteps.of_eq ((h1.trans hstep60).trans hstep61)
            (by simp only [rfcStepPre.res, rfcDec17.res]) (by simp only [rfcStepPre.res, rfcDec17.res]),
          rfl, ?_, ?_, ?_, fun _ => rfl⟩
        · exact (hr61 .x10 (by decide)).trans (by simp [u1b, MachineState.getReg, MachineState.setReg, MachineState.setPC, RegFile.get, RegFile.set])
        · rw [if_neg hc13]
          simp only [u2, Result.toState, SymState.toState_getReg, rfcDec17.res, RegFile.get, E.eval, BinOp.eval,
            show u1b.getReg .x17 = BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + (m + 1) * 4) from
              (hr60 .x17 (by decide)).trans hu1_x17]
          exact hdec
        · exact fun r hr => (hr61 r (not_mem_sub (by decide) hr)).trans <|
            (hr60 r (not_mem_sub (by decide) hr)).trans (hr1 r (not_mem_sub (by decide) hr))
    obtain ⟨u2, k0, hk0, hsteps0, hu2_pc, hu2_x10, hu2_x17, hr0, hmem0⟩ := hpre_step
    let src := sourceAt (row91 3) c st
    change u2.getReg .x10 = BitVec.ofNat 64 src at hu2_x10
    have hsrc_bd : (src = 0x1000 ∨ (∃ i < stagedPairs c, src = pairA i + 8 ∧ i < 10)) ∧
        src % 8 = 0 ∧ 0x1000 ≤ src ∧ src + 64 ≤ 0x38d0 := by
      by_cases hc13 : c < 13
      · have hsrc0 : src = 0x1000 := by unfold src sourceAt; rw [if_pos (show c < (row91 3).plain from hc13)]
        refine ⟨.inl hsrc0, by omega, by omega, by omega⟩
      · have hix := row91_3_ix_staged c (by omega) hc st (by omega)
        have hi10 : (row91 3).ix c st < 10 := by have := hix.1; unfold stagedPairs at this; split_ifs at this <;> omega
        have hsrc_eq : src = pairA ((row91 3).ix c st) + 8 := by
          unfold src sourceAt; rw [if_neg (show ¬ c < (row91 3).plain by exact hc13)]
        refine ⟨.inr ⟨(row91 3).ix c st, hix.1, hsrc_eq, hi10⟩, by rw [hsrc_eq]; unfold pairA; omega,
          by rw [hsrc_eq]; unfold pairA; omega, by rw [hsrc_eq]; unfold pairA; omega⟩
    obtain ⟨hsrc_case, hsrc8, hsrc_lo, hsrc_hi⟩ := hsrc_bd
    have hsub8 : BitVec.ofNat 64 src + 18446744073709551608#64 = BitVec.ofNat 64 (src - 8) := by
      have : BitVec.ofNat 64 src = BitVec.ofNat 64 (src - 8) + 8#64 := by rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      rw [this, BitVec.add_assoc, show (8#64 : Word) + 18446744073709551608#64 = 0#64 from rfl, BitVec.add_zero]
    have hadd16 : BitVec.ofNat 64 src + 16#64 = BitVec.ofNat 64 (src + 16) := bv_ofNat_add _ 16
    have hadd24 : BitVec.ofNat 64 src + 24#64 = BitVec.ofNat 64 (src + 24) := bv_ofNat_add _ 24
    -- 62..68: `rfcStepStore`
    have hst_run := symRun_safe_sound rfcStepStore (CodeAt.sub codeAt_run_fold_chain 62 7 (by decide)) u2 hu2_pc (by
      simp only [Result.obligsSafe, rfcStepStore.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
        hu2_x10, hsub8, hadd16, hadd24, BitVec.add_zero]
      exact ⟨hlo (by omega) (by omega), hlo (by omega) (by omega), hlo (by omega) (by omega), hlo (by omega) (by omega)⟩)
    set u3 := rfcStepStore.res.toState u2
    have hr_st : RegsPreserved [.x6, .x31] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_pc : u3.pc = RFC 69 := rfl
    have hu3_hdr : u2.getMem (BitVec.ofNat 64 (src - 8)) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40) |||
        packHdr0 0 KIND_F_HT 3 lf c st 0 =
        packHdr0 0 KIND_F_HT 3 lf c st (hiMaskOf (x :: siblings (row91 3) v c st)) := by
      rw [hmem0]
      by_cases hc13 : c < 13
      · have hsrc0 : src = 0x1000 := by unfold src sourceAt; rw [if_pos (show c < (row91 3).plain from hc13)]
        rw [hsrc0, show BitVec.ofNat 64 (0x1000 - 8) = 0x0ff8#64 from rfl, hbuf.z0ff8, BitVec.zero_or,
          BitVec.or_comm, siblings, if_pos (show c < (row91 3).plain from hc13),
          show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
        exact packHdr0_or_hiMask KIND_F_HT 3 lf c st (nodeHiBit x) (by have := nodeHiBit_lt2 x; omega)
      · have hix := row91_3_ix_staged c (by omega) hc st (by omega)
        have hsrc_eq : src = pairA ((row91 3).ix c st) + 8 := by
          unfold src sourceAt; rw [if_neg (show ¬ c < (row91 3).plain by exact hc13)]
        have hbits := (hbuf.staged _ hix.1).bits hix.2.1
        have hright : (if (row91 3).left ((row91 3).ix c st) + 1 < c then ((row91 3).pair v ((row91 3).ix c st)).2 else 0) =
            ((row91 3).pair v ((row91 3).ix c st)).2 := by
          split
          · rfl
          next hbad => rw [S54F.Row.pair, if_pos (by by_contra hp; exact hbad (hix.2.2 hp))]
        rw [hright] at hbits
        rw [hsrc_eq, show pairA ((row91 3).ix c st) + 8 - 8 = pairA ((row91 3).ix c st) by omega,
          hbits, s54_upper_step_or, BitVec.or_comm, siblings, if_neg (show ¬ c < (row91 3).plain by exact hc13)]
        exact packHdr0_or_hiMask KIND_F_HT 3 lf c st _ (by
          have h1 := nodeHiBit_lt2 x; have h2 := nodeHiBit_lt2 ((row91 3).pair v ((row91 3).ix c st)).1
          have h3 := nodeHiBit_lt2 ((row91 3).pair v ((row91 3).ix c st)).2
          simp only [hiMaskOf, List.zipIdx, List.foldl]; omega)
    have hu3_mem : ∀ a : Word, u3.getMem a =
        if a = BitVec.ofNat 64 (src + 24) then nodeLo1 x
        else if a = BitVec.ofNat 64 (src + 16) then nodeLo0 x
        else if a = BitVec.ofNat 64 src then packHdr0 0 KIND_F_HT 3 lf c st (hiMaskOf (x :: siblings (row91 3) v c st))
        else s.getMem a := fun a => by
      rw [hmem0] at hu3_hdr
      simp only [u3, Result.toState, SymState.toState_getMem, rfcStepStore.res, memEval_cons, memEval_nil,
        Addr.eval, E.eval, BinOp.eval, hu2_x10, hsub8, hadd16, hadd24, BitVec.add_zero,
        (hr0 .x13 (by decide)).trans hx13,
        (hr0 .x28 (by decide)).trans hnode.1,
        (hr0 .x29 (by decide)).trans hnode.2.1,
        (hr0 .x30 (by decide)).trans hnode.2.2,
        show (40#64 : Word).toNat % 64 = 40 from rfl, hmem0, hu3_hdr]
    -- Verify `hashInput u3 = (row91 3).query (address 0 lf) v c st x`
    have hq_eq : hashInput u3 = (row91 3).query (address 0 lf) v c st x := by
      have htail : s.getMem (BitVec.ofNat 64 (src + 8)) = 0#64 ∧
          ∀ j < 4, s.getMem (BitVec.ofNat 64 (src + 32 + 8 * j)) =
            nodesPayloadWord (siblings (row91 3) v c st) j := by
        unfold src sourceAt siblings
        by_cases hc13 : c < 13
        · rw [if_pos (show c < (row91 3).plain from hc13), if_pos (show c < (row91 3).plain from hc13)]
          exact ⟨hbuf.treeWord, fun j hj => (hbuf.zeros j hj).trans (by interval_cases j <;> rfl)⟩
        · rw [if_neg (show ¬ c < (row91 3).plain by exact hc13), if_neg (show ¬ c < (row91 3).plain by exact hc13)]
          have hix := row91_3_ix_staged c (by omega) hc st (by omega)
          have hp := hbuf.staged _ hix.1
          obtain ⟨u0, u1⟩ := hp.fst hix.2.1
          obtain ⟨w0, w1⟩ := hp.snd (or_iff_not_imp_left.mpr hix.2.2)
          refine ⟨hp.treeWord, fun j hj => ?_⟩
          interval_cases j
          · exact u0
          · exact u1
          · exact w0
          · exact w1
      apply walk_query 3 (by omega) ((hr_st .x10 (by decide)).trans hu2_x10)
        ((hr_st .x11 (by decide)).trans ((hr0 .x11 (by decide)).trans hx11))
      · rw [hu3_mem,
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
        rfl
      · rw [hu3_mem,
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega))]
        exact htail.1
      · rw [hu3_mem,
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl]
      · rw [hu3_mem, if_pos rfl]
      · intro j hj
        rw [hu3_mem,
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega))]
        exact htail.2 j hj
    -- 69: `ecall`
    have hu3_x5 : u3.getReg .x5 = 0#64 := (hr_st .x5 (by decide)).trans ((hr0 .x5 (by decide)).trans hx5)
    have hu3_x10 : u3.getReg .x10 = BitVec.ofNat 64 src := (hr_st .x10 (by decide)).trans hu2_x10
    have hu3_x11 : u3.getReg .x11 = 64#64 := (hr_st .x11 (by decide)).trans ((hr0 .x11 (by decide)).trans hx11)
    have hu3_x12 : u3.getReg .x12 = ADDR_HOUT := (hr_st .x12 (by decide)).trans ((hr0 .x12 (by decide)).trans hx12)
    have hf69 : fetch s54KgImage u3 = some (.base .ECALL) := by
      have hcode69 : CodeAt s54KgImage (RFC 69) [0x00000073#32] := CodeAt.sub codeAt_run_fold_chain 69 1 (by decide)
      rw [CodeAt.fetch_at hcode69 0 0x00000073#32 rfl u3 (hu3_pc.trans (BitVec.add_zero _).symm), decode_ecall]
    have hv69 : hashArgumentsValid u3 = true :=
      hashArgumentsValid_of u3 (BitVec.ofNat 64 src) ADDR_HOUT 1 hu3_x10 hu3_x11 hu3_x12 le_rfl
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by decide) (by decide)
    have hsafe69 : SafeHash u3 := by
      refine ⟨?_, ?_⟩
      · rw [hu3_x10, hu3_x11, bv_ofNat_toNat_of_lt (by omega)]; exact .inl (by simp [VM_LO]; omega)
      · rw [hu3_x12]; exact .inl (by decide)
    have hhash := SafeSimRun.of_hash hf69 hu3_x5 hv69 hsafe69 hq_eq
    -- Combine pre + store + hash, then post (`70..81`) + recurse
    have hstep_run : SafeSimRun s54KgImage s (hQuery ((row91 3).query (address 0 lf) v c st x)) 24
        (fun u5 ans k1 =>
          u5.pc = (if m = 0 then RFC 82 else RFC 58) ∧
          NodeRegs u5 .x28 .x29 .x30 (chainNodeOf ans) ∧
          S54FoldBufs c v u5 ∧
          u5.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c (st + 1) 0 ∧
          u5.getReg .x16 = BitVec.ofNat 64 m ∧
          u5.getReg .x17 = (if c < 13 then 0#64 else BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + m * 4)) ∧
          RegsPreserved [.x6, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31] s u5 ∧
          MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s u5 ∧
          Cost k1 28 1) := by
      refine ((SafeSimRun.steps_then (hsteps0.trans hst_run) hhash).then_steps_var (M := 12) ?_).conseq
        (by simp only [rfcStepStore.res]; omega) (fun _ _ _ h _ => h)
      rintro u4 ans k1 ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
      have hu4_pc : (writeHash u3 ans).pc = RFC 70 := by rw [writeHash_pc, hu3_pc]; decide
      have hu4_x12 : (writeHash u3 ans).getReg .x12 = ADDR_HOUT := (writeHash_getReg _ _ _).trans hu3_x12
      have hpost := symRun_safe_sound rfcStepPost (CodeAt.sub codeAt_run_fold_chain 70 12 (by decide)) (writeHash u3 ans) hu4_pc (by
        simp only [Result.obligsSafe, rfcStepPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hu4_x12, BitVec.add_zero]
        exact ⟨by decide, by decide, by decide⟩)
      set u5 := rfcStepPost.res.toState (writeHash u3 ans)
      have hr_p : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] (writeHash u3 ans) u5 := SymState.regsPreserved rfl _ _
      have hr_all : RegsPreserved [.x6, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31] s u5 := fun r hr =>
        (hr_p r (not_mem_sub (by decide) hr)).trans <|
          (writeHash_getReg _ _ _).trans <|
            (hr_st r (not_mem_sub (by decide) hr)).trans (hr0 r (not_mem_sub (by decide) hr))
      have hw := writeHash_getMem_words u3 ans
      rw [hu3_x12] at hw
      obtain ⟨ce0, ce1, ce2⟩ := chainNodeOf_parts ans
      have hu4_x14 : (writeHash u3 ans).getReg .x14 = 135#64 :=
        (writeHash_getReg _ _ _).trans ((hr_st .x14 (by decide)).trans ((hr0 .x14 (by decide)).trans hx14))
      have hu4_x13 : (writeHash u3 ans).getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c st 0 :=
        (writeHash_getReg _ _ _).trans ((hr_st .x13 (by decide)).trans ((hr0 .x13 (by decide)).trans hx13))
      have hu4_x7 : (writeHash u3 ans).getReg .x7 = 1#64 <<< 33 :=
        (writeHash_getReg _ _ _).trans ((hr_st .x7 (by decide)).trans ((hr0 .x7 (by decide)).trans hx7))
      have hu4_x16 : (writeHash u3 ans).getReg .x16 = BitVec.ofNat 64 (m + 1) :=
        (writeHash_getReg _ _ _).trans ((hr_st .x16 (by decide)).trans ((hr0 .x16 (by decide)).trans hx16))
      have hu5_node : NodeRegs u5 .x28 .x29 .x30 (chainNodeOf ans) := by
        refine ⟨?_, ?_, ?_⟩ <;>
          simp only [u5, Result.toState, SymState.toState_getReg, rfcStepPost.res, RegFile.get, E.eval, BinOp.eval,
            Addr.eval, hu4_x12, hu4_x14, BitVec.add_zero, hw.1, hw.2.1, hw.2.2.1]
        · exact ce0.symm
        · exact ce1.symm
        · exact ce2.symm
      have hu5_x13 : u5.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c (st + 1) 0 := by
        simp only [u5, Result.toState, SymState.toState_getReg, rfcStepPost.res, RegFile.get, E.eval, BinOp.eval,
          hu4_x13, hu4_x7]
        exact packHdr0_add_step KIND_F_HT 3 lf c st (by omega)
      have hu5_x16 : u5.getReg .x16 = BitVec.ofNat 64 m := by
        simp only [u5, Result.toState, SymState.toState_getReg, rfcStepPost.res, RegFile.get, E.eval, BinOp.eval,
          hu4_x16, bv_sub1]
      have hu5_pc : u5.pc = if m = 0 then RFC 82 else RFC 58 := by
        simp only [u5, Result.toState, SymState.toState_pc, rfcStepPost.res, E.eval, CmpOp.eval, BinOp.eval,
          hu4_x16, bv_sub1]
        by_cases hm0 : m = 0
        · subst hm0; rw [if_pos rfl]; decide
        · rw [if_neg hm0]
          have hne : (BitVec.ofNat 64 m != 0#64) = true := by
            simp only [bne_iff_ne, ne_eq]; exact Survive.Fold91.ofNat_ne (by omega) (by decide) hm0
          rw [hne]; decide
      have hu5_mem_eq : ∀ a : Word, u5.getMem a = (writeHash u3 ans).getMem a := fun _ => rfl
      have hbuf5 : S54FoldBufs c v u5 := s54FoldBufs_keep hc hbuf fun a h1 h2 => by
        rw [hu5_mem_eq, writeHash_getMem_ne u3 ans a
          (by rw [hu3_x12]; intro h; rw [h] at h1; revert h1; decide)
          (by rw [hu3_x12]; intro h; rw [h] at h1; revert h1; decide)
          (by rw [hu3_x12]; intro h; rw [h] at h1; revert h1; decide)
          (by rw [hu3_x12]; intro h; rw [h] at h1; revert h1; decide), hu3_mem]
        have hst := h2 st (by omega)
        dsimp only at hst
        rw [if_neg (fun h => hst.2.2 (by rw [h, bv_ofNat_toNat_of_lt (by omega)])),
            if_neg (fun h => hst.2.1 (by rw [h, bv_ofNat_toNat_of_lt (by omega)])),
            if_neg (fun h => hst.1 (by rw [h, bv_ofNat_toNat_of_lt (by omega)]))]
      have hm_out : MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s u5 := fun a ha => by
        have ha1 : a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat := ha (0x1000, 0x1060) (by simp)
        have ha2 : a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat := ha (0x3600, 0x38d0) (by simp)
        rw [hu5_mem_eq, writeHash_getMem_ne u3 ans a
          (by rw [hu3_x12]; intro h; rw [h] at ha1; revert ha1; decide)
          (by rw [hu3_x12]; intro h; rw [h] at ha1; revert ha1; decide)
          (by rw [hu3_x12]; intro h; rw [h] at ha1; revert ha1; decide)
          (by rw [hu3_x12]; intro h; rw [h] at ha1; revert ha1; decide), hu3_mem]
        rcases hsrc_case with hs0 | ⟨i, _, hsi, hi10⟩
        · repeat rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha1; omega)]
        · repeat rw [if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha2; unfold pairA at hsi; omega)]
      have hq_blk : ((row91 3).query (address 0 lf) v c st x).blocks = 1 := by
        unfold S54F.Row.query; split <;> rfl
      refine ⟨12, rfcStepPost.res.cycles, u5, le_rfl, hpost, hu5_pc, hu5_node, hbuf5, hu5_x13, hu5_x16,
        (hr_p .x17 (by decide)).trans ((writeHash_getReg _ _ _).trans ((hr_st .x17 (by decide)).trans hu2_x17)),
        hr_all, hm_out, ?_⟩
      simp only [Cost, ExecCost.add, hq_blk, show rfcStepStore.res.cycles = 7 from rfl,
        show rfcStepPost.res.cycles = 15 from rfl]
      omega
    -- Unfold `walkM` for `m + 1`
    rw [S54F.Row.walkM]
    cases m with
    | zero =>
      refine (SafeSimRun.bind_flat (m₂ := 0) hstep_run fun u5 ans c1 ⟨hpc5, hnode5, hbuf5, _, _, _, hr5, hm5, hcost5⟩ _ => ?_).conseq
        (by omega) (fun _ _ _ h _ => h)
      rw [if_pos rfl] at hpc5
      rw [S54F.Row.walkM]
      have hret := (SafeSimRun.of_steps_val (fun _ : Nat => chainNodeOf ans) (SafeSteps.refl (image := s54KgImage) u5)).map
        (fun w i => if i = st then x else w i)
      rw [map_eq_bind_pure_comp] at hret
      refine hret.conseq (by omega) ?_
      rintro _ _ _ ⟨w, ⟨rfl, rfl, rfl⟩, rfl⟩ _
      refine ⟨hpc5, by simpa only [show (42 : Nat) ≠ st by omega, ↓reduceIte] using hnode5, hbuf5, hr5, hm5, ?_⟩
      simpa only [ExecCost.add, Nat.add_zero] using hcost5
    | succ m' =>
      refine (SafeSimRun.bind_flat (m₂ := 24 * (m' + 1)) hstep_run fun u5 ans c1 ⟨hpc5, hnode5, hbuf5, hx13_5, hx16_5, hx17_5, hr5, hm5, hcost5⟩ _ => ?_).conseq
        (by omega) (fun _ _ _ h _ => h)
      rw [if_neg (by omega)] at hpc5
      have hrec := (ih (st + 1) (chainNodeOf ans) u5 (by omega) (by omega) hpc5 hbuf5
        ((hr5 .x3 (by decide)).trans hx3) ((hr5 .x5 (by decide)).trans hx5)
        ((hr5 .x7 (by decide)).trans hx7) ((hr5 .x11 (by decide)).trans hx11)
        ((hr5 .x12 (by decide)).trans hx12) hx13_5 ((hr5 .x14 (by decide)).trans hx14)
        hx16_5 hx17_5 hnode5).map (fun w i => if i = st then x else w i)
      rw [map_eq_bind_pure_comp] at hrec
      refine hrec.conseq le_rfl ?_
      rintro t _ c2 ⟨w, ⟨hpc', hnode', hbuf', hr', hm', hcost'⟩, rfl⟩ _
      refine ⟨hpc', by simpa only [show (42 : Nat) ≠ st by omega, ↓reduceIte] using hnode', hbuf',
        hr5.trans hr' (fun _ h => h) (fun _ h => h),
        fun a ha => (hm' a ha).trans (hm5 a ha),
        ht_cost_mono (ht_cost_add hcost5 hcost') (by omega) (by omega)⟩

private theorem packHdr0_shr28 (lf c : Nat) (hlf : lf < 412) (hc : c < 22) :
    packHdr0 0 KIND_F_HT 3 lf c 0 0 >>> 28 = BitVec.ofNat 64 c := by
  rw [← packHdr0_fHt 3 lf c (by decide) (by omega) (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro b
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat]
  by_cases h28 : 28 + b < 64
  · have hb : b < 64 := by omega
    have h3 : (3 : Nat).testBit (28 + b - 12) = false := Nat.testBit_eq_false_of_lt (by
      have : 2 ^ 16 ≤ 2 ^ (28 + b - 12) := Nat.pow_le_pow_right (by decide) (by omega); omega)
    have hlf' : lf.testBit (28 + b - 16) = false := Nat.testBit_eq_false_of_lt (by
      have : 2 ^ 12 ≤ 2 ^ (28 + b - 16) := Nat.pow_le_pow_right (by decide) (by omega); omega)
    simp only [h28, hb, decide_true, Bool.true_and, show ¬(28 + b < 12) by omega, show ¬(28 + b < 16) by omega,
      show ¬(28 + b < 28) by omega, decide_false, Bool.not_false, Bool.and_false, h3, hlf',
      Bool.false_or, Bool.or_false, Nat.add_sub_cancel_left, implies_true]
  · have hc' : c.testBit b = false := Nat.testBit_eq_false_of_lt (by
      have : 2 ^ 36 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega); omega)
    by_cases hb : b < 64 <;> simp [h28, hc', hb]

/-- Full specification of `CODE_run_fold_chain` (`86w @ 0x1798`): stages pair tier if `c ∈ {13,17,19}`,
runs the 42-step hash chain matching `(row91 3).walkM`, and returns via `x1`. -/
private theorem s54_run_fold_chain_safe (lf c : Nat) (hlf : lf < 412) (hc : c < 22)
    (v : S54F.Table) (x : Node) (s : MachineState)
    (hpc : s.pc = RFC 0)
    (hx3 : s.getReg .x3 = 0x1000#64)
    (hnode : NodeRegs s .x10 .x11 .x12 x)
    (hx13 : s.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (hiBitsOf v c))
    (hro : DataAt (paddedFoldTable (row91 3)) 0x3900 s)
    (hz0 : s.getMem 0x0ff8#64 = 0#64)
    (htw : s.getMem 0x1008#64 = 0#64)
    (hzs : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64)
    (htr : ∀ i < 10, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64)
    (hprev : ∀ i < stagedPairs (c - 1), Survive.Fold91.PairAt (row91 3) 0 c v i s)
    (hslots : ∀ k < c, lowAt s (0x1610 + 16 * k) (v k 42))
    (hpad13 : c = 13 → lowAt s (0x1610 + 16 * 13) 0) :
    SafeSimRun s54KgImage s ((row91 3).walkM (address 0 lf) v c 42 0 x) 1152
      (fun t w k =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        NodeRegs t .x10 .x11 .x12 (w 42) ∧
        S54FoldBufs c v t ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
        Cost k 1330 42) := by
  have hmb := mem_bytes_val_ht
  -- 0..48: dispatch + optional pair tier staging + `x17` pointer setup -> `RFC 49`
  have hdisp : ∃ u1 k0 cy0, k0 ≤ 130 ∧ cy0 ≤ 135 ∧ SafeSteps s54KgImage s k0 cy0 u1 ∧
      u1.pc = RFC 49 ∧
      S54FoldBufs c v u1 ∧
      u1.getReg .x17 = (if c < 13 then 0#64 else BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + 42 * 4)) ∧
      RegsPreserved [.x5, .x7, .x17, .x28, .x29, .x30, .x31] s u1 ∧
      MemEqOutside [(0x3600, 0x38d0)] s u1 := by
    have hd0 := symRun_safe_sound rfcDisp0 (CodeAt.sub codeAt_run_fold_chain 0 3 (by decide)) s hpc trivial
    obtain ⟨d0, hd0_eq⟩ : ∃ u, u = rfcDisp0.res.toState s := ⟨_, rfl⟩
    rw [← hd0_eq] at hd0
    have hrd0 : RegsPreserved [.x5, .x7] s d0 := fun r hr => hd0_eq ▸ SymState.regsPreserved rfl s _ r hr
    have hd0_x5 : d0.getReg .x5 = BitVec.ofNat 64 c := by
      rw [hd0_eq]
      simp only [Result.toState, SymState.toState_getReg, rfcDisp0.res, RegFile.get, E.eval, BinOp.eval, hx13,
        show (28#64 : Word).toNat % 64 = 28 from rfl]
      exact packHdr0_shr28 lf c hlf hc
    have hd0_x7 : d0.getReg .x7 = 13#64 := hd0_eq ▸ rfl
    have hlt13_iff : (BitVec.ofNat 64 c).ult 13#64 = decide (c < 13) := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
        show (13#64 : Word).toNat = 13 from rfl]
    by_cases hc13 : c < 13
    · have hd0_pc : d0.pc = RFC 48 := by
        rw [hd0_eq]
        simp only [Result.toState, SymState.toState_pc, rfcDisp0.res, E.eval, CmpOp.eval, BinOp.eval, hx13,
          show (28#64 : Word).toNat % 64 = 28 from rfl, packHdr0_shr28 lf c hlf hc, hlt13_iff,
          decide_eq_true hc13]
        decide
      have hp0 := symRun_safe_sound rfcPtrLo (CodeAt.sub codeAt_run_fold_chain 48 1 (by decide)) d0 hd0_pc trivial
      set u1 := rfcPtrLo.res.toState d0
      have hr1 : RegsPreserved [.x17] d0 u1 := SymState.regsPreserved rfl d0 _
      have hm_d0 : ∀ a, d0.getMem a = s.getMem a := fun a => hd0_eq ▸ rfl
      refine ⟨u1, 4, 4, by decide, by decide,
        SafeSteps.of_eq (hd0.trans hp0) (by decide) (by decide), rfl,
        ⟨dataAt_row91_3_keep hro (fun i _ => hm_d0 _), (hm_d0 _).trans hz0, (hm_d0 _).trans htw,
         fun i hi => (hm_d0 _).trans (hzs i hi), fun i hi => (hm_d0 _).trans (htr i hi),
         fun i hi => by simp [stagedPairs, hc13] at hi⟩,
        by rw [if_pos hc13]; rfl,
        hrd0.trans hr1 (by decide) (by decide), fun a _ => hm_d0 a⟩
    · -- `13 ≤ c`
      have hd0_pc : d0.pc = RFC 3 := by
        rw [hd0_eq]
        simp only [Result.toState, SymState.toState_pc, rfcDisp0.res, E.eval, CmpOp.eval, BinOp.eval, hx13,
          show (28#64 : Word).toNat % 64 = 28 from rfl, packHdr0_shr28 lf c hlf hc, hlt13_iff,
          decide_eq_false hc13]
        decide
      -- Helper to finish `rfcPtrHi` from `RFC 41`
      have finish41 : ∀ (w : MachineState), w.pc = RFC 41 → w.getReg .x5 = BitVec.ofNat 64 c →
          ∃ u1, SafeSteps s54KgImage w 7 10 u1 ∧ u1.pc = RFC 49 ∧
            u1.getReg .x17 = BitVec.ofNat 64 (0x3900 + (c - 13) * 172 + 42 * 4) ∧
            RegsPreserved [.x5, .x7, .x17] w u1 ∧ (∀ a, u1.getMem a = w.getMem a) := by
        intro w hw_pc hw_x5
        have hph := symRun_safe_sound rfcPtrHi (CodeAt.sub codeAt_run_fold_chain 41 7 (by decide)) w hw_pc trivial
        refine ⟨rfcPtrHi.res.toState w, SafeSteps.of_eq hph (by decide) (by decide), rfl, ?_,
          SymState.regsPreserved rfl w _, fun _ => rfl⟩
        simp only [Result.toState, SymState.toState_getReg, rfcPtrHi.res, RegFile.get, E.eval, BinOp.eval, hw_x5]
        have hsub13 : BitVec.ofNat 64 c + 18446744073709551603#64 = BitVec.ofNat 64 (c - 13) := by
          have : BitVec.ofNat 64 c = BitVec.ofNat 64 (c - 13) + 13#64 := by rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [this, BitVec.add_assoc, show (13#64 : Word) + 18446744073709551603#64 = 0#64 from rfl, BitVec.add_zero]
        rw [hsub13, show (172#64 : Word) = BitVec.ofNat 64 172 from rfl, ← BitVec.ofNat_mul,
          show (14760#64 : Word) = BitVec.ofNat 64 14760 from rfl, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hbuf_of_stage : ∀ (w : MachineState),
          MemEqOutside [(0x3600, 0x38d0)] s w →
          (∀ p < 10, w.getMem (BitVec.ofNat 64 (pairA p + 16)) = 0#64) →
          (∀ i < stagedPairs c, Survive.Fold91.PairAt (row91 3) 0 c v i w) →
          S54FoldBufs c v w := fun w hmw htrw hstw =>
        ⟨dataAt_row91_3_keep hro fun i hi =>
           hmw _ (by intro r hr; rcases (by simpa using hr : r = (0x3600, 0x38d0)) with rfl
                     rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
         (hmw _ (by intro r hr; rcases (by simpa using hr : r = (0x3600, 0x38d0)) with rfl; decide)).trans hz0,
         (hmw _ (by intro r hr; rcases (by simpa using hr : r = (0x3600, 0x38d0)) with rfl; decide)).trans htw,
         fun i hi => (hmw _ (by intro r hr; rcases (by simpa using hr : r = (0x3600, 0x38d0)) with rfl
                                rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hzs i hi),
         htrw, hstw⟩
      have hd13 := symRun_safe_sound rfcDisp13 (CodeAt.sub codeAt_run_fold_chain 3 1 (by decide)) d0 hd0_pc trivial
      obtain ⟨d1, hd1_def⟩ : ∃ u, u = rfcDisp13.res.toState d0 := ⟨_, rfl⟩
      rw [← hd1_def] at hd13
      have hd1_eq : ∀ r, d1.getReg r = d0.getReg r := fun r => hd1_def ▸ SymState.regsPreserved (clob := []) rfl d0 _ r (by simp)
      have hm_d0 : ∀ a, d0.getMem a = s.getMem a := fun a => hd0_eq ▸ rfl
      have hm_d1 : ∀ a, d1.getMem a = s.getMem a := fun a => by rw [hd1_def]; exact hm_d0 a
      by_cases hceq13 : c = 13
      · subst hceq13
        have hd1_pc : d1.pc = RFC 4 := by
          rw [hd1_def]
          simp only [Result.toState, SymState.toState_pc, rfcDisp13.res, E.eval, CmpOp.eval, hd0_x5, hd0_x7]; decide
        have hs13 := symRun_safe_sound rfcSet13 (CodeAt.sub codeAt_run_fold_chain 4 6 (by decide)) d1 hd1_pc trivial
        obtain ⟨d2, hd2_def⟩ : ∃ u, u = rfcSet13.res.toState d1 := ⟨_, rfl⟩
        rw [← hd2_def] at hs13
        have hrs13 : RegsPreserved [.x7, .x28, .x29, .x30] d1 d2 := fun r hr => hd2_def ▸ SymState.regsPreserved rfl d1 _ r hr
        have hm_d2 : ∀ a, d2.getMem a = s.getMem a := fun a => by rw [hd2_def]; exact hm_d1 a
        obtain ⟨d3, hst3, hd3_pc, hd3_pairs, hr3, hm3, htr3⟩ :=
          s54_rfc_stage_pairs v 13 (by decide) 7 0 0 d2 (by decide) (by decide) (by decide) (hd2_def ▸ rfl)
            (by rw [hd2_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet13.res, RegFile.get, E.eval, BinOp.eval,
                  hd1_eq, (hrd0 .x3 (by decide)).trans hx3])
            (by rw [hd2_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet13.res, RegFile.get, E.eval, BinOp.eval]; decide)
            (by rw [hd2_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet13.res, RegFile.get, E.eval, BinOp.eval,
                  hd1_eq, (hrd0 .x24 (by decide)).trans hx24, Nat.shiftRight_zero, BitVec.add_zero])
            (by rw [hd2_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet13.res, RegFile.get, E.eval, BinOp.eval])
            (fun k _ hk2 => by
              by_cases hk13 : k < 13
              · rw [if_pos hk13]; exact ⟨(hm_d2 _).trans (hslots k hk13).1, (hm_d2 _).trans (hslots k hk13).2⟩
              · obtain rfl : k = 13 := by omega
                rw [if_neg (by decide)]; exact ⟨(hm_d2 _).trans (hpad13 rfl).1, (hm_d2 _).trans (hpad13 rfl).2⟩)
        obtain ⟨u1, hph, hu1_pc, hu1_x17, hrph, hmph⟩ :=
          finish41 d3 hd3_pc ((hr3 .x5 (by decide)).trans ((hrs13 .x5 (by decide)).trans ((hd1_eq .x5).trans hd0_x5)))
        have hmw : MemEqOutside [(0x3600, 0x38d0)] s u1 := fun a ha => by
          rw [hmph a, ← hm_d2 a]
          apply hm3 a; intro r hr; rcases (by simpa using hr : r = (pairA 0, pairA 7)) with rfl
          have ha' := ha (0x3600, 0x38d0) (by simp); unfold pairA; omega
        refine ⟨u1, 129, 132, by decide, by decide,
          SafeSteps.of_eq ((((hd0.trans hd13).trans hs13).trans hst3).trans hph)
            (by simp only [rfcDisp0.res, rfcDisp13.res, rfcSet13.res])
            (by simp only [rfcDisp0.res, rfcDisp13.res, rfcSet13.res]),
          hu1_pc, hbuf_of_stage u1 hmw (fun p hp => (hmph _).trans ((htr3 p hp).trans ((hm_d2 _).trans (htr p hp)))) (fun i hi => by
            have hi7 : i < 7 := hi
            have hp_b := (row91_3_pair_bounds i (by omega)).1 hi7
            have hpr := hd3_pairs i hi7
            simp only [Nat.zero_add] at hpr
            have hpair_eq : (row91 3).pair v i = (v (2 * i) 42, if i = 6 then 0 else v (2 * i + 1) 42) := by
              unfold S54F.Row.pair S54F.Row.endAt
              rw [hp_b.1]
              by_cases h6 : i = 6
              · rw [if_pos (hp_b.2.mpr h6), if_pos h6]; rfl
              · rw [if_neg (mt hp_b.2.mp h6), if_neg h6]; rfl
            refine ⟨(hmph _).trans ((htr3 i (by omega)).trans ((hm_d2 _).trans (htr i (by omega)))),
              fun _ => by rw [hpair_eq]; exact ⟨(hmph _).trans (by simpa [show 2 * i < 13 by omega] using hpr.2.1.1),
                                                 (hmph _).trans (by simpa [show 2 * i < 13 by omega] using hpr.2.1.2)⟩,
              fun _ => by
                rw [hpair_eq]
                by_cases h6 : i = 6
                · subst h6; exact ⟨(hmph _).trans (by simpa using hpr.2.2.1), (hmph _).trans (by simpa using hpr.2.2.2)⟩
                · have hlt : 2 * i + 1 < 13 := by omega
                  exact ⟨(hmph _).trans (by simpa [h6, hlt] using hpr.2.2.1),
                         (hmph _).trans (by simpa [h6, hlt] using hpr.2.2.2)⟩,
              fun _ => by
                rw [hpair_eq, hp_b.1, hmph]
                by_cases h6 : i = 6
                · subst h6; simpa using hpr.1
                · have hlt : 2 * i + 1 < 13 := by omega
                  simpa [h6, hlt, show 2 * i < 13 by omega] using hpr.1⟩),
          by rw [if_neg hc13]; exact hu1_x17,
          fun r hr => (hrph r (not_mem_sub (by decide) hr)).trans <|
            (hr3 r (not_mem_sub (by decide) hr)).trans <|
            (hrs13 r (not_mem_sub (by decide) hr)).trans <|
            (hd1_eq r).trans (hrd0 r (not_mem_sub (by decide) hr)),
          hmw⟩
      · -- `c ≠ 13`, branch to `RFC 10`
        have hd1_pc : d1.pc = RFC 10 := by
          rw [hd1_def]
          simp only [Result.toState, SymState.toState_pc, rfcDisp13.res, E.eval, CmpOp.eval, hd0_x5, hd0_x7,
            show (BitVec.ofNat 64 c != 13#64) = true from bne_iff_ne.mpr (Survive.Fold91.ofNat_ne (by omega) (by decide) hceq13)]
          decide
        have hd17 := symRun_safe_sound rfcDisp17 (CodeAt.sub codeAt_run_fold_chain 10 2 (by decide)) d1 hd1_pc trivial
        obtain ⟨d2, hd2_def⟩ : ∃ u, u = rfcDisp17.res.toState d1 := ⟨_, rfl⟩
        rw [← hd2_def] at hd17
        have hrd17 : RegsPreserved [.x7] d1 d2 := fun r hr => hd2_def ▸ SymState.regsPreserved rfl d1 _ r hr
        have hm_d2 : ∀ a, d2.getMem a = s.getMem a := fun a => by rw [hd2_def]; exact hm_d1 a
        by_cases hceq17 : c = 17
        · subst hceq17
          have hd2_pc : d2.pc = RFC 12 := by
            rw [hd2_def]
            simp only [Result.toState, SymState.toState_pc, rfcDisp17.res, E.eval, CmpOp.eval, hd1_eq, hd0_x5]; decide
          have hs17 := symRun_safe_sound rfcSet17 (CodeAt.sub codeAt_run_fold_chain 12 6 (by decide)) d2 hd2_pc trivial
          obtain ⟨d3, hd3_def⟩ : ∃ u, u = rfcSet17.res.toState d2 := ⟨_, rfl⟩
          rw [← hd3_def] at hs17
          have hrs17 : RegsPreserved [.x7, .x28, .x29, .x30] d2 d3 := fun r hr => hd3_def ▸ SymState.regsPreserved rfl d2 _ r hr
          have hm_d3 : ∀ a, d3.getMem a = s.getMem a := fun a => by rw [hd3_def]; exact hm_d2 a
          have hd2_x24 : d2.getReg .x24 = BitVec.ofNat 64 (hiBitsOf v 17) :=
            (hrd17 .x24 (by decide)).trans ((hd1_eq .x24).trans ((hrd0 .x24 (by decide)).trans hx24))
          have hshr13 : BitVec.ofNat 64 (hiBitsOf v 17) >>> (13#64 : Word).toNat = BitVec.ofNat 64 (hiBitsOf v 17 >>> 13) := by
            apply BitVec.eq_of_toNat_eq
            have hlt17 : hiBitsOf v 17 < 2 ^ 64 := (hiBitsOf_lt v 17).trans (by decide)
            have hlt_s : hiBitsOf v 17 >>> 13 < 2 ^ 64 := by
              rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt17
            simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt17, Nat.mod_eq_of_lt hlt_s]
          obtain ⟨d4, hst4, hd4_pc, hd4_pairs, hr4, hm4, htr4⟩ :=
            s54_rfc_stage_pairs v 17 (by decide) 2 7 13 d3 (by decide) (by decide) (by decide) (hd3_def ▸ rfl)
              (by rw [hd3_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet17.res, RegFile.get, E.eval, BinOp.eval,
                    (hrd17 .x3 (by decide)).trans ((hd1_eq .x3).trans ((hrd0 .x3 (by decide)).trans hx3))]; decide)
              (by rw [hd3_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet17.res, RegFile.get, E.eval, BinOp.eval]; decide)
              (by rw [hd3_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet17.res, RegFile.get, E.eval, BinOp.eval,
                    hd2_x24, show (13#64 : Word).toNat % 64 = 13 from rfl]; exact hshr13)
              (by rw [hd3_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet17.res, RegFile.get, E.eval, BinOp.eval])
              (fun k _ hk2 => by rw [if_pos (by omega)]; exact ⟨(hm_d3 _).trans (hslots k (by omega)).1, (hm_d3 _).trans (hslots k (by omega)).2⟩)
          obtain ⟨u1, hph, hu1_pc, hu1_x17, hrph, hmph⟩ :=
            finish41 d4 hd4_pc ((hr4 .x5 (by decide)).trans ((hrs17 .x5 (by decide)).trans ((hrd17 .x5 (by decide)).trans ((hd1_eq .x5).trans hd0_x5))))
          have hmw : MemEqOutside [(0x3600, 0x38d0)] s u1 := fun a ha => by
            rw [hmph a, ← hm_d3 a]; apply hm4 a; intro r hr; rcases (by simpa using hr : r = (pairA 7, pairA 9)) with rfl
            have ha' := ha (0x3600, 0x38d0) (by simp); unfold pairA; omega
          refine ⟨u1, 51, 54, by decide, by decide,
            SafeSteps.of_eq (((((hd0.trans hd13).trans hd17).trans hs17).trans hst4).trans hph)
              (by simp only [rfcDisp0.res, rfcDisp13.res, rfcDisp17.res, rfcSet17.res])
              (by simp only [rfcDisp0.res, rfcDisp13.res, rfcDisp17.res, rfcSet17.res]),
            hu1_pc, hbuf_of_stage u1 hmw (fun p hp => (hmph _).trans ((htr4 p hp).trans ((hm_d3 _).trans (htr p hp)))) (fun i hi => by
              have hi9 : i < 9 := hi
              by_cases hi7 : i < 7
              · have hp := hprev i hi7
                have hkeep_i : ∀ off < 72, u1.getMem (BitVec.ofNat 64 (pairA i + off)) = s.getMem (BitVec.ofNat 64 (pairA i + off)) :=
                  fun off hoff => (hmph _).trans ((hm4 _ (by intro r hr; rcases (by simpa using hr : r = (pairA 7, pairA 9)) with rfl; rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]; unfold pairA; omega)).trans (hm_d3 _))
                exact ⟨(hkeep_i 16 (by decide)).trans hp.treeWord,
                  fun h => ⟨(hkeep_i 40 (by decide)).trans (hp.fst h).1, (hkeep_i 48 (by decide)).trans (hp.fst h).2⟩,
                  fun h => ⟨(hkeep_i 56 (by decide)).trans (hp.snd h).1, (hkeep_i 64 (by decide)).trans (hp.snd h).2⟩,
                  fun h => (hkeep_i 0 (by decide)).trans (hp.bits h)⟩
              · have hp_b := (row91_3_pair_bounds i (by omega)).2.1 (by omega) hi9
                have hpr := hd4_pairs (i - 7) (by omega)
                rw [show 7 + (i - 7) = i by omega] at hpr
                have hpair_eq : (row91 3).pair v i = (v (13 + 2 * (i - 7)) 42, v (13 + 2 * (i - 7) + 1) 42) := by
                  unfold S54F.Row.pair S54F.Row.endAt; rw [hp_b.1, if_neg hp_b.2]; rfl
                refine ⟨(hmph _).trans ((htr4 i (by omega)).trans ((hm_d3 _).trans (htr i (by omega)))),
                  fun _ => by rw [hpair_eq]; exact ⟨(hmph _).trans (by simpa [show 13 + 2 * (i - 7) < 17 by omega] using hpr.2.1.1),
                                                     (hmph _).trans (by simpa [show 13 + 2 * (i - 7) < 17 by omega] using hpr.2.1.2)⟩,
                  fun _ => by rw [hpair_eq]; exact ⟨(hmph _).trans (by simpa [show 13 + 2 * (i - 7) + 1 < 17 by omega] using hpr.2.2.1),
                                                     (hmph _).trans (by simpa [show 13 + 2 * (i - 7) + 1 < 17 by omega] using hpr.2.2.2)⟩,
                  fun _ => by rw [hpair_eq, hp_b.1, hmph]; simpa [show 13 + 2 * (i - 7) < 17 by omega, show 13 + 2 * (i - 7) + 1 < 17 by omega] using hpr.1⟩),
            by rw [if_neg hc13]; exact hu1_x17,
            fun r hr => (hrph r (not_mem_sub (by decide) hr)).trans <|
              (hr4 r (not_mem_sub (by decide) hr)).trans <|
              (hrs17 r (not_mem_sub (by decide) hr)).trans <|
              (hrd17 r (not_mem_sub (by decide) hr)).trans <|
              (hd1_eq r).trans (hrd0 r (not_mem_sub (by decide) hr)),
            hmw⟩
        · -- `c ≠ 17`, branch to `RFC 18`
          have hd2_pc : d2.pc = RFC 18 := by
            rw [hd2_def]
            simp only [Result.toState, SymState.toState_pc, rfcDisp17.res, E.eval, CmpOp.eval, hd1_eq, hd0_x5,
              show (BitVec.ofNat 64 c != 17#64) = true from bne_iff_ne.mpr (Survive.Fold91.ofNat_ne (by omega) (by decide) hceq17)]
            decide
          have hd19 := symRun_safe_sound rfcDisp19 (CodeAt.sub codeAt_run_fold_chain 18 2 (by decide)) d2 hd2_pc trivial
          obtain ⟨d3, hd3_def⟩ : ∃ u, u = rfcDisp19.res.toState d2 := ⟨_, rfl⟩
          rw [← hd3_def] at hd19
          have hrd19 : RegsPreserved [.x7] d2 d3 := fun r hr => hd3_def ▸ SymState.regsPreserved rfl d2 _ r hr
          have hm_d3 : ∀ a, d3.getMem a = s.getMem a := fun a => by rw [hd3_def]; exact hm_d2 a
          by_cases hceq19 : c = 19
          · subst hceq19
            have hd3_pc : d3.pc = RFC 20 := by
              rw [hd3_def]
              simp only [Result.toState, SymState.toState_pc, rfcDisp19.res, E.eval, CmpOp.eval,
                (hrd17 .x5 (by decide)).trans ((hd1_eq .x5).trans hd0_x5)]; decide
            have hs19 := symRun_safe_sound rfcSet19 (CodeAt.sub codeAt_run_fold_chain 20 5 (by decide)) d3 hd3_pc trivial
            obtain ⟨d4, hd4_def⟩ : ∃ u, u = rfcSet19.res.toState d3 := ⟨_, rfl⟩
            rw [← hd4_def] at hs19
            have hrs19 : RegsPreserved [.x7, .x28, .x29, .x30] d3 d4 := fun r hr => hd4_def ▸ SymState.regsPreserved rfl d3 _ r hr
            have hm_d4 : ∀ a, d4.getMem a = s.getMem a := fun a => by rw [hd4_def]; exact hm_d3 a
            have hd3_x24 : d3.getReg .x24 = BitVec.ofNat 64 (hiBitsOf v 19) :=
              (hrd19 .x24 (by decide)).trans ((hrd17 .x24 (by decide)).trans ((hd1_eq .x24).trans ((hrd0 .x24 (by decide)).trans hx24)))
            have hshr17 : BitVec.ofNat 64 (hiBitsOf v 19) >>> (17#64 : Word).toNat = BitVec.ofNat 64 (hiBitsOf v 19 >>> 17) := by
              apply BitVec.eq_of_toNat_eq
              have hlt19 : hiBitsOf v 19 < 2 ^ 64 := (hiBitsOf_lt v 19).trans (by decide)
              have hlt_s : hiBitsOf v 19 >>> 17 < 2 ^ 64 := by
                rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt19
              simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt19, Nat.mod_eq_of_lt hlt_s]
            obtain ⟨d5, hst5, hd5_pc, hd5_pairs, hr5, hm5, htr5⟩ :=
              s54_rfc_stage_pairs v 19 (by decide) 1 9 17 d4 (by decide) (by decide) (by decide) (hd4_def ▸ rfl)
                (by rw [hd4_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet19.res, RegFile.get, E.eval, BinOp.eval,
                      (hrd19 .x3 (by decide)).trans ((hrd17 .x3 (by decide)).trans ((hd1_eq .x3).trans ((hrd0 .x3 (by decide)).trans hx3)))]; decide)
                (by rw [hd4_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet19.res, RegFile.get, E.eval, BinOp.eval]; decide)
                (by rw [hd4_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet19.res, RegFile.get, E.eval, BinOp.eval,
                      hd3_x24, show (17#64 : Word).toNat % 64 = 17 from rfl]; exact hshr17)
                (by rw [hd4_def]; simp only [Result.toState, SymState.toState_getReg, rfcSet19.res, RegFile.get, E.eval, BinOp.eval])
                (fun k _ hk2 => by rw [if_pos (by omega)]; exact ⟨(hm_d4 _).trans (hslots k (by omega)).1, (hm_d4 _).trans (hslots k (by omega)).2⟩)
            obtain ⟨u1, hph, hu1_pc, hu1_x17, hrph, hmph⟩ :=
              finish41 d5 hd5_pc ((hr5 .x5 (by decide)).trans ((hrs19 .x5 (by decide)).trans ((hrd19 .x5 (by decide)).trans ((hrd17 .x5 (by decide)).trans ((hd1_eq .x5).trans hd0_x5)))))
            have hmw : MemEqOutside [(0x3600, 0x38d0)] s u1 := fun a ha => by
              rw [hmph a, ← hm_d4 a]; apply hm5 a; intro r hr; rcases (by simpa using hr : r = (pairA 9, pairA 10)) with rfl
              have ha' := ha (0x3600, 0x38d0) (by simp); unfold pairA; omega
            refine ⟨u1, 36, 39, by decide, by decide,
              SafeSteps.of_eq ((((((hd0.trans hd13).trans hd17).trans hd19).trans hs19).trans hst5).trans hph)
                (by simp only [rfcDisp0.res, rfcDisp13.res, rfcDisp17.res, rfcDisp19.res, rfcSet19.res])
                (by simp only [rfcDisp0.res, rfcDisp13.res, rfcDisp17.res, rfcDisp19.res, rfcSet19.res]),
              hu1_pc, hbuf_of_stage u1 hmw (fun p hp => (hmph _).trans ((htr5 p hp).trans ((hm_d4 _).trans (htr p hp)))) (fun i hi => by
                have hi10 : i < 10 := hi
                by_cases hi9 : i < 9
                · have hp := hprev i hi9
                  have hkeep_i : ∀ off < 72, u1.getMem (BitVec.ofNat 64 (pairA i + off)) = s.getMem (BitVec.ofNat 64 (pairA i + off)) :=
                    fun off hoff => (hmph _).trans ((hm5 _ (by intro r hr; rcases (by simpa using hr : r = (pairA 9, pairA 10)) with rfl; rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]; unfold pairA; omega)).trans (hm_d4 _))
                  exact ⟨(hkeep_i 16 (by decide)).trans hp.treeWord,
                    fun h => ⟨(hkeep_i 40 (by decide)).trans (hp.fst h).1, (hkeep_i 48 (by decide)).trans (hp.fst h).2⟩,
                    fun h => ⟨(hkeep_i 56 (by decide)).trans (hp.snd h).1, (hkeep_i 64 (by decide)).trans (hp.snd h).2⟩,
                    fun h => (hkeep_i 0 (by decide)).trans (hp.bits h)⟩
                · obtain rfl : i = 9 := by omega
                  have hp_b := (row91_3_pair_bounds 9 (by decide)).2.2 rfl
                  have hpr := hd5_pairs 0 (by decide)
                  simp only [Nat.add_zero, Nat.mul_zero] at hpr
                  have hpair_eq : (row91 3).pair v 9 = (v 17 42, v 18 42) := by
                    unfold S54F.Row.pair S54F.Row.endAt; rw [hp_b.1, if_neg hp_b.2]; rfl
                  refine ⟨(hmph _).trans ((htr5 9 (by decide)).trans ((hm_d4 _).trans (htr 9 (by decide)))),
                    fun _ => by rw [hpair_eq]; exact ⟨(hmph _).trans (by simpa using hpr.2.1.1), (hmph _).trans (by simpa using hpr.2.1.2)⟩,
                    fun _ => by rw [hpair_eq]; exact ⟨(hmph _).trans (by simpa using hpr.2.2.1), (hmph _).trans (by simpa using hpr.2.2.2)⟩,
                    fun _ => by rw [hpair_eq, hp_b.1, hmph]; simpa using hpr.1⟩),
              by rw [if_neg hc13]; exact hu1_x17,
              fun r hr => (hrph r (not_mem_sub (by decide) hr)).trans <|
                (hr5 r (not_mem_sub (by decide) hr)).trans <|
                (hrs19 r (not_mem_sub (by decide) hr)).trans <|
                (hrd19 r (not_mem_sub (by decide) hr)).trans <|
                (hrd17 r (not_mem_sub (by decide) hr)).trans <|
                (hd1_eq r).trans (hrd0 r (not_mem_sub (by decide) hr)),
              hmw⟩
          · -- `c ∉ {13, 17, 19}` -> jumps straight to `RFC 41`
            have hd3_pc : d3.pc = RFC 41 := by
              rw [hd3_def]
              simp only [Result.toState, SymState.toState_pc, rfcDisp19.res, E.eval, CmpOp.eval,
                (hrd17 .x5 (by decide)).trans ((hd1_eq .x5).trans hd0_x5),
                show (BitVec.ofNat 64 c != 19#64) = true from bne_iff_ne.mpr (Survive.Fold91.ofNat_ne (by omega) (by decide) hceq19)]
              decide
            obtain ⟨u1, hph, hu1_pc, hu1_x17, hrph, hmph⟩ :=
              finish41 d3 hd3_pc ((hrd19 .x5 (by decide)).trans ((hrd17 .x5 (by decide)).trans ((hd1_eq .x5).trans hd0_x5)))
            have hst_eq : stagedPairs c = stagedPairs (c - 1) := by
              unfold stagedPairs; split_ifs <;> omega
            have hmw_u1 : ∀ a, u1.getMem a = s.getMem a := fun a => (hmph a).trans (hm_d3 a)
            refine ⟨u1, 15, 18, by decide, by decide,
              SafeSteps.of_eq ((((hd0.trans hd13).trans hd17).trans hd19).trans hph)
                (by simp only [rfcDisp0.res, rfcDisp13.res, rfcDisp17.res, rfcDisp19.res])
                (by simp only [rfcDisp0.res, rfcDisp13.res, rfcDisp17.res, rfcDisp19.res]),
              hu1_pc, hbuf_of_stage u1 (fun a _ => hmw_u1 a) (fun p hp => (hmw_u1 _).trans (htr p hp))
                (fun i hi => by
                  rw [hst_eq] at hi; have hp := hprev i hi
                  exact ⟨(hmw_u1 _).trans hp.treeWord,
                    fun h => ⟨(hmw_u1 _).trans (hp.fst h).1, (hmw_u1 _).trans (hp.fst h).2⟩,
                    fun h => ⟨(hmw_u1 _).trans (hp.snd h).1, (hmw_u1 _).trans (hp.snd h).2⟩,
                    fun h => (hmw_u1 _).trans (hp.bits h)⟩),
              by rw [if_neg hc13]; exact hu1_x17,
              fun r hr => (hrph r (not_mem_sub (by decide) hr)).trans <|
                (hrd19 r (not_mem_sub (by decide) hr)).trans <|
                (hrd17 r (not_mem_sub (by decide) hr)).trans <|
                (hd1_eq r).trans (hrd0 r (not_mem_sub (by decide) hr)),
              fun a _ => hmw_u1 a⟩
  obtain ⟨u1, k0, cy0, hk0, hcy0, hsteps0, hu1_pc, hbuf1, hu1_x17, hr0, hm0⟩ := hdisp
  -- 49..57: `rfcLoopInit`
  have hli := symRun_safe_sound rfcLoopInit (CodeAt.sub codeAt_run_fold_chain 49 9 (by decide)) u1 hu1_pc trivial
  set u2 := rfcLoopInit.res.toState u1
  have hr_li : RegsPreserved [.x5, .x7, .x11, .x12, .x14, .x16, .x28, .x29, .x30] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_x3 : u2.getReg .x3 = 0x1000#64 := (hr_li .x3 (by decide)).trans ((hr0 .x3 (by decide)).trans hx3)
  have hu2_x12 : u2.getReg .x12 = ADDR_HOUT := by
    simp only [u2, Result.toState, SymState.toState_getReg, rfcLoopInit.res, RegFile.get, E.eval, BinOp.eval,
      (hr0 .x3 (by decide)).trans hx3]; decide
  have hu2_node : NodeRegs u2 .x28 .x29 .x30 x := by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [u2, Result.toState, SymState.toState_getReg, rfcLoopInit.res, RegFile.get, E.eval, BinOp.eval,
        (hr0 .x10 (by decide)).trans hnode.1, (hr0 .x11 (by decide)).trans hnode.2.1,
        (hr0 .x12 (by decide)).trans hnode.2.2, BitVec.add_zero]
  have hwalk := s54_rfc_walk_loop lf c hlf hc v 42 0 x u2 (by decide) (by decide) rfl
    (s54FoldBufs_keep hc hbuf1 fun _ _ _ => rfl)
    hu2_x3 rfl (by simp only [u2, Result.toState, SymState.toState_getReg, rfcLoopInit.res, RegFile.get, E.eval, BinOp.eval]; decide)
    rfl hu2_x12 ((hr_li .x13 (by decide)).trans ((hr0 .x13 (by decide)).trans hx13))
    rfl rfl ((hr_li .x17 (by decide)).trans hu1_x17) hu2_node
  -- Combine pre + loop + `rfcRet` (`82..84`) + `jalr x0, x1, 0` (`85`)
  refine ((SafeSimRun.steps_then (hsteps0.trans hli) hwalk).then_steps_var (M := 4) ?_).conseq
    (by simp only [rfcLoopInit.res]; omega) (fun _ _ _ h _ => h)
  rintro u3 w k1 ⟨c', ⟨hu3_pc, hu3_node, hbuf3, hr3, hm3, hcost3⟩, _, rfl⟩ _
  have hrt := symRun_safe_sound rfcRet (CodeAt.sub codeAt_run_fold_chain 82 3 (by decide)) u3 hu3_pc trivial
  set u4 := rfcRet.res.toState u3
  have hr_rt : RegsPreserved [.x10, .x11, .x12] u3 u4 := SymState.regsPreserved rfl u3 _
  have hret := SafeSteps.of_ret codeAt_run_fold_chain 85 rfl u4 rfl
  set t := u4.setPC (u4.getReg .x1 &&& ~~~1#64)
  have hu4_x1 : u4.getReg .x1 = s.getReg .x1 :=
    (hr_rt .x1 (by decide)).trans <| (hr3 .x1 (by decide)).trans <| (hr_li .x1 (by decide)).trans (hr0 .x1 (by decide))
  refine ⟨4, 4, t, le_rfl, SafeSteps.of_eq (hrt.trans hret) (by decide) (by decide),
    show u4.getReg .x1 &&& ~~~1#64 = _ by rw [hu4_x1],
    ⟨by simp only [t, u4, MachineState.getReg_setPC, Result.toState, SymState.toState_getReg, rfcRet.res, RegFile.get, E.eval, BinOp.eval, hu3_node.1, BitVec.add_zero],
     by simp only [t, u4, MachineState.getReg_setPC, Result.toState, SymState.toState_getReg, rfcRet.res, RegFile.get, E.eval, BinOp.eval, hu3_node.2.1, BitVec.add_zero],
     by simp only [t, u4, MachineState.getReg_setPC, Result.toState, SymState.toState_getReg, rfcRet.res, RegFile.get, E.eval, BinOp.eval, hu3_node.2.2, BitVec.add_zero]⟩,
    s54FoldBufs_keep hc hbuf3 (fun _ _ _ => rfl),
    fun r hr => MachineState.getReg_setPC.trans <|
      (hr_rt r (not_mem_sub (by decide) hr)).trans <|
      (hr3 r (not_mem_sub (by decide) hr)).trans <|
      (hr_li r (not_mem_sub (by decide) hr)).trans (hr0 r (not_mem_sub (by decide) hr)),
    fun a ha => (hm3 a ha).trans (hm0 a fun r hr => ha r (by simp [show r = (0x3600, 0x38d0) by simpa using hr])), ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero, show rfcLoopInit.res.cycles = 9 from rfl] at hcost3 ⊢
  omega

/-! ### 5. `CODE_ht_tree` (`194..237`, `0x16e8 -> S54_PC_ms_search`) & Full `s54_ht_tree_safe` -/

shrincs_block htLfInit := symRun {} ((CODE_ht_tree.drop 194).take  2) (HT 194)  6
shrincs_block htLfPre  := symRun {} ((CODE_ht_tree.drop 196).take  7) (HT 196) 10
shrincs_block htChPre  := symRun {} ((CODE_ht_tree.drop 203).take  6) (HT 203) 10
shrincs_block htChPost := symRun {} ((CODE_ht_tree.drop 210).take  9) (HT 210) 14
shrincs_block htLfHdr  := symRun {} ((CODE_ht_tree.drop 219).take 10) (HT 219) 14
shrincs_block htLfCp   := symRun {} ((CODE_ht_tree.drop 229).take  5) (HT 229)  8
shrincs_block htLfNxt  := symRun {} ((CODE_ht_tree.drop 234).take  3) (HT 234)  6

private theorem s54_ht_copy6 (src0 dst0 : Nat) (hsrc8 : src0 % 8 = 0) (hdst8 : dst0 % 8 = 0)
    (hsrc_hi : src0 + 64 ≤ 0x4000) (hdst_lo : 0x70000 ≤ dst0) (hdst_hi : dst0 + 64 ≤ 0x7ce00) :
    ∀ (k : Nat) (s : MachineState), k < 6 →
      s.pc = HT 229 →
      s.getReg .x10 = BitVec.ofNat 64 (src0 + 8 * k) →
      s.getReg .x11 = BitVec.ofNat 64 (dst0 + 8 * k) →
      s.getReg .x12 = BitVec.ofNat 64 (dst0 + 48) →
      ∃ t, SafeSteps s54KgImage s (5 * (6 - k)) (5 * (6 - k)) t ∧
        t.pc = HT 234 ∧
        (∀ j, k ≤ j → j < 6 → t.getMem (BitVec.ofNat 64 (dst0 + 16 + 8 * j)) = s.getMem (BitVec.ofNat 64 (src0 + 16 + 8 * j))) ∧
        RegsPreserved [.x5, .x10, .x11] s t ∧
        MemEqOutside [(dst0 + 16 + 8 * k, dst0 + 64)] s t := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  intro k
  -- Induct on `m = 6 - k`
  suffices h : ∀ (m k : Nat) (s : MachineState), k + m = 6 → m > 0 →
      s.pc = HT 229 →
      s.getReg .x10 = BitVec.ofNat 64 (src0 + 8 * k) →
      s.getReg .x11 = BitVec.ofNat 64 (dst0 + 8 * k) →
      s.getReg .x12 = BitVec.ofNat 64 (dst0 + 48) →
      ∃ t, SafeSteps s54KgImage s (5 * m) (5 * m) t ∧
        t.pc = HT 234 ∧
        (∀ j, k ≤ j → j < 6 → t.getMem (BitVec.ofNat 64 (dst0 + 16 + 8 * j)) = s.getMem (BitVec.ofNat 64 (src0 + 16 + 8 * j))) ∧
        RegsPreserved [.x5, .x10, .x11] s t ∧
        MemEqOutside [(dst0 + 16 + 8 * k, dst0 + 64)] s t by
    intro s hk hpc hx10 hx11 hx12
    exact h (6 - k) k s (by omega) (by omega) hpc hx10 hx11 hx12
  intro m
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m' ih =>
    intro k s hkm _ hpc hx10 hx11 hx12
    have ha10 : BitVec.ofNat 64 (src0 + 8 * k) + 16#64 = BitVec.ofNat 64 (src0 + 16 + 8 * k) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have ha11 : BitVec.ofNat 64 (dst0 + 8 * k) + 16#64 = BitVec.ofNat 64 (dst0 + 16 + 8 * k) := by
      rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hstep := symRun_safe_sound htLfCp (CodeAt.sub codeAt_ht_tree 229 5 (by decide)) s hpc (by
      simp only [Result.obligsSafe, htLfCp.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        hx10, hx11, ha10, ha11]
      exact ⟨safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega)),
             safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega))⟩)
    set u := htLfCp.res.toState s
    have hru : RegsPreserved [.x5, .x10, .x11] s u := SymState.regsPreserved rfl s _
    have hu_mem : ∀ a : Word, u.getMem a =
        if a = BitVec.ofNat 64 (dst0 + 16 + 8 * k) then s.getMem (BitVec.ofNat 64 (src0 + 16 + 8 * k))
        else s.getMem a := fun a => by
      simp only [u, Result.toState, SymState.toState_getMem, htLfCp.res, memEval_cons, memEval_nil,
        Addr.eval, E.eval, BinOp.eval, hx10, hx11, ha10, ha11]
    have hu_x10 : u.getReg .x10 = BitVec.ofNat 64 (src0 + 8 * (k + 1)) := by
      simp only [u, Result.toState, SymState.toState_getReg, htLfCp.res, RegFile.get, E.eval, BinOp.eval, hx10, bv_add8]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu_x11 : u.getReg .x11 = BitVec.ofNat 64 (dst0 + 8 * (k + 1)) := by
      simp only [u, Result.toState, SymState.toState_getReg, htLfCp.res, RegFile.get, E.eval, BinOp.eval, hx11, bv_add8]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hu_pc : u.pc = if m' = 0 then HT 234 else HT 229 := by
      simp only [u, Result.toState, SymState.toState_pc, htLfCp.res, E.eval, CmpOp.eval, BinOp.eval, hx11, hx12, bv_add8]
      have hult : (BitVec.ofNat 64 (dst0 + 8 * k + 8)).ult (BitVec.ofNat 64 (dst0 + 48)) = decide (dst0 + 8 * k + 8 < dst0 + 48) := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : dst0 + 8 * k + 8 < 2 ^ 64),
          bv_ofNat_toNat_of_lt (by omega : dst0 + 48 < 2 ^ 64)]
      rw [hult]
      by_cases hm0 : m' = 0
      · subst hm0; rw [if_pos rfl, decide_eq_false (by omega)]; decide
      · rw [if_neg hm0, decide_eq_true (by omega)]; decide
    have hmu : MemEqOutside [(dst0 + 16 + 8 * k, dst0 + 64)] s u := fun a ha => by
      have ha' := ha (dst0 + 16 + 8 * k, dst0 + 64) (by simp)
      rw [hu_mem, if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha'; omega)]
    cases m' with
    | zero =>
      rw [if_pos rfl] at hu_pc
      refine ⟨u, SafeSteps.of_eq hstep (by decide) (by decide), hu_pc, fun j hj1 hj2 => by
        obtain rfl : j = k := by omega
        rw [hu_mem, if_pos rfl], hru, hmu⟩
    | succ m'' =>
      rw [if_neg (by omega)] at hu_pc
      obtain ⟨t, hst2, ht_pc, ht_cp, hr2, hm2⟩ := ih (k + 1) u (by omega) (by omega) hu_pc hu_x10 hu_x11
        ((hru .x12 (by decide)).trans hx12)
      refine ⟨t, SafeSteps.of_eq (hstep.trans hst2) (by simp only [htLfCp.res]; omega) (by simp only [htLfCp.res]; omega),
        ht_pc, fun j hj1 hj2 => ?_,
        hru.trans hr2 (fun _ h => h) (fun _ h => h), fun a ha => ?_⟩
      · by_cases hjk : j = k
        · subst hjk
          rw [hm2 _ (by intro r hr; rcases (by simpa using hr : r = (dst0 + 16 + 8 * (j + 1), dst0 + 64)) with rfl
                        rw [bv_ofNat_toNat_of_lt (by omega)]; omega), hu_mem, if_pos rfl]
        · rw [ht_cp j (by omega) hj2, hu_mem,
            if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega))]
      · have ha' := ha (dst0 + 16 + 8 * k, dst0 + 64) (by simp)
        rw [hm2 a (by intro r hr; rcases (by simpa using hr : r = (dst0 + 16 + 8 * (k + 1), dst0 + 64)) with rfl; omega),
            hmu a ha]

private theorem s54_hiBits_step (v : S54F.Table) (c : Nat) (hc : c < 22) (w : Nat → Node) :
    (BitVec.ofNat 64 (hiBitsOf v c) ||| (BitVec.ofNat 64 (nodeHiBit (w 42)) <<< c)) =
      BitVec.ofNat 64 (hiBitsOf (Function.update v c w) (c + 1)) := by
  have heq_prefix : ∀ k ≤ c, hiBitsOf (Function.update v c w) k = hiBitsOf v k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [hiBitsOf, ih (by omega), Function.update_of_ne (show k ≠ c by omega)]
  have hstep : hiBitsOf (Function.update v c w) (c + 1) = hiBitsOf v c ||| (nodeHiBit (w 42) <<< c) := by
    simp only [hiBitsOf, heq_prefix c le_rfl, Function.update_self]
  rw [hstep]
  apply BitVec.eq_of_toNat_eq
  have h1 : hiBitsOf v c < 2 ^ 64 := (hiBitsOf_lt v c).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : nodeHiBit (w 42) <<< c < 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    have hb := nodeHiBit_lt2 (w 42)
    have hp : 2 ^ c ≤ 2 ^ 22 := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : nodeHiBit (w 42) * 2 ^ c ≤ 1 * 2 ^ 22 := Nat.mul_le_mul (by omega) hp
    omega
  have h3 : hiBitsOf v c ||| (nodeHiBit (w 42) <<< c) < 2 ^ 64 := Nat.or_lt_two_pow h1 h2
  have hnb : nodeHiBit (w 42) < 2 ^ 64 := lt_of_lt_of_le (nodeHiBit_lt2 _) (by decide)
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt h2]

private theorem s54_pairAt_update {c : Nat} {v : S54F.Table} {w : Nat → Node} {i : Nat} {s : MachineState}
    (hc : c < 22) (hi : i < stagedPairs c) (hp : Survive.Fold91.PairAt (row91 3) 0 c v i s) :
    Survive.Fold91.PairAt (row91 3) 0 (c + 1) (Function.update v c w) i s := by
  have hbd : (row91 3).left i < c ∧ (¬ (row91 3).pad i → (row91 3).left i + 1 < c) := by
    have hcheck : ∀ c' < 22, ∀ i' < stagedPairs c',
        (row91 3).left i' < c' ∧ (¬ (row91 3).pad i' → (row91 3).left i' + 1 < c') := by decide +kernel
    exact hcheck c hc i hi
  have hpeq : (row91 3).pair (Function.update v c w) i = (row91 3).pair v i := by
    unfold S54F.Row.pair S54F.Row.endAt
    rw [Function.update_of_ne (by omega)]
    split
    · rfl
    next hnp => rw [Function.update_of_ne (by have := hbd.2 hnp; omega)]
  refine ⟨hp.treeWord, fun _ => by rw [hpeq]; exact hp.fst hbd.1,
    fun h => by rw [hpeq]; exact hp.snd (or_iff_not_imp_left.mpr hbd.2),
    fun _ => by
      rw [hpeq]
      have h0 := hp.bits hbd.1
      by_cases hpad : (row91 3).pad i
      · simp only [S54F.Row.pair, hpad, ↓reduceIte] at h0 ⊢
        by_cases h1 : (row91 3).left i + 1 < c
        · rw [if_pos h1] at h0; rw [if_pos (by omega)]; exact h0
        · rw [if_neg h1] at h0
          by_cases h2 : (row91 3).left i + 1 < c + 1
          · rw [if_pos h2]; exact h0
          · rw [if_neg h2]; exact h0
      · have h1 := hbd.2 hpad
        rw [if_pos h1] at h0; rw [if_pos (by omega)]; exact h0⟩

/-- Inner loop `203..218` of `CODE_ht_tree`: runs `c` chains (`0..21`) for leaf `lf`,
matching `(row91 3).runM (address 0 lf) (row91 3).top (startOf 3 co lf) c`. -/
private theorem s54_ht_leaf_chains_safe (co : List Nat) (lf : Nat) (hlf : lf < 412) :
    ∀ (c : Nat) (s : MachineState), c ≤ 22 →
      s.pc = HT 203 →
      s.getReg .x3 = 0x1000#64 →
      s.getReg .x21 = (BitVec.ofNat 64 3 <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) →
      s.getReg .x24 = 0#64 →
      s.getReg .x25 = BitVec.ofNat 64 (0x10000 + 528 * lf) →
      s.getReg .x27 = 0#64 →
      DataAt (paddedFoldTable (row91 3)) 0x3900 s →
      s.getMem 0x0ff8#64 = 0#64 →
      s.getMem 0x1008#64 = 0#64 →
      (∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64) →
      (∀ i < 10, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64) →
      lowAt s (0x1610 + 16 * 13) 0 →
      (∀ j < 22, NodeAt s (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * j)) (startOf 3 co lf j)) →
      SafeSimRun s54KgImage s ((row91 3).runM (address 0 lf) (row91 3).top (startOf 3 co lf) c) (1168 * c)
        (fun t v k =>
          t.pc = (if c = 22 then HT 219 else HT 203) ∧
          t.getReg .x24 = BitVec.ofNat 64 (hiBitsOf v c) ∧
          t.getReg .x25 = BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c) ∧
          t.getReg .x27 = BitVec.ofNat 64 c ∧
          DataAt (paddedFoldTable (row91 3)) 0x3900 t ∧
          t.getMem 0x0ff8#64 = 0#64 ∧
          t.getMem 0x1008#64 = 0#64 ∧
          (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64) ∧
          (∀ i < 10, t.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64) ∧
          (∀ i < stagedPairs (c - 1), Survive.Fold91.PairAt (row91 3) 0 c v i t) ∧
          (∀ j < c, lowAt t (0x1610 + 16 * j) (v j 42)) ∧
          (c ≤ 13 → lowAt t (0x1610 + 16 * 13) 0) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x24, .x25, .x27, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x1610, 0x1770), (0x3600, 0x38d0)] s t ∧
          Cost k (1346 * c) (42 * c)) := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  intro c
  induction c with
  | zero =>
    intro s _ hpc hx3 hx21 hx24 hx25 hx27 hro hz0 htw hzs htr hpad13 _
    rw [S54F.Row.runM]
    refine (SafeSimRun.of_steps_val (fun _ _ => 0) (SafeSteps.refl s)).conseq (by decide) ?_
    rintro t v k ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simpa using hpc, hx24, by simpa using hx25, hx27, hro, hz0, htw, hzs, htr,
      fun i hi => by simp [stagedPairs] at hi, fun j hj => by omega, fun _ => hpad13,
      RegsPreserved.refl _ _, fun _ _ => rfl, by simp [Cost]⟩
  | succ c ih =>
    intro s hc hpc hx3 hx21 hx24 hx25 hx27 hro hz0 htw hzs htr hpad13 hstarts
    rw [S54F.Row.runM]
    have hprev := ih s (by omega) hpc hx3 hx21 hx24 hx25 hx27 hro hz0 htw hzs htr hpad13 hstarts
    refine (SafeSimRun.bind_flat (m₂ := 1168) hprev fun u0 v k1
        ⟨hu0_pc, hu0_x24, hu0_x25, hu0_x27, hro0, hz0_0, htw0, hzs0, htr0, hst0, hsl0, hpad0, hr0, hm0, hcost0⟩ _ => ?_).conseq
      (by omega) (fun _ _ _ h _ => h)
    rw [if_neg (by omega)] at hu0_pc
    have hu0_x3 : u0.getReg .x3 = 0x1000#64 := (hr0 .x3 (by decide)).trans hx3
    have hu0_x21 : u0.getReg .x21 = (BitVec.ofNat 64 3 <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) :=
      (hr0 .x21 (by decide)).trans hx21
    -- 203..208: `htChPre`
    have ha25_8 : BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c) + 8#64 = BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c + 8) := bv_add8 _
    have ha25_16 : BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c) + 16#64 = BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c + 16) := bv_add16 _
    have hpre := symRun_safe_sound htChPre (CodeAt.sub codeAt_ht_tree 203 6 (by decide)) u0 hu0_pc (by
      simp only [Result.obligsSafe, htChPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
        hu0_x25, ha25_8, ha25_16, BitVec.add_zero]
      exact ⟨safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega)),
             safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega)),
             safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega))⟩)
    set u1 := htChPre.res.toState u0
    have hr1 : RegsPreserved [.x10, .x11, .x12, .x13, .x25] u0 u1 := SymState.regsPreserved rfl u0 _
    -- 209: `jal x1, 0x1798` (`RFC 0`)
    have hcode209 : CodeAt s54KgImage (HT 209) [0x074000ef#32] := CodeAt.sub codeAt_ht_tree 209 1 (by decide)
    obtain ⟨u2, hcall, hu2_pc, hu2_x1, hu2_x1a, hr2, hm2⟩ :=
      s54_call_safe hcode209 rfl (by decide : HT 209 + signExtend21 116#21 = RFC 0) u1 rfl
    have hst_c : NodeAt u0 (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c)) (startOf 3 co lf c) := by
      have h0 := hstarts c (by omega)
      have hk : ∀ off ∈ ([0, 8, 16] : List Nat),
          u0.getMem (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c + off)) =
          s.getMem (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c + off)) := fun off hoff => by
        have : off = 0 ∨ off = 8 ∨ off = 16 := by simpa using hoff
        exact hm0 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0)) with rfl | rfl | rfl <;>
                        (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
      rw [NodeAt, bv_add8, bv_add16] at h0 ⊢
      exact ⟨(hk 0 (by simp)).trans h0.1, (hk 8 (by simp)).trans h0.2.1, (hk 16 (by simp)).trans h0.2.2⟩
    have hu2_node : NodeRegs u2 .x10 .x11 .x12 (startOf 3 co lf c) := by
      refine ⟨(hr2 .x10 (by decide)).trans ?_, (hr2 .x11 (by decide)).trans ?_, (hr2 .x12 (by decide)).trans ?_⟩ <;>
        simp only [u1, Result.toState, SymState.toState_getReg, htChPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hu0_x25, ha25_8, ha25_16, BitVec.add_zero]
      · exact hst_c.1
      · rw [← ha25_8]; exact hst_c.2.1
      · rw [← ha25_16]; exact hst_c.2.2
    have hu2_x13 : u2.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 := by
      rw [hr2 .x13 (by decide)]
      simp only [u1, Result.toState, SymState.toState_getReg, htChPre.res, RegFile.get, E.eval, BinOp.eval,
        hu0_x27, hu0_x21, show (28#64 : Word).toNat % 64 = 28 from rfl]
      rw [BitVec.or_comm, ← packHdr0_fHt 3 lf c (by decide) (by omega) (by omega)]
    have htop_c : (row91 3).top c = 42 := rfl
    have hwidth_c : (row91 3).width c = 43 := rfl
    have hfold := s54_run_fold_chain_safe lf c hlf (by omega) v (startOf 3 co lf c) u2 hu2_pc
      ((hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans hu0_x3))
      hu2_node hu2_x13
      ((hr2 .x24 (by decide)).trans ((hr1 .x24 (by decide)).trans hu0_x24))
      (fun i hi => (hm2 _).trans (hro0 i hi)) ((hm2 _).trans hz0_0) ((hm2 _).trans htw0)
      (fun i hi => (hm2 _).trans (hzs0 i hi)) (fun i hi => (hm2 _).trans (htr0 i hi))
      (fun i hi => by
        have hp := hst0 i hi
        exact ⟨(hm2 _).trans hp.treeWord,
          fun h => ⟨(hm2 _).trans (hp.fst h).1, (hm2 _).trans (hp.fst h).2⟩,
          fun h => ⟨(hm2 _).trans (hp.snd h).1, (hm2 _).trans (hp.snd h).2⟩,
          fun h => (hm2 _).trans (hp.bits h)⟩)
      (fun k hk => ⟨(hm2 _).trans (hsl0 k hk).1, (hm2 _).trans (hsl0 k hk).2⟩)
      (fun h13 => ⟨(hm2 _).trans (hpad0 (by omega)).1, (hm2 _).trans (hpad0 (by omega)).2⟩)
    rw [show (row91 3).top c = 42 from rfl, show (row91 3).start (row91 3).top c = 0 from rfl]
    have hbody_raw : SafeSimRun s54KgImage u0
        ((row91 3).walkM (address 0 lf) v c 42 0 (startOf 3 co lf c))
        (htChPre.res.steps + 1 + 1152 + 9)
        (fun u4 w k2 =>
          u4.pc = (if c + 1 = 22 then HT 219 else HT 203) ∧
          u4.getReg .x24 = BitVec.ofNat 64 (hiBitsOf (Function.update v c w) (c + 1)) ∧
          u4.getReg .x25 = BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * (c + 1)) ∧
          u4.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
          DataAt (paddedFoldTable (row91 3)) 0x3900 u4 ∧
          u4.getMem 0x0ff8#64 = 0#64 ∧
          u4.getMem 0x1008#64 = 0#64 ∧
          (∀ i < 4, u4.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64) ∧
          (∀ i < 10, u4.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64) ∧
          (∀ i < stagedPairs (c + 1 - 1), Survive.Fold91.PairAt (row91 3) 0 (c + 1) (Function.update v c w) i u4) ∧
          (∀ j < c + 1, lowAt u4 (0x1610 + 16 * j) ((Function.update v c w) j 42)) ∧
          (c + 1 ≤ 13 → lowAt u4 (0x1610 + 16 * 13) 0) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x16, .x17, .x24, .x25, .x27, .x28, .x29, .x30, .x31] u0 u4 ∧
          MemEqOutside [(0x1000, 0x1060), (0x1610, 0x1770), (0x3600, 0x38d0)] u0 u4 ∧
          Cost k2 1346 42) := by
      refine (SafeSimRun.steps_then (hpre.trans hcall) hfold).then_steps_var (M := 9) ?_
      rintro u3 w k2 ⟨c', ⟨hu3_pc, hu3_node, hbuf3, hr3, hm3, hcost3⟩, _, rfl⟩ _
      rw [hu2_x1a] at hu3_pc
      have hu3_pc' : u3.pc = HT 210 := hu3_pc.trans (by decide)
      have hu3_x3 : u3.getReg .x3 = 0x1000#64 :=
        (hr3 .x3 (by decide)).trans ((hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans hu0_x3))
      have hu3_x27 : u3.getReg .x27 = BitVec.ofNat 64 c :=
        (hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hu0_x27))
      have hu3_x24 : u3.getReg .x24 = BitVec.ofNat 64 (hiBitsOf v c) :=
        (hr3 .x24 (by decide)).trans ((hr2 .x24 (by decide)).trans ((hr1 .x24 (by decide)).trans hu0_x24))
      have hshl4 : (BitVec.ofNat 64 c <<< 4 : Word) = BitVec.ofNat 64 (16 * c) := by
        simpa [Nat.mul_comm] using bv_shl_ofNat_64 (a := c) (k := 4) (by decide) (by omega)
      have ha6_0 : (0x1000#64 + BitVec.ofNat 64 (16 * c)) + 1552#64 = BitVec.ofNat 64 (0x1610 + 16 * c) := by
        rw [bv_ofNat_add, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have ha6_8 : (0x1000#64 + BitVec.ofNat 64 (16 * c)) + 1560#64 = BitVec.ofNat 64 (0x1610 + 16 * c + 8) := by
        rw [bv_ofNat_add, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
      have hpost := symRun_safe_sound htChPost (CodeAt.sub codeAt_ht_tree 210 9 (by decide)) u3 hu3_pc' (by
        simp only [Result.obligsSafe, htChPost.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
          hu3_x3, hu3_x27, show (4#64 : Word).toNat % 64 = 4 from rfl, hshl4, ha6_0, ha6_8]
        exact ⟨safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega)),
               safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega))⟩)
      set u4 := htChPost.res.toState u3
      have hr4 : RegsPreserved [.x5, .x6, .x24, .x27] u3 u4 := SymState.regsPreserved rfl u3 _
      have hu4_mem : ∀ a : Word, u4.getMem a =
          if a = BitVec.ofNat 64 (0x1610 + 16 * c + 8) then nodeLo1 (w 42)
          else if a = BitVec.ofNat 64 (0x1610 + 16 * c) then nodeLo0 (w 42)
          else u3.getMem a := fun a => by
        simp only [u4, Result.toState, SymState.toState_getMem, htChPost.res, memEval_cons, memEval_nil,
          Addr.eval, E.eval, BinOp.eval, hu3_x3, hu3_x27, show (4#64 : Word).toNat % 64 = 4 from rfl,
          hshl4, ha6_0, ha6_8, hu3_node.1, hu3_node.2.1]
      have hkeep_not_slot : ∀ a : Nat, (a < 0x1610 ∨ 0x1770 ≤ a) → a < MEMORY_BYTES →
          u4.getMem (BitVec.ofNat 64 a) = u3.getMem (BitVec.ofNat 64 a) := fun a ha hlt => by
        rw [hu4_mem,
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega))]
      have hu4_pc : u4.pc = if c + 1 = 22 then HT 219 else HT 203 := by
        simp only [u4, Result.toState, SymState.toState_pc, htChPost.res, E.eval, CmpOp.eval, BinOp.eval,
          hu3_x27, bv_add1]
        by_cases hc21 : c + 1 = 22
        · rw [if_pos hc21, hc21]; decide
        · rw [if_neg hc21]
          have hlt : BitVec.ult (BitVec.ofNat 64 (c + 1)) 22#64 = true := by
            simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : c + 1 < 2 ^ 64),
              show (22#64 : Word).toNat = 22 from rfl]
            exact decide_eq_true (by omega)
          rw [hlt]; decide
      have hu4_x24 : u4.getReg .x24 = BitVec.ofNat 64 (hiBitsOf (Function.update v c w) (c + 1)) := by
        simp only [u4, Result.toState, SymState.toState_getReg, htChPost.res, RegFile.get, E.eval, BinOp.eval,
          hu3_x24, hu3_node.2.2, hu3_x27, bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c < 64)]
        exact s54_hiBits_step v c (by omega) w
      have hu4_x25 : u4.getReg .x25 = BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * (c + 1)) := by
        rw [hr4 .x25 (by decide), hr3 .x25 (by decide), hr2 .x25 (by decide)]
        simp only [u1, Result.toState, SymState.toState_getReg, htChPre.res, RegFile.get, E.eval, BinOp.eval,
          hu0_x25, bv_add24]; exact congrArg (BitVec.ofNat 64) (by omega)
      have hu4_x27 : u4.getReg .x27 = BitVec.ofNat 64 (c + 1) := by
        simp only [u4, Result.toState, SymState.toState_getReg, htChPost.res, RegFile.get, E.eval, BinOp.eval,
          hu3_x27, bv_add1]
      have hro4 : DataAt (paddedFoldTable (row91 3)) 0x3900 u4 :=
        dataAt_row91_3_keep hbuf3.ro fun i hi => hkeep_not_slot (0x3900 + 8 * i) (by omega) (by omega)
      refine ⟨9, 9, u4, le_rfl, SafeSteps.of_eq hpost (by decide) (by decide),
        hu4_pc, hu4_x24, hu4_x25, hu4_x27, hro4,
        (hkeep_not_slot 0x0ff8 (by omega) (by omega)).trans hbuf3.z0ff8,
        (hkeep_not_slot 0x1008 (by omega) (by omega)).trans hbuf3.treeWord,
        fun i hi => (hkeep_not_slot (0x1020 + 8 * i) (by omega) (by omega)).trans (hbuf3.zeros i hi),
        fun i hi => (hkeep_not_slot (pairA i + 16) (by unfold pairA; omega) (by unfold pairA; omega)).trans (hbuf3.trees i hi),
        fun i hi => by
          rw [Nat.add_sub_cancel] at hi
          have hp3 := s54_pairAt_update (w := w) (by omega) hi (hbuf3.staged i hi)
          have hi10 : i < 10 := by unfold stagedPairs at hi; split_ifs at hi <;> omega
          have hk : ∀ off < 72, u4.getMem (BitVec.ofNat 64 (pairA i + off)) = u3.getMem (BitVec.ofNat 64 (pairA i + off)) :=
            fun off hoff => hkeep_not_slot (pairA i + off) (by unfold pairA; omega) (by unfold pairA; omega)
          exact ⟨(hk 16 (by decide)).trans hp3.treeWord,
            fun h => ⟨(hk 40 (by decide)).trans (hp3.fst h).1, (hk 48 (by decide)).trans (hp3.fst h).2⟩,
            fun h => ⟨(hk 56 (by decide)).trans (hp3.snd h).1, (hk 64 (by decide)).trans (hp3.snd h).2⟩,
            fun h => (hk 0 (by decide)).trans (hp3.bits h)⟩,
        fun j hj => by
          by_cases hjc : j = c
          · subst hjc
            rw [Function.update_self]
            exact ⟨by rw [hu4_mem, if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)), if_pos rfl],
                   by rw [hu4_mem, if_pos rfl]⟩
          · rw [Function.update_of_ne hjc]
            have hkeep_j : ∀ off ∈ ([0, 8] : List Nat),
                u4.getMem (BitVec.ofNat 64 (0x1610 + 16 * j + off)) = u0.getMem (BitVec.ofNat 64 (0x1610 + 16 * j + off)) := by
              intro off hoff; have : off = 0 ∨ off = 8 := by simpa using hoff
              rw [hu4_mem,
                if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
                if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
                hm3 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x3600, 0x38d0)) with rfl | rfl <;>
                          (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hm2]
              rfl
            exact ⟨(hkeep_j 0 (by simp)).trans (hsl0 j (by omega)).1,
                   (hkeep_j 8 (by simp)).trans (hsl0 j (by omega)).2⟩,
        fun hc13 => by
          have hkeep_13 : ∀ off ∈ ([0, 8] : List Nat),
              u4.getMem (BitVec.ofNat 64 (0x1610 + 16 * 13 + off)) = u0.getMem (BitVec.ofNat 64 (0x1610 + 16 * 13 + off)) := by
            intro off hoff; have : off = 0 ∨ off = 8 := by simpa using hoff
            rw [hu4_mem,
              if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
              if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
              hm3 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x3600, 0x38d0)) with rfl | rfl <;>
                        (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hm2]
            rfl
          exact ⟨(hkeep_13 0 (by simp)).trans (hpad0 (by omega)).1,
                 (hkeep_13 8 (by simp)).trans (hpad0 (by omega)).2⟩,
        fun r hr => (hr4 r (not_mem_sub (by decide) hr)).trans <|
          (hr3 r (not_mem_sub (by decide) hr)).trans <|
          (hr2 r (not_mem_sub (by decide) hr)).trans (hr1 r (not_mem_sub (by decide) hr)),
        fun a ha => by
          have ha1 : a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat := ha (0x1000, 0x1060) (by simp)
          have ha2 : a.toNat < 0x1610 ∨ 0x1770 ≤ a.toNat := ha (0x1610, 0x1770) (by simp)
          have ha3 : a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat := ha (0x3600, 0x38d0) (by simp)
          rw [hu4_mem,
            if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha2; omega),
            if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha2; omega),
            hm3 a (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x3600, 0x38d0)) with rfl | rfl; exact ha1; exact ha3),
            hm2 a]
          rfl, ?_⟩
      simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero,
        show htChPre.res.cycles = 6 from rfl, show htChPre.res.steps = 6 from rfl] at hcost3 ⊢
      omega
    have hbody := hbody_raw.map (fun w => Function.update v c w)
    rw [map_eq_bind_pure_comp] at hbody
    refine hbody.conseq (by exact le_rfl) ?_
    rintro u4 _ k2 ⟨w, ⟨hpc4, hx24_4, hx25_4, hx27_4, hro4, hz0_4, htw4, hzs4, htr4, hst4, hsl4, hpad4, hr4, hm4, hcost4⟩, rfl⟩ _
    refine ⟨hpc4, hx24_4, hx25_4, hx27_4, hro4, hz0_4, htw4, hzs4, htr4, hst4, hsl4, hpad4,
      hr0.trans hr4 (fun _ h => h) (fun _ h => h),
      fun a ha => (hm4 a ha).trans (hm0 a ha),
      ht_cost_mono (ht_cost_add hcost0 hcost4) (by omega) (by omega)⟩

private theorem packHdr0_wotsLeaf_add (lf hiMask : Nat) (hlf : lf < 412) (hhi : hiMask < 8) :
    (((BitVec.ofNat 64 3 <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) + 256#64) ||| (BitVec.ofNat 64 hiMask <<< 40) =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 hiMask := by
  have hbase : ((BitVec.ofNat 64 3 <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) : Word) + 256#64 =
      packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF
    simp only [BitVec.ofNat_eq_ofNat, BitVec.zero_or, BitVec.or_zero,
      show (0#64 : Word) <<< 28 = 0#64 from rfl, show (0#64 : Word) <<< 33 = 0#64 from rfl,
      show (0#64 : Word) <<< 40 = 0#64 from rfl,
      show (1#64 : Word) <<< 8 = 256#64 from rfl,
      show (3#64 : Word) <<< 12 = 12288#64 from rfl]
    have hlf16 : (BitVec.ofNat 64 lf <<< 16 : Word) = BitVec.ofNat 64 (lf * 2 ^ 16) :=
      bv_shl_ofNat_64 (by decide) (by omega)
    rw [hlf16]
    have or_shift16 (a b : Nat) (ha : a < 2 ^ 16) : a ||| (b * 2 ^ 16) = a + b * 2 ^ 16 := by
      apply Nat.eq_of_testBit_eq; intro i
      have h2 : (b * 2 ^ 16 + a).testBit i = if i < 16 then a.testBit i else b.testBit (i - 16) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        split_ifs with hi
        · have hd : 2 ^ 16 = 2 ^ i * 2 ^ (16 - i) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hd, show b * (2 ^ i * 2 ^ (16 - i)) = 2 ^ i * (b * 2 ^ (16 - i)) by ring,
              Nat.mul_add_div (Nat.two_pow_pos i),
              show b * 2 ^ (16 - i) = 2 * (b * 2 ^ (16 - i - 1)) by
                rw [← Nat.mul_left_comm, ← Nat.pow_succ']; congr 2; omega,
              Nat.mul_add_mod]
        · have hd : 2 ^ i = 2 ^ 16 * 2 ^ (i - 16) := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hd, ← Nat.div_div_eq_div_mul, Nat.mul_comm b, Nat.mul_add_div (by decide : 0 < 2 ^ 16),
              Nat.div_eq_of_lt ha, Nat.add_zero]
      rw [Nat.testBit_or, Nat.add_comm, h2, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      split_ifs with hi
      · simp [show ¬(16 ≤ i) by omega]
      · have : a.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this, show 16 ≤ i by omega]
    have hd1 : (12288 : Nat) ||| (lf * 2 ^ 16) = 12288 + lf * 2 ^ 16 := or_shift16 12288 lf (by decide)
    have hd2 : (256 : Nat) ||| 12288 = 256 + 12288 := by decide
    have hd3 : (256 + 12288) ||| (lf * 2 ^ 16) = 256 + 12288 + lf * 2 ^ 16 := or_shift16 (256 + 12288) lf (by decide)
    simp only [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lf * 2 ^ 16 < 2 ^ 64),
      show (12288 % 2 ^ 64 : Nat) = 12288 from rfl,
      show (256 % 2 ^ 64 : Nat) = 256 from rfl, hd1, hd2, hd3]
    omega
  rw [hbase]
  exact packHdr0_or_hiMask KIND_WOTS_LEAF 3 lf 0 0 hiMask (by omega)

/-- Section 5: `CODE_ht_tree` `194..237` (`0x16e8 -> S54_PC_ms_search`), matching
`seqM (fun lf => htLeafM 3 0 lf co false) 412 0` and producing `TipStaged128 u (ls.map Prod.fst)`. -/
private theorem s54_ht_leaves_safe (co : List Nat) (s : MachineState)
    (hpc : s.pc = HT 194)
    (hx2 : s.getReg .x2 = 0xfffd30#64)
    (hx3 : s.getReg .x3 = 0x1000#64)
    (hro : DataAt (paddedFoldTable (row91 3)) 0x3900 s)
    (hz0 : s.getMem 0x0ff8#64 = 0#64)
    (htw : s.getMem 0x1008#64 = 0#64)
    (hzs : ∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64)
    (htr : ∀ i < 10, s.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64)
    (hztip : ∀ lf < 412, s.getMem (BitVec.ofNat 64 (0x70000 + 128 * lf + 8)) = 0#64)
    (hstarts : ∀ lf < 412, ∀ c < 22, NodeAt s (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * c)) (startOf 3 co lf c)) :
    SafeSimRun s54KgImage s (seqM (fun lf => htLeafM 3 0 lf co false) 412 0) (412 * 25750 + 3)
      (fun t ls k =>
        t.pc = S54_PC_ms_search ∧
        t.getReg .x2 = 0xfffd30#64 ∧
        t.getReg .x3 = 0x1000#64 ∧
        t.getMem 0x1008#64 = 0#64 ∧
        t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        TipStaged128 t (ls.map Prod.fst) ∧
        MemEqOutside [(0x1000, 0x1060), (0x1610, 0x1770), (0x3600, 0x38d0), (0x70000, 0x7ce00)] s t ∧
        Cost k (412 * 29670 + 3) (412 * 924)) := by
  have hmb := mem_bytes_val_ht; have hvl := vm_lo_val_ht
  have hinit := symRun_safe_sound htLfInit (CodeAt.sub codeAt_ht_tree 194 2 (by decide)) s hpc trivial
  set u0 := htLfInit.res.toState s
  have hru0 : RegsPreserved [.x23, .x25] s u0 := SymState.regsPreserved rfl s _
  let I : Nat → List (List Node × Active) → MachineState → Prop := fun lf acc t =>
    t.pc = (if lf = 412 then HT 237 else HT 196) ∧
    acc.length = lf ∧
    t.getReg .x2 = 0xfffd30#64 ∧
    t.getReg .x3 = 0x1000#64 ∧
    t.getReg .x23 = BitVec.ofNat 64 lf ∧
    t.getReg .x25 = BitVec.ofNat 64 (0x10000 + 528 * lf) ∧
    DataAt (paddedFoldTable (row91 3)) 0x3900 t ∧
    t.getMem 0x0ff8#64 = 0#64 ∧
    t.getMem 0x1008#64 = 0#64 ∧
    (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x1020 + 8 * i)) = 0#64) ∧
    (∀ i < 10, t.getMem (BitVec.ofNat 64 (pairA i + 16)) = 0#64) ∧
    (∀ j < 412, t.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 8)) = 0#64) ∧
    (∀ j < lf,
      let xs := (acc.map Prod.fst).getD j []
      xs.length = 3 ∧
      t.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 8)) = 0#64 ∧
      (∀ k < 3,
        t.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 16 + 16 * k)) = nodeLo0 (xs.getD k 0) ∧
        t.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 24 + 16 * k)) = nodeLo1 (xs.getD k 0)) ∧
      t.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 64)) =
        packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 j 0 0 (hiMaskOf xs)) ∧
    MemEqOutside [(0x1000, 0x1060), (0x1610, 0x1770), (0x3600, 0x38d0), (0x70000, 0x7ce00)] s t
  have hloop := safeSeqM_run (image := s54KgImage) (f := fun lf => htLeafM 3 0 lf co false)
    (I := I) (n := 412) (m := 25750) (K := 29670) (B := 924) (fun lf acc t hlf hI => by
      obtain ⟨ht_pc, hlen, ht_x2, ht_x3, ht_x23, ht_x25, hro_t, hz0_t, htw_t, hzs_t, htr_t, hztip_t, htips_t, hm_t⟩ := hI
      rw [if_neg (by omega)] at ht_pc
      -- 196..202: `htLfPre`
      have hpre := symRun_safe_sound htLfPre (CodeAt.sub codeAt_ht_tree 196 7 (by decide)) t ht_pc (by
        simp only [Result.obligsSafe, htLfPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, ht_x3]
        exact ⟨by decide, by decide⟩)
      set t1 := htLfPre.res.toState t
      have hr1 : RegsPreserved [.x5, .x21, .x24, .x27] t t1 := SymState.regsPreserved rfl t _
      have ht1_mem : ∀ a : Word, t1.getMem a =
          if a = BitVec.ofNat 64 (0x1610 + 16 * 13 + 8) then 0#64
          else if a = BitVec.ofNat 64 (0x1610 + 16 * 13) then 0#64
          else t.getMem a := fun a => by
        simp only [t1, Result.toState, SymState.toState_getMem, htLfPre.res, memEval_cons, memEval_nil,
          Addr.eval, E.eval, ht_x3, show (0x1000#64 : Word) + 1768#64 = BitVec.ofNat 64 (0x1610 + 16 * 13 + 8) from rfl,
          show (0x1000#64 : Word) + 1760#64 = BitVec.ofNat 64 (0x1610 + 16 * 13) from rfl]
      have ht1_keep : ∀ a : Nat, (a < 0x1610 ∨ 0x1770 ≤ a) → a < MEMORY_BYTES →
          t1.getMem (BitVec.ofNat 64 a) = t.getMem (BitVec.ofNat 64 a) := fun a ha hlt => by
        rw [ht1_mem,
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
          if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega))]
      have ht1_x21 : t1.getReg .x21 = (BitVec.ofNat 64 3 <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := by
        simp only [t1, Result.toState, SymState.toState_getReg, htLfPre.res, RegFile.get, E.eval, BinOp.eval,
          ht_x23, show (16#64 : Word).toNat % 64 = 16 from rfl]; rfl
      have hpad13 : lowAt t1 (0x1610 + 16 * 13) 0 :=
        ⟨by rw [ht1_mem, if_neg (by decide), if_pos rfl]; rfl,
         by rw [ht1_mem, if_pos rfl]; rfl⟩
      have hstarts1 : ∀ j < 22, NodeAt t1 (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * j)) (startOf 3 co lf j) := fun j hj => by
        have h0 := hstarts lf hlf j hj
        have hk : ∀ off ∈ ([0, 8, 16] : List Nat),
            t1.getMem (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * j + off)) =
            s.getMem (BitVec.ofNat 64 (0x10000 + 528 * lf + 24 * j + off)) := fun off hoff => by
          have : off = 0 ∨ off = 8 ∨ off = 16 := by simpa using hoff
          rw [ht1_keep _ (by omega) (by omega)]
          exact hm_t _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0) ∨ r = (0x70000, 0x7ce00)) with rfl | rfl | rfl | rfl <;>
                           (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
        rw [NodeAt, bv_add8, bv_add16] at h0 ⊢
        exact ⟨(hk 0 (by simp)).trans h0.1, (hk 8 (by simp)).trans h0.2.1, (hk 16 (by simp)).trans h0.2.2⟩
      have hchains := s54_ht_leaf_chains_safe co lf hlf 22 t1 le_rfl rfl
        ((hr1 .x3 (by decide)).trans ht_x3) ht1_x21 rfl
        ((hr1 .x25 (by decide)).trans ht_x25) rfl
        (dataAt_row91_3_keep hro_t fun i hi => ht1_keep (0x3900 + 8 * i) (by omega) (by omega))
        ((ht1_keep 0x0ff8 (by omega) (by omega)).trans hz0_t)
        ((ht1_keep 0x1008 (by omega) (by omega)).trans htw_t)
        (fun i hi => (ht1_keep (0x1020 + 8 * i) (by omega) (by omega)).trans (hzs_t i hi))
        (fun i hi => (ht1_keep (pairA i + 16) (by unfold pairA; omega) (by unfold pairA; omega)).trans (htr_t i hi))
        hpad13 hstarts1
      rw [show htLeafM 3 0 lf co false = htLeafM (⟨3, by decide⟩ : Fin 4).val 0 lf co false from rfl,
          Survive.Fold91.generate_eq ⟨3, by decide⟩ 0 lf co false, Survive.Fold91.runs]
      have hpost_raw : SafeSimRun s54KgImage t
          ((row91 3).runM (address 0 lf) (row91 3).top (startOf 3 co lf) 22)
          (htLfPre.res.steps + (1168 * 22) + 43)
          (fun t5 v k => I (lf + 1) (acc ++ [((row91 3).roots v, ([] : Active))]) t5 ∧ Cost k 29670 924) := by
        refine (SafeSimRun.steps_then hpre hchains).then_steps_var (M := 43) ?_
        rintro t2 v k1 ⟨c', ⟨ht2_pc, ht2_x24, ht2_x25, _, hro2, hz0_2, htw2, hzs2, htr2, _, hsl2, _, hr2, hm2, hcost2⟩, _, rfl⟩ _
        rw [if_pos rfl] at ht2_pc
        have ht2_x2 : t2.getReg .x2 = 0xfffd30#64 := (hr2 .x2 (by decide)).trans ((hr1 .x2 (by decide)).trans ht_x2)
        have ht2_x3 : t2.getReg .x3 = 0x1000#64 := (hr2 .x3 (by decide)).trans ((hr1 .x3 (by decide)).trans ht_x3)
        have ht2_x21 : t2.getReg .x21 = (BitVec.ofNat 64 3 <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) :=
          (hr2 .x21 (by decide)).trans ht1_x21
        have ht2_x23 : t2.getReg .x23 = BitVec.ofNat 64 lf := (hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans ht_x23)
        have hshl7 : (BitVec.ofNat 64 lf <<< 7 : Word) = BitVec.ofNat 64 (128 * lf) := by
          simpa [Nat.mul_comm] using bv_shl_ofNat_64 (a := lf) (k := 7) (by decide) (by omega)
        have htip_base : BitVec.ofNat 64 (128 * lf) + 0x70000#64 = BitVec.ofNat 64 (0x70000 + 128 * lf) := by
          rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        have htip_64 : BitVec.ofNat 64 (0x70000 + 128 * lf) + 64#64 = BitVec.ofNat 64 (0x70000 + 128 * lf + 64) := bv_ofNat_add _ 64
        have htip_40 : BitVec.ofNat 64 (128 * lf) + 0x70040#64 = BitVec.ofNat 64 (0x70000 + 128 * lf + 64) := by
          rw [bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        -- 219..228: `htLfHdr`
        have hhdr := symRun_safe_sound htLfHdr (CodeAt.sub codeAt_ht_tree 219 10 (by decide)) t2 ht2_pc (by
          simp only [Result.obligsSafe, htLfHdr.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval,
            ht2_x23, show (7#64 : Word).toNat % 64 = 7 from rfl, hshl7, htip_base, htip_64, htip_40]
          exact safeAccessValid_of_align8 (by omega) (by omega) (.inl (by omega)))
        set t3 := htLfHdr.res.toState t2
        have hr3 : RegsPreserved [.x6, .x7, .x10, .x11, .x12, .x24] t2 t3 := SymState.regsPreserved rfl t2 _
        have hshr19 : BitVec.ofNat 64 (hiBitsOf v 22) >>> 19 =
            BitVec.ofNat 64 (hiMaskOf ((row91 3).roots v)) := by
          rw [← hiBitsOf_top3 v]
          apply BitVec.eq_of_toNat_eq
          have hlt22 : hiBitsOf v 22 < 2 ^ 64 := (hiBitsOf_lt v 22).trans (by decide)
          have hlt_s : hiBitsOf v 22 >>> 19 < 2 ^ 64 := by
            rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hlt22
          simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt22, Nat.mod_eq_of_lt hlt_s]
        have hhi_lt8 : hiMaskOf ((row91 3).roots v) < 8 := by
          have : (row91 3).roots v = [v 19 42, v 20 42, v 21 42] := rfl
          rw [this]; simp only [hiMaskOf, List.zipIdx, List.foldl]
          have := nodeHiBit_lt2 (v 19 42); have := nodeHiBit_lt2 (v 20 42); have := nodeHiBit_lt2 (v 21 42); omega
        have ht3_mem : ∀ a : Word, t3.getMem a =
            if a = BitVec.ofNat 64 (0x70000 + 128 * lf + 64) then
              packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf ((row91 3).roots v))
            else t2.getMem a := fun a => by
          simp only [t3, Result.toState, SymState.toState_getMem, htLfHdr.res, memEval_cons, memEval_nil,
            Addr.eval, E.eval, BinOp.eval, ht2_x23, ht2_x21, ht2_x24,
            show (7#64 : Word).toNat % 64 = 7 from rfl, show (19#64 : Word).toNat % 64 = 19 from rfl,
            show (40#64 : Word).toNat % 64 = 40 from rfl, hshl7, htip_base, htip_64, htip_40, hshr19]
          rw [packHdr0_wotsLeaf_add lf _ hlf hhi_lt8]
        -- 229..233: `s54_ht_copy6`
        have ht3_x10 : t3.getReg .x10 = BitVec.ofNat 64 0x1730 := by
          simp only [t3, Result.toState, SymState.toState_getReg, htLfHdr.res, RegFile.get, E.eval, BinOp.eval, ht2_x3]; decide
        have ht3_x11 : t3.getReg .x11 = BitVec.ofNat 64 (0x70000 + 128 * lf) := by
          simp only [t3, Result.toState, SymState.toState_getReg, htLfHdr.res, RegFile.get, E.eval, BinOp.eval,
            ht2_x23, show (7#64 : Word).toNat % 64 = 7 from rfl, hshl7, htip_base]
        have ht3_x12 : t3.getReg .x12 = BitVec.ofNat 64 (0x70000 + 128 * lf + 48) := by
          simp only [t3, Result.toState, SymState.toState_getReg, htLfHdr.res, RegFile.get, E.eval, BinOp.eval,
            ht2_x23, show (7#64 : Word).toNat % 64 = 7 from rfl, hshl7, htip_base, bv_ofNat_add]
          exact congrArg (BitVec.ofNat 64) (by omega)
        obtain ⟨t4, hcp, ht4_pc, ht4_cp, hr4, hm4⟩ :=
          s54_ht_copy6 0x1730 (0x70000 + 128 * lf) (by decide) (by omega) (by decide) (by omega) (by omega)
            0 t3 (by decide) rfl (by simpa using ht3_x10) (by simpa using ht3_x11) ht3_x12
        -- 234..236: `htLfNxt`
        have hnxt := symRun_safe_sound htLfNxt (CodeAt.sub codeAt_ht_tree 234 3 (by decide)) t4 ht4_pc trivial
        set t5 := htLfNxt.res.toState t4
        have hr5 : RegsPreserved [.x5, .x23] t4 t5 := SymState.regsPreserved rfl t4 _
        have ht4_x23 : t4.getReg .x23 = BitVec.ofNat 64 lf := (hr4 .x23 (by decide)).trans ((hr3 .x23 (by decide)).trans ht2_x23)
        have ht5_pc : t5.pc = if lf + 1 = 412 then HT 237 else HT 196 := by
          simp only [t5, Result.toState, SymState.toState_pc, htLfNxt.res, E.eval, CmpOp.eval, BinOp.eval,
            ht4_x23, bv_add1]
          by_cases h411 : lf + 1 = 412
          · rw [if_pos h411, h411]; decide
          · rw [if_neg h411]
            have hlt : BitVec.ult (BitVec.ofNat 64 (lf + 1)) 412#64 = true := by
              simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : lf + 1 < 2 ^ 64),
                show (412#64 : Word).toNat = 412 from rfl]
              exact decide_eq_true (by omega)
            rw [hlt]; decide
        have ht5_keep_lo : ∀ a : Nat, a < 0x70000 →
            t5.getMem (BitVec.ofNat 64 a) = t2.getMem (BitVec.ofNat 64 a) := fun a ha => by
          change t4.getMem (BitVec.ofNat 64 a) = _
          rw [hm4 _ (by intro r hr; rcases (by simpa using hr : r = (0x70000 + 128 * lf + 16, 0x70000 + 128 * lf + 64)) with rfl
                        rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              ht3_mem, if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega))]
        have hmt5 : MemEqOutside [(0x1000, 0x1060), (0x1610, 0x1770), (0x3600, 0x38d0), (0x70000, 0x7ce00)] s t5 := fun a ha => by
          have ha4 : a.toNat < 0x70000 ∨ 0x7ce00 ≤ a.toNat := ha (0x70000, 0x7ce00) (by simp)
          have ha2 : a.toNat < 0x1610 ∨ 0x1770 ≤ a.toNat := ha (0x1610, 0x1770) (by simp)
          change t4.getMem a = _
          rw [hm4 a (by intro r hr; rcases (by simpa using hr : r = (0x70000 + 128 * lf + 16, 0x70000 + 128 * lf + 64)) with rfl; omega),
              ht3_mem, if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha4; omega),
              hm2 a (by intro r hr; exact ha r (by rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0)) with rfl | rfl | rfl <;> simp)),
              ht1_mem,
              if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha2; omega),
              if_neg (by intro h; rw [h, bv_ofNat_toNat_of_lt (by omega)] at ha2; omega),
              hm_t a ha]
        have htips_next : ∀ j < lf + 1,
            let xs := ((acc ++ [((row91 3).roots v, ([] : Active))]).map Prod.fst).getD j []
            xs.length = 3 ∧
            t5.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 8)) = 0#64 ∧
            (∀ k < 3,
              t5.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 16 + 16 * k)) = nodeLo0 (xs.getD k 0) ∧
              t5.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 24 + 16 * k)) = nodeLo1 (xs.getD k 0)) ∧
            t5.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + 64)) =
              packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF 3 j 0 0 (hiMaskOf xs) := fun j hj => by
          dsimp only
          rw [List.map_append, List.map_cons, List.map_nil]
          by_cases hjlf : j < lf
          · have hget : (acc.map Prod.fst ++ [(row91 3).roots v]).getD j [] = (acc.map Prod.fst).getD j [] := by
              rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega), List.getElem_append_left (by simp [hlen]; omega),
                  List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
            rw [hget]
            have hkeep_j : ∀ off < 128,
                t5.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + off)) = t.getMem (BitVec.ofNat 64 (0x70000 + 128 * j + off)) := fun off hoff => by
              change t4.getMem _ = _
              rw [hm4 _ (by intro r hr; rcases (by simpa using hr : r = (0x70000 + 128 * lf + 16, 0x70000 + 128 * lf + 64)) with rfl
                            rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                  ht3_mem, if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
                  hm2 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0)) with rfl | rfl | rfl <;>
                            (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                  ht1_keep _ (by omega) (by omega)]
            obtain ⟨hl, h8, hnds, h64⟩ := htips_t j hjlf
            exact ⟨hl, (hkeep_j 8 (by decide)).trans h8,
              fun k hk => ⟨(by rw [Nat.add_assoc]; exact (hkeep_j (16 + 16 * k) (by omega)).trans (by rw [← Nat.add_assoc]; exact (hnds k hk).1)),
                           (by rw [Nat.add_assoc]; exact (hkeep_j (24 + 16 * k) (by omega)).trans (by rw [← Nat.add_assoc]; exact (hnds k hk).2))⟩,
              (hkeep_j 64 (by decide)).trans h64⟩
          · obtain rfl : lf = j := by omega
            have hget : (acc.map Prod.fst ++ [(row91 3).roots v]).getD lf [] = (row91 3).roots v := by
              rw [List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_append_right (by simp [hlen])]
              simp [hlen]
            rw [hget]
            have hroots : (row91 3).roots v = [v 19 42, v 20 42, v 21 42] := rfl
            have h8 : t5.getMem (BitVec.ofNat 64 (0x70000 + 128 * lf + 8)) = 0#64 := by
              change t4.getMem _ = _
              rw [hm4 _ (by intro r hr; rcases (by simpa using hr : r = (0x70000 + 128 * lf + 16, 0x70000 + 128 * lf + 64)) with rfl
                            rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                  ht3_mem, if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
                  hm2 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0)) with rfl | rfl | rfl <;>
                            (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                  ht1_keep _ (by omega) (by omega)]
              exact hztip_t lf hlf
            refine ⟨by rw [hroots]; rfl, h8, fun k hk => ?_, ?_⟩
            · have hc0 := ht4_cp (2 * k) (by omega) (by omega)
              have hc1 := ht4_cp (2 * k + 1) (by omega) (by omega)
              have hsl := hsl2 (19 + k) (by omega)
              have hk_eq : ((row91 3).roots v).getD k 0 = v (19 + k) 42 := by
                rw [hroots]; interval_cases k <;> rfl
              rw [hk_eq]
              have heq0 : 0x70000 + 128 * lf + 16 + 16 * k = 0x70000 + 128 * lf + 16 + 8 * (2 * k) := by omega
              have heq1 : 0x70000 + 128 * lf + 24 + 16 * k = 0x70000 + 128 * lf + 16 + 8 * (2 * k + 1) := by omega
              have hs0 : 0x1730 + 16 + 8 * (2 * k) = 0x1610 + 16 * (19 + k) := by omega
              have hs1 : 0x1730 + 16 + 8 * (2 * k + 1) = 0x1610 + 16 * (19 + k) + 8 := by omega
              refine ⟨by change t4.getMem _ = _; rw [heq0, hc0, ht3_mem,
                           if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)), hs0]; exact hsl.1,
                      by change t4.getMem _ = _; rw [heq1, hc1, ht3_mem,
                           if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)), hs1]; exact hsl.2⟩
            · change t4.getMem _ = _
              rw [hm4 _ (by intro r hr; rcases (by simpa using hr : r = (0x70000 + 128 * lf + 16, 0x70000 + 128 * lf + 64)) with rfl
                            rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                  ht3_mem, if_pos rfl]
        refine ⟨43, 43, t5, le_rfl,
          SafeSteps.of_eq ((hhdr.trans hcp).trans hnxt)
            (by simp only [htLfHdr.res, htLfNxt.res]) (by simp only [htLfHdr.res, htLfNxt.res]),
          ⟨ht5_pc, by simp [hlen],
           (hr5 .x2 (by decide)).trans ((hr4 .x2 (by decide)).trans ((hr3 .x2 (by decide)).trans ht2_x2)),
           (hr5 .x3 (by decide)).trans ((hr4 .x3 (by decide)).trans ((hr3 .x3 (by decide)).trans ht2_x3)),
           by simp only [t5, Result.toState, SymState.toState_getReg, htLfNxt.res, RegFile.get, E.eval, BinOp.eval, ht4_x23, bv_add1],
           by rw [hr5 .x25 (by decide), hr4 .x25 (by decide), hr3 .x25 (by decide), ht2_x25]; exact congrArg (BitVec.ofNat 64) (by omega),
           dataAt_row91_3_keep hro2 fun i hi => ht5_keep_lo (0x3900 + 8 * i) (by omega),
           (ht5_keep_lo 0x0ff8 (by decide)).trans hz0_2,
           (ht5_keep_lo 0x1008 (by decide)).trans htw2,
           fun i hi => (ht5_keep_lo (0x1020 + 8 * i) (by omega)).trans (hzs2 i hi),
           fun i hi => (ht5_keep_lo (pairA i + 16) (by unfold pairA; omega)).trans (htr2 i hi),
           fun j hj => by
             change t4.getMem _ = _
             rw [hm4 _ (by intro r hr; rcases (by simpa using hr : r = (0x70000 + 128 * lf + 16, 0x70000 + 128 * lf + 64)) with rfl
                           rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                 ht3_mem, if_neg (Survive.Fold91.ofNat_ne (by omega) (by omega) (by omega)),
                 hm2 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0)) with rfl | rfl | rfl <;>
                           (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                 ht1_keep _ (by omega) (by omega)]
             exact hztip_t j hj,
           htips_next, hmt5⟩, ?_⟩
        simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero,
          show htLfPre.res.cycles = 7 from rfl, show htLfPre.res.steps = 7 from rfl] at hcost2 ⊢
        omega
      have hpost_all := hpost_raw.map (fun v => ((row91 3).roots v, ([] : Active)))
      rw [map_eq_bind_pure_comp] at hpost_all
      refine hpost_all.conseq (by decide) ?_
      rintro u _ k ⟨v, hres, rfl⟩ _
      exact hres)
    412 0 [] u0 rfl
    ⟨rfl, rfl, (hru0 .x2 (by decide)).trans hx2, (hru0 .x3 (by decide)).trans hx3, rfl, rfl,
     hro, hz0, htw, hzs, htr, hztip, fun j hj => by omega, fun _ _ => rfl⟩
  -- 237: `jal x0, 0x18f0` (`S54_PC_ms_search`)
  refine ((SafeSimRun.steps_then hinit hloop).then_steps_var (M := 1) ?_).conseq
    le_rfl (fun _ _ _ h _ => h)
  rintro u ls c ⟨c', ⟨⟨hu_pc, _, hu_x2, hu_x3, _, _, _, _, htw', hzs', _, _, htips, hmu⟩, hcost'⟩, _, rfl⟩ _
  rw [if_pos rfl] at hu_pc
  have hcode237 : CodeAt s54KgImage (HT 237) [0x15c0006f#32] := CodeAt.sub codeAt_ht_tree 237 1 (by decide)
  obtain ⟨t, hjmp, ht_pc, hrt, hmt⟩ :=
    s54_jmp_safe hcode237 rfl (by decide : HT 237 + signExtend21 348#21 = S54_PC_ms_search) u hu_pc
  refine ⟨1, 1, t, le_rfl, hjmp, ht_pc, (hrt .x2).trans hu_x2, (hrt .x3).trans hu_x3,
    (hmt _).trans htw', (hmt _).trans (hzs' 2 (by decide)), (hmt _).trans (hzs' 3 (by decide)), fun lf hlf => by
      obtain ⟨hl, h8, hnds, h64⟩ := htips lf hlf
      exact ⟨hl, (hmt _).trans h8, fun k hk => ⟨(hmt _).trans (hnds k hk).1, (hmt _).trans (hnds k hk).2⟩, (hmt _).trans h64⟩,
    fun a ha => (hmt a).trans (hmu a ha), ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero, show htLfInit.res.cycles = 2 from rfl] at hcost' ⊢
  omega

/-- Top-level HT tree generation theorem for `s54KgImage`: executes `CODE_ht_tree` from
`S54_PC_ht_tree` (`0x13e0`) to `S54_PC_ms_search` (`0x18f0`), matching `htLeavesM (skSeedOf sk) 3 0 none`,
establishing `TipStaged128 u lv.1`, and preserving `x2 = 0xfffd30`, `x3 = 0x1000`, `S54MsTabAt`,
and zeroed search workspace `[0x50000, 0x70000)` and `[0x7ce00, 0xfffce8)`. -/
theorem s54_ht_tree_safe (sk : SecretKey) (s : MachineState)
    (hpc : s.pc = S54_PC_ht_tree)
    (hx2 : s.getReg .x2 = 0xfffd30#64)
    (hx3 : s.getReg .x3 = 0x1000#64)
    (hseed : SkSeedInMem s (skSeedOf sk))
    (htab : S54MsTabAt s 0xfffd30#64)
    (hro : DataAt (paddedFoldTable (row91 3)) 0x3900 s)
    (hroot0 : s.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64))
    (hroot1 : s.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64))
    (hzlo : ∀ a : Word, 32 ≤ a.toNat → a.toNat < 0x3900 → s.getMem a = 0#64)
    (hzhi : ∀ a : Word, 0x3f10 ≤ a.toNat → a.toNat < 0xfffd30 → s.getMem a = 0#64) :
    SafeSimRun s54KgImage s (htLeavesM (skSeedOf sk) 3 0 none) 67000000
      (fun u lv k =>
        u.pc = S54_PC_ms_search ∧
        u.getReg .x2 = 0xfffd30#64 ∧
        u.getReg .x3 = 0x1000#64 ∧
        S54MsTabAt u 0xfffd30#64 ∧
        TipStaged128 u lv.1 ∧
        u.getMem 0x1008#64 = 0#64 ∧
        u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64 ∧
        (∀ a : Word, 0x50000 ≤ a.toNat → a.toNat < 0x70000 → u.getMem a = 0#64) ∧
        (∀ a : Word, 0x7ce00 ≤ a.toNat → a.toNat < 0xfffcb8 → u.getMem a = 0#64) ∧
        Cost k 94000000 380854) := by
  have hmb := mem_bytes_val_ht
  unfold htLeavesM coefsM
  simp only [htCalls, htCoefs, htN, bind_assoc, pure_bind]
  -- Stage 1: PRF (`166` ecalls)
  have h1 := s54_ht_prf_safe s (skSeedOf sk) hpc hx2 hx3 hseed (fun k hk =>
    hzlo (BitVec.ofNat 64 (0x1020 + 8 * k)) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
  refine (SafeSimRun.bind_flat (m₂ := 66999000) h1 fun u1 as c1
      ⟨hu1_pc, hu1_x2, hu1_x3, hu1_x18, hu1_x9, hlen1, hws1, hm8_1, hz1020_1, hm1, hcost1⟩ _ => ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  -- Stage 2: Base-P_F conversion (`329` coefficients)
  obtain ⟨u2, st2, cy2, hst2, hcy2, hsteps2, hu2_pc, hu2_x2, hu2_x3, hco2, hm2⟩ :=
    s54_ht_coefs_safe u1 (as.flatMap ansWords32) hu1_pc hu1_x2 hu1_x3 hu1_x18 hu1_x9
      (by rw [List.length_flatMap, show (as.map fun x => (ansWords32 x).length) = List.replicate as.length 8 by
            simp [ansWords32_len], List.sum_replicate, smul_eq_mul, hlen1])
      hws1
  -- Stage 3: 18-coset 512-point DIT NTT
  have hco_eq : coefsOf 329 (wordValue32 (as.flatMap ansWords32)) = coefsOf 329 (joinAns as) := by
    rw [wordValue32_flatMap_ansWords32]
  rw [hco_eq] at hco2
  have hu2_r0 : u2.getMem 0xfffff0#64 = BitVec.ofNat 64 (htRoot 3 % 2 ^ 64) :=
    (hm2 _ (by intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000, 0x8920)) with rfl | rfl <;> decide)).trans <|
    (hm1 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1020) ∨ r = (0x4000, 0x54c0)) with rfl | rfl <;> decide)).trans hroot0
  have hu2_r1 : u2.getMem 0xfffff8#64 = BitVec.ofNat 64 (htRoot 3 / 2 ^ 64) :=
    (hm2 _ (by intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000, 0x8920)) with rfl | rfl <;> decide)).trans <|
    (hm1 _ (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1020) ∨ r = (0x4000, 0x54c0)) with rfl | rfl <;> decide)).trans hroot1
  have hco_len : (coefsOf 329 (joinAns as)).length = 329 := by
    have go : ∀ k n, (coefsOf k n).length = k := fun k => by
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro n; simp [coefsOf, ih]
    exact go 329 _
  obtain ⟨u3, st3, cy3, hst3, hcy3, hsteps3, hu3_pc, hu3_x2, hu3_x3, hstarts3, hm3⟩ :=
    s54_ht_ntt_safe u2 (coefsOf 329 (joinAns as)) hco_len hu2_pc hu2_x2 hu2_x3 hu2_r0 hu2_r1 hco2
  -- Helper: memory preservation from `s` to `u3`
  have hkeep_u3 : ∀ a : Word,
      (a.toNat < 0x1000 ∨ (0x1020 ≤ a.toNat ∧ a.toNat < 0x4000) ∨ (0x451c0 ≤ a.toNat ∧ a.toNat < 0xfffcb8) ∨ 0xfffd30 ≤ a.toNat) →
      u3.getMem a = s.getMem a := fun a ha =>
    (hm3 a (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0x10000, 0x451c0) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl | rfl | rfl <;> omega)).trans <|
    (hm2 a (by intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000, 0x8920)) with rfl | rfl <;> omega)).trans <|
    hm1 a (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1020) ∨ r = (0x4000, 0x54c0)) with rfl | rfl <;> omega)
  -- Stage 4: 412 leaves
  have hleaves := s54_ht_leaves_safe (coefsOf 329 (joinAns as)) u3 hu3_pc hu3_x2 hu3_x3
    (dataAt_row91_3_keep hro fun i hi => hkeep_u3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    ((hkeep_u3 0x0ff8#64 (by decide)).trans (hzlo 0x0ff8#64 (by decide) (by decide)))
    ((hm3 0x1008#64 (by intro r hr; rcases (by simpa using hr : r = (0x6000, 0x8920) ∨ r = (0x9000, 0xd000) ∨ r = (0x10000, 0x451c0) ∨ r = (0xfffcb8, 0xfffd30)) with rfl | rfl | rfl | rfl <;> decide)).trans <|
      (hm2 0x1008#64 (by intro r hr; rcases (by simpa using hr : r = (0x4000, 0x54c0) ∨ r = (0x6000, 0x8920)) with rfl | rfl <;> decide)).trans hm8_1)
    (fun i hi => (hkeep_u3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      (hzlo _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
    (fun i hi => (hkeep_u3 _ (by rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]; unfold pairA; omega)).trans
      (hzlo _ (by rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]; unfold pairA; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold pairA; omega)]; unfold pairA; omega)))
    (fun lf hlf => (hkeep_u3 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
      (hzhi _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
    (fun lf hlf ch hch => by
      rw [show 65536 + 528 * lf + 24 * ch = 65536 + 24 * (22 * lf + ch) by omega]
      exact hstarts3 lf hlf ch hch)
  have hleaves_eq : (seqM (fun lf => htLeafM 3 0 lf (coefsOf 329 (joinAns as)) ((none == some lf) : Bool)) 412 0) =
      seqM (fun lf => htLeafM 3 0 lf (coefsOf 329 (joinAns as)) false) 412 0 := rfl
  rw [hleaves_eq]
  have hfinal := (SafeSimRun.steps_then (hsteps2.trans hsteps3) hleaves).map
    (fun ls => (ls.map Prod.fst, ls.flatMap Prod.snd))
  rw [map_eq_bind_pure_comp] at hfinal
  refine hfinal.conseq (by omega) ?_
  rintro u lv c2 ⟨ls, ⟨c', ⟨hu_pc, hu_x2, hu_x3, htw', h30', h38', htip', hm4, hcost4⟩, _, rfl⟩, rfl⟩ _
  have hkeep_hi : ∀ a : Word, ((0x50000 ≤ a.toNat ∧ a.toNat < 0x70000) ∨ (0x7ce00 ≤ a.toNat ∧ a.toNat < 0xfffcb8) ∨ 0xfffd30 ≤ a.toNat) →
      u.getMem a = s.getMem a := fun a ha =>
    (hm4 a (by intro r hr; rcases (by simpa using hr : r = (0x1000, 0x1060) ∨ r = (0x1610, 0x1770) ∨ r = (0x3600, 0x38d0) ∨ r = (0x70000, 0x7ce00)) with rfl | rfl | rfl | rfl <;> omega)).trans
      (hkeep_u3 a (by omega))
  refine ⟨hu_pc, hu_x2, hu_x3,
    fun i hi => (hkeep_hi _ (by
      rw [show (0xfffd30#64 : Word) + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0xfffd30 + 8 * i) from bv_ofNat_add _ _,
          bv_ofNat_toNat_of_lt (by omega)]
      omega)).trans (htab i hi),
    htip', htw', h30', h38',
    fun a h1 h2 => (hkeep_hi a (by omega)).trans (hzhi a (by omega) (by omega)),
    fun a h1 h2 => (hkeep_hi a (by omega)).trans (hzhi a (by omega) (by omega)), ?_⟩
  simp only [Cost, ExecCost.add, Nat.zero_add, Nat.add_zero, Nat.mul_add] at hcost1 hcost4 ⊢
  omega

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgFinish` -/
section
set_option Elab.async false

/-!
# VM-Safe `CODE_kg_finish` for `s54KgImage` (`S54KgFinish.lean`)

`CODE_kg_finish` (`s54KgCode` idx `851..929`, 79 words at `S54_PC_kg_finish = 0x1d4c`):
1. loads the top pair from `64/72(s3)` and `96/104(s3)` and calls `CODE_hash_merge_m` with header
   `packHdr0 0 KIND_H_HT 3 0 8 0 0` (root `wireHN 3 0 0 8 0 p.1 p.2`);
2. computes the residue `s4 = pkSumOf p.1 p.2` (divisor `s5 = 5`);
3. performs the two repetition hashes `wireHRep 3 0 0 8 {0,1}`;
4. folds the last answer modulo `2^128 - 1` with the residue added (`pkRootOf p a2`),
   stores it to bytes `32..47` and stops at the `HALT` `ecall` (`t0 = 1`, `a0 = 0`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine (RootInput KeygenTopP.read_pk)
open ShrincsGolfCandidate.S2769.Machine.Pk (carry carry_eq sum_halves mul_halves test_max residue_sum)

set_option maxRecDepth 65536
set_option linter.unusedSimpArgs false

private abbrev KFN (k : Nat) : Word := S54_PC_kg_finish + BitVec.ofNat 64 (4 * k)

shrincs_block s54FnPre := symRun {} (CODE_kg_finish.take 7) (KFN 0) 10
shrincs_block s54FnRep1 := symRun { noAlias := true } ((CODE_kg_finish.drop 8).take 22) (KFN 8) 32
shrincs_block s54FnRep2 := symRun { noAlias := true } ((CODE_kg_finish.drop 31).take 11) (KFN 31) 16
shrincs_block s54FnFold := symRun {} ((CODE_kg_finish.drop 43).take 29) (KFN 43) 40
shrincs_block s54FnZero := symRun {} ((CODE_kg_finish.drop 72).take 2) (KFN 72) 4
shrincs_block s54FnOut := symRun { noAlias := true } ((CODE_kg_finish.drop 74).take 4) (KFN 74) 8

/-- Arithmetic identity for the fused `pk_chain` fold (`add a5, a5, s4` before the end carry). -/
private theorem s54_fused_pk_math (p : Node × Node) (z : BitVec 256)
    (l h k : Word) (hs : l.toNat + 2 ^ 64 * h.toNat + 2 ^ 128 * k.toNat = 5 * (z.toNat % 2 ^ 128 + z.toNat / 2 ^ 128)) :
    let s4 := BitVec.ofNat 64 (pkSumOf p.1 p.2)
    let k' := k + s4
    let l' := l + k' + carry h (carry l k')
    let h' := h + carry l k'
    (if (l' &&& h') + 1#64 = 0#64 then (0#64, 0#64) else (l', h')) =
      ((pkRootOf p z).extractLsb' 0 64, (pkRootOf p z).extractLsb' 64 64) := by
  intro s4 k' l' h'
  have hz := z.isLt
  have hsum_lt : pkSumOf p.1 p.2 < 5 := pkSumOf_lt p.1 p.2
  have hs4_nat : s4.toNat = pkSumOf p.1 p.2 := bv_ofNat_toNat_of_lt (hsum_lt.trans (by decide))
  have hl := l.isLt; have hh := h.isLt
  have hk_le : k.toNat ≤ 9 := by omega
  have hk'_nat : k'.toNat = k.toNat + s4.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have cA := carry_eq l k'
  have cB := carry_eq h (carry l k')
  have hl' : l'.toNat = ((l + k').toNat + (carry h (carry l k')).toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have hPK : PK_MOD = 68056473384187692692674921486353642291 := by decide
  have hpk_val : (pkRootOf p z).toNat = s4.toNat + 5 * (z.toNat % 68056473384187692692674921486353642291) := by
    rw [hs4_nat, pkRootOf, pkPack_toNat, Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt (pkHashOf_lt z), ← hPK]; rfl
  have hkey : l'.toNat + 2 ^ 64 * h'.toNat = (pkRootOf p z).toNat ∨
      (l'.toNat + 2 ^ 64 * h'.toNat = 2 ^ 128 - 1 ∧ (pkRootOf p z).toNat = 0) := by
    have hh' : h'.toNat = (h + carry l k').toNat := rfl
    -- `R + M * c = N` where `N = l + 2^64 h + k'` and `c = N / 2^128 ≤ 1`
    obtain ⟨c, hc1, hRN⟩ : ∃ c, c ≤ 1 ∧ l'.toNat + 2 ^ 64 * h'.toNat + (2 ^ 128 - 1) * c =
        l.toNat + 2 ^ 64 * h.toNat + k'.toNat := ⟨(carry h (carry l k')).toNat, cB.2, by omega⟩
    -- `N + M * k = 5 * S + s4`
    have hN : l.toNat + 2 ^ 64 * h.toNat + k'.toNat + (2 ^ 128 - 1) * k.toNat =
        5 * (z.toNat % 2 ^ 128 + z.toNat / 2 ^ 128) + s4.toNat := by omega
    -- `5 * z = 5 * S + 5 * M * A`
    have hS : 5 * z.toNat = 5 * (z.toNat % 2 ^ 128 + z.toNat / 2 ^ 128) + 5 * (2 ^ 128 - 1) * (z.toNat / 2 ^ 128) := by
      have := Nat.div_add_mod z.toNat (2 ^ 128); omega
    have hQ : 5 * z.toNat = (2 ^ 128 - 1) * (z.toNat / 68056473384187692692674921486353642291) +
        5 * (z.toNat % 68056473384187692692674921486353642291) := by
      have := Nat.div_add_mod z.toNat 68056473384187692692674921486353642291; omega
    have hRle : l'.toNat + 2 ^ 64 * h'.toNat ≤ 2 ^ 128 - 1 := by omega
    have hpk_lt : (pkRootOf p z).toNat < 2 ^ 128 - 1 := by
      have := Nat.mod_lt z.toNat (show 0 < 68056473384187692692674921486353642291 by decide); omega
    have hEq : l'.toNat + 2 ^ 64 * h'.toNat + (2 ^ 128 - 1) * (c + k.toNat + 5 * (z.toNat / 2 ^ 128)) =
        (2 ^ 128 - 1) * (z.toNat / 68056473384187692692674921486353642291) + (pkRootOf p z).toNat := by
      rw [hpk_val, Nat.mul_add, Nat.mul_add]; omega
    clear_value s4 k' l' h'
    generalize l'.toNat + 2 ^ 64 * h'.toNat = R at hEq hRle ⊢
    generalize (pkRootOf p z).toNat = pk at hEq hpk_lt ⊢
    generalize c + k.toNat + 5 * (z.toNat / 2 ^ 128) = X at hEq
    generalize z.toNat / 68056473384187692692674921486353642291 = Q at hEq
    clear * - hEq hRle hpk_lt
    omega
  by_cases hmax : (l' &&& h') + 1#64 = 0#64
  · rw [if_pos hmax]
    have heq := (test_max l' h').mp hmax
    have hpk0 : pkRootOf p z = 0#128 := BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    rw [hpk0]; rfl
  · rw [if_neg hmax]
    have hne := mt (test_max l' h').mpr hmax
    have hR : l'.toNat + 2 ^ 64 * h'.toNat = (pkRootOf p z).toNat := by omega
    have := l'.isLt; have := h'.isLt
    ext1 <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, ← hR] <;> omega

private theorem carry_fold (x y : Word) : (if (x + y).ult y then (1 : Word) else 0) = carry x y := rfl

set_option maxHeartbeats 4000000 in
/-- **`CODE_kg_finish` (`79w @ 0x1d4c`, VM-safe)**: hashes root `wireHN 3 0 0 8 0 p.1 p.2`,
runs the 2 repetition hashes (`wireHRep`), computes `pkRootOf p a2` via the `-2w` fused fold,
stores to `32/40(zero)`, and stops at `HALT` (`t0 = 1, a0 = 0`)! -/
theorem s54_kg_finish_safe (s : MachineState) (hpc : s.pc = S54_PC_kg_finish) (p : Node × Node)
    (hgp : s.getReg .x3 = 0x1000#64) (hs3 : s.getReg .x19 = 0x50000#64) (hs5 : s.getReg .x21 = 5#64)
    (hz8 : s.getMem 0x1008#64 = 0#64) (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (hm40 : s.getMem 0x50040#64 = nodeLo0 p.1) (hm48 : s.getMem 0x50048#64 = nodeLo1 p.1)
    (hm60 : s.getMem 0x50060#64 = nodeLo0 p.2) (hm68 : s.getMem 0x50068#64 = nodeLo1 p.2)
    (hh1 : nodeHiBit p.1 = 0) (hh2 : nodeHiBit p.2 = 0) :
    SafeSimRun s54KgImage s (pkChainM p) 100 (fun t pk c =>
      fetch s54KgImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c 140 3) := by
  have hPre := symRun_safe_sound s54FnPre
    (by have h := CodeAt.sub codeAt_kg_finish 0 7 (by decide +kernel); rwa [BitVec.add_zero] at h)
    s hpc (by
      simp only [Result.obligsSafe, s54FnPre.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hs3]; decide)
  set u1 := s54FnPre.res.toState s with hu1
  have r1 : RegsPreserved [.x10, .x12, .x13, .x15, .x16] s u1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  obtain ⟨u2, st_c, pu2, ra2, ra2_a, rc, mc⟩ :=
    s54_call_safe (tgt := S54_PC_hash_merge_m) (CodeAt.sub codeAt_kg_finish 7 1 (by decide +kernel)) rfl (by decide) u1 rfl
  have hhdr0 : u2.getReg .x10 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
    rw [rc .x10 (by decide)]
    simp only [hu1, Result.toState, SymState.toState_getReg, s54FnPre.res, RegFile.get, E.eval]; decide
  have u1_12 : u1.getReg .x12 = nodeLo0 p.1 := by
    simp only [hu1, Result.toState, SymState.toState_getReg, s54FnPre.res, RegFile.get, E.eval, BinOp.eval, hs3]
    exact hm40
  have u1_13 : u1.getReg .x13 = nodeLo1 p.1 := by
    simp only [hu1, Result.toState, SymState.toState_getReg, s54FnPre.res, RegFile.get, E.eval, BinOp.eval, hs3]
    exact hm48
  have u1_15 : u1.getReg .x15 = nodeLo0 p.2 := by
    simp only [hu1, Result.toState, SymState.toState_getReg, s54FnPre.res, RegFile.get, E.eval, BinOp.eval, hs3]
    exact hm60
  have u1_16 : u1.getReg .x16 = nodeLo1 p.2 := by
    simp only [hu1, Result.toState, SymState.toState_getReg, s54FnPre.res, RegFile.get, E.eval, BinOp.eval, hs3]
    exact hm68
  have hM := s54_hash_merge_m_safe u2 pu2 KIND_H_HT 3 0 8 0 p.1 p.2
    ((rc .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))
    ((mc _).trans ((m1 _).trans hz8)) ((mc _).trans ((m1 _).trans hz48)) ((mc _).trans ((m1 _).trans hz56))
    hh1 hh2 hhdr0
    ((rc .x12 (by decide)).trans u1_12)
    ((rc .x13 (by decide)).trans u1_13)
    ((rc .x15 (by decide)).trans u1_15)
    ((rc .x16 (by decide)).trans u1_16)
  unfold pkChainM wireHN
  refine SafeSimRun.steps_run (m := 11 + 81) (hPre.trans st_c) (SafeSimRun.bind_flat hM ?_) (by simp [s54FnPre.res] <;> omega)
  rintro w0 a0 c0 ⟨pw0, w0_5, w0_10, w0_11, w0_12, wh0, wri0, w0_hdr, wz8, wz48, wz56, rw0, _, rfl⟩ _
  have pw0' : w0.pc = KFN 8 := by rw [pw0, ra2_a]; decide
  have w0_gp : w0.getReg .x3 = 0x1000#64 := (rw0 .x3 (by decide)).trans ((rc .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))
  have w0_s5 : w0.getReg .x21 = 5#64 := (rw0 .x21 (by decide)).trans ((rc .x21 (by decide)).trans ((r1 .x21 (by decide)).trans hs5))
  have w0_a3 : w0.getReg .x13 = nodeLo1 p.1 := (rw0 .x13 (by decide)).trans ((rc .x13 (by decide)).trans u1_13)
  have w0_a5 : w0.getReg .x15 = nodeLo0 p.2 := (rw0 .x15 (by decide)).trans ((rc .x15 (by decide)).trans u1_15)
  have w0_a6 : w0.getReg .x16 = nodeLo1 p.2 := (rw0 .x16 (by decide)).trans ((rc .x16 (by decide)).trans u1_16)
  -- Rep 1 (`KFN 8..29` + `ECALL` at `KFN 30`)
  have hR1 := symRun_safe_sound s54FnRep1 (CodeAt.sub codeAt_kg_finish 8 22 (by decide +kernel)) w0 pw0' (by
    simp only [Result.obligsSafe, s54FnRep1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, w0_10, w0_12, BitVec.add_zero]
    decide)
  set w1 := s54FnRep1.res.toState w0 with hw1
  have rR1 : RegsPreserved [.x6, .x7, .x13, .x14, .x15, .x16, .x20] w0 w1 := SymState.regsPreserved rfl w0 _
  have w1_5 : w1.getReg .x5 = 0#64 := (rR1 .x5 (by decide)).trans w0_5
  have w1_10 : w1.getReg .x10 = 0x1000#64 := (rR1 .x10 (by decide)).trans w0_10
  have w1_11 : w1.getReg .x11 = 64#64 := (rR1 .x11 (by decide)).trans w0_11
  have w1_12 : w1.getReg .x12 = ADDR_HOUT := (rR1 .x12 (by decide)).trans w0_12
  have w1_21 : w1.getReg .x21 = 5#64 := (rR1 .x21 (by decide)).trans w0_s5
  have h1010 : w0.getMem (0x1000#64 + 16#64) = nodeLo0 p.1 := wri0.1
  have w1_s4 : w1.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := by
    simp only [hw1, Result.toState, SymState.toState_getReg, s54FnRep1.res, RegFile.get, E.eval, BinOp.eval,
      w0_10, w0_a3, w0_a5, w0_a6, w0_s5, h1010]
    exact residue_sum p.1 p.2 hh1 hh2
  have w1_t1 : w1.getReg .x6 = packHdr0 0 (KIND_H_HT + KIND_REP) 3 0 8 0 0 := by
    simp only [hw1, Result.toState, SymState.toState_getReg, s54FnRep1.res, RegFile.get, E.eval, BinOp.eval,
      w0_10, w0_gp, BitVec.add_zero, w0_hdr]; decide
  have hH0 : w0.getMem ADDR_HOUT = a0.extractLsb' 0 64 := wh0 0 (by decide)
  have hH1 : w0.getMem (ADDR_HOUT + 8#64) = a0.extractLsb' 64 64 := wh0 1 (by decide)
  have hH2 : w0.getMem (ADDR_HOUT + 16#64) = a0.extractLsb' 128 64 := wh0 2 (by decide)
  have hH3 : w0.getMem (ADDR_HOUT + 24#64) = a0.extractLsb' 192 64 := wh0 3 (by decide)
  have hw1m : ∀ j < 8, w1.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) =
      (fun w => if w = 0 then packHdr0 TAG_CIRCUIT (KIND_H_HT + KIND_REP) 3 0 8 0 0
        else if w = 1 then BitVec.ofNat 64 0
        else if w = 2 then a0.extractLsb' 0 64
        else if w = 3 then a0.extractLsb' 64 64
        else if w = 4 then a0.extractLsb' 128 64
        else if w = 5 then a0.extractLsb' 192 64
        else 0) j := by
    intro j hj
    interval_cases j <;>
      simp (config := { decide := true }) only [hw1, Result.toState, SymState.toState_getMem, s54FnRep1.res, memEval,
        Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, w0_10, w0_12, w0_gp, w0_hdr, hH0, hH1, hH2, hH3,
        ↓reduceIte, Nat.reduceMul] <;>
      first | rfl | decide | exact wz8 | exact wz48 | exact wz56 | skip

  have hf1 : fetch s54KgImage w1 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_kg_finish 30 0x00000073#32 rfl w1 rfl).trans decode_ecall
  have hva1 : hashArgumentsValid w1 = true :=
    hashArgumentsValid_of w1 0x1000#64 ADDR_HOUT 1 w1_10 w1_11 w1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsh1 : SafeHash w1 := ⟨Or.inl (by rw [w1_10, w1_11]; decide), Or.inl (by rw [w1_12]; decide)⟩
  have hq1 : hashInput w1 = wireHRep 3 0 0 8 0 a0 := by
    unfold wireHRep wireRep
    exact hashInput_eq_mkQuery w1 0x1000#64 1 le_rfl _ w1_10 w1_11 (by decide) (by decide) hw1m
  refine SafeSimRun.steps_run (m := 1 + 58) hR1 (SafeSimRun.bind_flat
    (SafeSimRun.of_hash hf1 w1_5 hva1 hsh1 hq1) ?_) (by simp [s54FnRep1.res] <;> omega)
  rintro _ a1 _ ⟨rfl, rfl⟩ _
  -- Rep 2 (`KFN 31..41` + `ECALL` at `KFN 42`)
  set v1 := writeHash w1 a1 with hv1
  have hwp1 : v1.pc = KFN 31 := by
    change w1.pc + 4#64 = _; rw [show w1.pc = KFN 30 from rfl]; decide
  have v1_10 : v1.getReg .x10 = 0x1000#64 := (writeHash_getReg ..).trans w1_10
  have v1_12 : v1.getReg .x12 = ADDR_HOUT := (writeHash_getReg ..).trans w1_12
  have hR2 := symRun_safe_sound s54FnRep2 (CodeAt.sub codeAt_kg_finish 31 11 (by decide +kernel)) v1 hwp1 (by
    simp only [Result.obligsSafe, s54FnRep2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      v1_10, v1_12, BitVec.add_zero]; decide)
  set w2 := s54FnRep2.res.toState v1 with hw2
  have rR2 : RegsPreserved [.x6, .x7] v1 w2 := SymState.regsPreserved rfl _ _
  have w2_5 : w2.getReg .x5 = 0#64 := (rR2 .x5 (by decide)).trans ((writeHash_getReg ..).trans w1_5)
  have w2_10 : w2.getReg .x10 = 0x1000#64 := (rR2 .x10 (by decide)).trans v1_10
  have w2_11 : w2.getReg .x11 = 64#64 := (rR2 .x11 (by decide)).trans ((writeHash_getReg ..).trans w1_11)
  have w2_12 : w2.getReg .x12 = ADDR_HOUT := (rR2 .x12 (by decide)).trans v1_12
  have w2_20 : w2.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) :=
    (rR2 .x20 (by decide)).trans ((writeHash_getReg ..).trans w1_s4)
  have w2_21 : w2.getReg .x21 = 5#64 := (rR2 .x21 (by decide)).trans ((writeHash_getReg ..).trans w1_21)
  have v1_t1 : v1.getReg .x6 = packHdr0 0 (KIND_H_HT + KIND_REP) 3 0 8 0 0 := (writeHash_getReg ..).trans w1_t1
  have v1_11 : v1.getReg .x11 = 64#64 := (writeHash_getReg ..).trans w1_11
  have hv1w := writeHash_getMem_words w1 a1
  rw [w1_12] at hv1w
  have hv1_ne : ∀ a : Word, a.toNat < 0x1040 → v1.getMem a = w1.getMem a := by
    intro a ha
    refine writeHash_getMem_ne w1 a1 a ?_ ?_ ?_ ?_ <;> rw [w1_12] <;> rintro rfl <;> revert ha <;> decide
  have hw1z : w1.getMem 0x1008#64 = 0#64 ∧ w1.getMem 0x1030#64 = 0#64 ∧ w1.getMem 0x1038#64 = 0#64 :=
    ⟨by simpa using hw1m 1 (by decide), by simpa using hw1m 6 (by decide), by simpa using hw1m 7 (by decide)⟩
  have hv1z : v1.getMem 0x1008#64 = 0#64 ∧ v1.getMem 0x1030#64 = 0#64 ∧ v1.getMem 0x1038#64 = 0#64 :=
    ⟨(hv1_ne _ (by decide)).trans hw1z.1, (hv1_ne _ (by decide)).trans hw1z.2.1, (hv1_ne _ (by decide)).trans hw1z.2.2⟩
  have hw2m : ∀ j < 8, w2.getMem (0x1000#64 + BitVec.ofNat 64 (8 * j)) =
      (fun w => if w = 0 then packHdr0 TAG_CIRCUIT (KIND_H_HT + KIND_REP) 3 0 8 1 0
        else if w = 1 then BitVec.ofNat 64 0
        else if w = 2 then a1.extractLsb' 0 64
        else if w = 3 then a1.extractLsb' 64 64
        else if w = 4 then a1.extractLsb' 128 64
        else if w = 5 then a1.extractLsb' 192 64
        else 0) j := by
    intro j hj
    interval_cases j <;>
      simp (config := { decide := true }) only [hw2, Result.toState, SymState.toState_getMem, s54FnRep2.res, memEval,
        Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, v1_10, v1_11, v1_12, v1_t1, hv1w.1, hv1w.2.1, hv1w.2.2.1,
        hv1w.2.2.2, ↓reduceIte, Nat.reduceMul] <;>
      skip
    exacts [hv1z.1, hv1w.1, hv1w.2.1, hv1w.2.2.1, hv1w.2.2.2, hv1z.2.1, hv1z.2.2]
  have hf2 : fetch s54KgImage w2 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_kg_finish 42 0x00000073#32 rfl w2 rfl).trans decode_ecall
  have hva2 : hashArgumentsValid w2 = true :=
    hashArgumentsValid_of w2 0x1000#64 ADDR_HOUT 1 w2_10 w2_11 w2_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hsh2 : SafeHash w2 := ⟨Or.inl (by rw [w2_10, w2_11]; decide), Or.inl (by rw [w2_12]; decide)⟩
  have hq2 : hashInput w2 = wireHRep 3 0 0 8 1 a1 := by
    unfold wireHRep wireRep
    exact hashInput_eq_mkQuery w2 0x1000#64 1 le_rfl _ w2_10 w2_11 (by decide) (by decide) hw2m
  refine SafeSimRun.steps_run (m := 1 + 46) hR2 (SafeSimRun.bind_flat
    (SafeSimRun.of_hash hf2 w2_5 hva2 hsh2 hq2) ?_) (by simp [s54FnRep2.res] <;> omega)
  rintro _ a2 _ ⟨rfl, rfl⟩ _
  -- Fold + fused `add a5, a5, s4` + canonical check + store `32/40(zero)` + `HALT`
  set v2 := writeHash w2 a2 with hv2
  have hwp2 : v2.pc = KFN 43 := by
    change w2.pc + 4#64 = _; rw [show w2.pc = KFN 42 from rfl]; decide
  have v2_12 : v2.getReg .x12 = ADDR_HOUT := (writeHash_getReg ..).trans w2_12
  have v2_20 : v2.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := (writeHash_getReg ..).trans w2_20
  have v2_21 : v2.getReg .x21 = 5#64 := (writeHash_getReg ..).trans w2_21
  have hv2w := writeHash_getMem_words w2 a2
  rw [w2_12] at hv2w
  obtain ⟨hA0, hA1, hA2, hA3⟩ := hv2w
  have hF := symRun_safe_sound s54FnFold (CodeAt.sub codeAt_kg_finish 43 29 (by decide +kernel)) v2 hwp2 (by
    simp only [Result.obligsSafe, s54FnFold.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval,
      v2_12, BitVec.add_zero]; decide)
  set w3 := s54FnFold.res.toState v2 with hw3
  have hsum := sum_halves a2
  have hmul := mul_halves _ _ _ _ hsum (by have := a2.isLt; omega)
  have hfused := s54_fused_pk_math p a2 _ _ _ hmul
  have heq_regs : (if (w3.getReg .x13 &&& w3.getReg .x14) + 1#64 = 0#64 then (0#64, 0#64)
      else (w3.getReg .x13, w3.getReg .x14)) =
      ((pkRootOf p a2).extractLsb' 0 64, (pkRootOf p a2).extractLsb' 64 64) := by
    simp only [hw3, Result.toState, SymState.toState_getReg, s54FnFold.res, RegFile.get, E.eval, BinOp.eval,
      v2_12, v2_20, v2_21, BitVec.add_zero]
    have hB0 : v2.getMem ADDR_HOUT = a2.extractLsb' 0 64 := hA0
    have hB1 : v2.getMem (ADDR_HOUT + 8#64) = a2.extractLsb' 64 64 := hA1
    have hB2 : v2.getMem (ADDR_HOUT + 16#64) = a2.extractLsb' 128 64 := hA2
    have hB3 : v2.getMem (ADDR_HOUT + 24#64) = a2.extractLsb' 192 64 := hA3
    rw [hB0, hB1, hB2, hB3]
    simp only [carry_fold]
    exact hfused
  have w3_t1 : w3.getReg .x6 = (w3.getReg .x13 &&& w3.getReg .x14) + 1#64 := rfl
  have pw3e : w3.pc = if (w3.getReg .x6 != 0#64) then KFN 74 else KFN 72 := rfl
  obtain ⟨w4, k4, c4, hk4, hc4, st4, pw4, w4_13, w4_14⟩ :
      ∃ w4 k4 c4, k4 ≤ 2 ∧ c4 ≤ 2 ∧ SafeSteps s54KgImage w3 k4 c4 w4 ∧ w4.pc = KFN 74 ∧
        w4.getReg .x13 = (pkRootOf p a2).extractLsb' 0 64 ∧
        w4.getReg .x14 = (pkRootOf p a2).extractLsb' 64 64 := by
    by_cases hmax : (w3.getReg .x13 &&& w3.getReg .x14) + 1#64 = 0#64
    · rw [if_pos hmax] at heq_regs
      have h6 : w3.getReg .x6 = 0#64 := w3_t1.trans hmax
      have pw3 : w3.pc = KFN 72 := by rw [pw3e, h6]; rfl
      have hZ := symRun_safe_sound s54FnZero (CodeAt.sub codeAt_kg_finish 72 2 (by decide +kernel)) w3 pw3
        (by simp [Result.obligsSafe, s54FnZero.res, Oblig.allSafe])
      exact ⟨_, _, _, by decide, by decide, hZ, rfl,
        by rw [← (Prod.mk.inj heq_regs).1]; rfl, by rw [← (Prod.mk.inj heq_regs).2]; rfl⟩
    · rw [if_neg hmax] at heq_regs
      have h6 : w3.getReg .x6 ≠ 0#64 := by rw [w3_t1]; exact hmax
      have pw3 : w3.pc = KFN 74 := by rw [pw3e, if_pos (bne_iff_ne.mpr h6)]
      exact ⟨w3, 0, 0, le_of_lt (by decide), le_of_lt (by decide), SafeSteps.refl _, pw3,
        congrArg Prod.fst heq_regs, congrArg Prod.snd heq_regs⟩
  have hOut := symRun_safe_sound s54FnOut (CodeAt.sub codeAt_kg_finish 74 4 (by decide +kernel)) w4 pw4 (by
    simp only [Result.obligsSafe, s54FnOut.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval] <;> decide)
  set z := s54FnOut.res.toState w4 with hz
  refine (SafeSimRun.of_steps_val (pkRootOf p a2) ((hF.trans st4).trans hOut)).conseq
    (by simp only [s54FnFold.res, s54FnOut.res] <;> omega) ?_
  rintro t pk c ⟨rfl, rfl, rfl⟩ _
  refine ⟨(CodeAt.fetch_at codeAt_kg_finish 78 0x00000073#32 rfl z rfl).trans decode_ecall,
    rfl, rfl, KeygenTopP.read_pk z (pkRootOf p a2) ?_ ?_, ?_⟩
  · simp (config := { decide := true }) only [hz, Result.toState, SymState.toState_getMem, s54FnOut.res, memEval,
      Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, w4_13, w4_14, ↓reduceIte]
  · simp (config := { decide := true }) only [hz, Result.toState, SymState.toState_getMem, s54FnOut.res, memEval,
      Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, w4_13, w4_14, ↓reduceIte]
  · have hb : ∀ j x, (wireHRep 3 0 0 8 j x).blocks = 1 := fun _ _ => rfl
    have e1 : s54FnPre.res.steps = 7 ∧ s54FnPre.res.cycles = 7 := by decide
    have e2 : s54FnRep1.res.steps = 22 ∧ s54FnRep1.res.cycles = 31 := by decide
    have e3 : s54FnRep2.res.steps = 11 ∧ s54FnRep2.res.cycles = 11 := by decide
    have e4 : s54FnFold.res.steps = 29 ∧ s54FnFold.res.cycles = 44 := by decide
    have e5 : s54FnOut.res.steps = 4 ∧ s54FnOut.res.cycles = 4 := by decide
    simp only [Cost, ExecCost.add, hb, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]
    omega

/-- Contract of `CODE_kg_finish` for the composition proof (verbatim copy of the definition in
`S54KgTop.lean`). -/
def S54FinishSpec : Prop :=
  ∀ (s : MachineState) (p : Node × Node),
    s.pc = S54_PC_kg_finish → s.getReg .x3 = 0x1000#64 →
    s.getReg .x19 = 0x50000#64 → s.getReg .x21 = 5#64 →
    s.getMem 0x1008#64 = 0#64 → s.getMem 0x1030#64 = 0#64 → s.getMem 0x1038#64 = 0#64 →
    s.getMem 0x50040#64 = nodeLo0 p.1 → s.getMem 0x50048#64 = nodeLo1 p.1 →
    s.getMem 0x50060#64 = nodeLo0 p.2 → s.getMem 0x50068#64 = nodeLo1 p.2 →
    nodeHiBit p.1 = 0 → nodeHiBit p.2 = 0 →
    SafeSimRun s54KgImage s (pkChainM p) 100 (fun t pk c =>
      fetch s54KgImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 32 16 = pk ∧ Cost c 140 3)

theorem s54_finish_spec : S54FinishSpec :=
  fun s p hpc hgp hs3 hs5 hz8 hz48 hz56 h40 h48 h60 h68 hh1 hh2 =>
    s54_kg_finish_safe s hpc p hgp hs3 hs5 hz8 hz48 hz56 h40 h48 h60 h68 hh1 hh2

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end

/-! ## Formerly module `ShrincsGolfCandidate.Match.Machine.S54KgTop` -/
section
/-! # S54 keygen: whole-guest composition and `ProgOkP`

The two unproved guest segments are taken as hypotheses:

* `S54MsSpec2`    — `CODE_ms_search` (idx 572–850, `0x18f0..0x1d4c`), both exits (idx 78 `j`,
  idx 260 `beqz s11`) landing on `S54_PC_kg_finish = 0x1d4c`;
* `S54FinishSpec` — `CODE_kg_finish` (idx 851–929, `0x1d4c..0x1e88`): root merge, two
  repetition hashes, fused pk fold, pk store and HALT.

The finish code reads exactly: `x19` (`s3`, node base; loads `64/72/96/104(s3)`), `x21`
(`s5 = 5`, `remu`/`mul` modulus), `x3` (`gp = 0x1000`, hash buffer; `srli t2, gp, 1`), and via
`hash_merge_m` the zero words `[0x1008]`, `[0x1030]`, `[0x1038]`. It never reads the
high-bit words of the nodes (`+16`), so only `nodeLo0/nodeLo1` at `0x50040/48` and
`0x50060/68` are required, together with the ghost facts `nodeHiBit = 0`. -/

namespace ShrincsGolfCandidate.S2769.Machine.S54Kg

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.S54KgVmSafe
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top

/-! ### Budgets -/

/-- Guest step budget granted to `CODE_ms_search` (generous; the real count is ~7·10^7). -/
abbrev KG_SR_STEPS : Nat := 1000000000
/-- Compression-block budget granted to `CODE_ms_search` (generous; the real count is ~1.1·10^5). -/
abbrev KG_SR_BL : Nat := 2000000

/-- Whole-guest step budget: boot (`s54Kg_start`) + `ht_tree` + search + finish. -/
def KG_STEPS : Nat := (5390 + S54Dec.msTrace.res.steps) + 67000000 + KG_SR_STEPS + 100
/-- Whole-guest block budget: `ht_tree` + search + finish. -/
def KG_BL : Nat := 380854 + KG_SR_BL + 3

/-! ### Hypotheses (proved separately) -/

/-- **A3 — search contract.** From the state `s54_ht_tree_safe` leaves at `0x18f0` (with the
leaves `lv` of any run of `htLeavesM seed 3 0 none`), the guest search refines
`searchP (htCtx 3 0 lv.1) (htShape 3) (htHeight 3)` and arrives at `kg_finish` with what
`CODE_kg_finish` reads. Corrected version of the former `S54MsSpec`: also assumes the entry
facts `[0x1030] = [0x1038] = 0` (part of the 64-byte hashed block at `gp`), which `s54_ht_tree_safe`
now exports. -/
def S54MsSpec2 : Prop :=
  ∀ (seed : BitVec 128) (lv : List (List Node) × Active) (s : MachineState),
    Out (htLeavesM seed 3 0 none) lv →
    s.pc = S54_PC_ms_search → s.getReg .x2 = 0xfffd30#64 → s.getReg .x3 = 0x1000#64 →
    S54MsTabAt s 0xfffd30#64 → TipStaged128 s lv.1 → s.getMem 0x1008#64 = 0#64 →
    s.getMem 0x1030#64 = 0#64 → s.getMem 0x1038#64 = 0#64 →
    (∀ a : Word, 0x50000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0#64) →
    (∀ a : Word, 0x7ce00 ≤ a.toNat → a.toNat < 0xfffcb8 → s.getMem a = 0#64) →
    SafeSimRun s54KgImage s (searchP (htCtx 3 0 lv.1) (htShape 3) (htHeight 3)) KG_SR_STEPS
      (fun t top c =>
        t.pc = S54_PC_kg_finish ∧ t.getReg .x3 = 0x1000#64 ∧
        t.getReg .x19 = 0x50000#64 ∧ t.getReg .x21 = 5#64 ∧
        t.getMem 0x1008#64 = 0#64 ∧ t.getMem 0x1030#64 = 0#64 ∧ t.getMem 0x1038#64 = 0#64 ∧
        t.getMem 0x50040#64 = nodeLo0 ((top.map nodesOf).getD (0, 0)).1 ∧
        t.getMem 0x50048#64 = nodeLo1 ((top.map nodesOf).getD (0, 0)).1 ∧
        t.getMem 0x50060#64 = nodeLo0 ((top.map nodesOf).getD (0, 0)).2 ∧
        t.getMem 0x50068#64 = nodeLo1 ((top.map nodesOf).getD (0, 0)).2 ∧
        nodeHiBit ((top.map nodesOf).getD (0, 0)).1 = 0 ∧
        nodeHiBit ((top.map nodesOf).getD (0, 0)).2 = 0 ∧
        c.blocks ≤ KG_SR_BL)

-- A2 — finish contract: `S54FinishSpec` and its proof `s54_finish_spec` are in `S54KgFinish`.

/-! ### A4 — whole guest -/

theorem s54_all_run_safe_of_search (hMS : S54MsSpec2) (hF : S54FinishSpec) (sk : SecretKey) :
    SafeSimRun s54KgImage (natKgInit sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch s54KgImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧
      readBuffer t 32 16 = pk ∧ c.blocks ≤ KG_BL) := by
  obtain ⟨u0, hs0, hpc0, hsp0, hgp0, _, hseed0, htab0, hro0, hr0, hr1, hzlo, hzhi⟩ := s54Kg_start sk
  have hTree0 := s54_ht_tree_safe sk u0 hpc0 hsp0 hgp0 hseed0 htab0 hro0 hr0 hr1 hzlo hzhi
  have hTree : SafeSimRun s54KgImage u0 (htLeavesM (skSeedOf sk) 3 0 none) 67000000
      (fun u lv k =>
        (u.pc = S54_PC_ms_search ∧ u.getReg .x2 = 0xfffd30#64 ∧ u.getReg .x3 = 0x1000#64 ∧
        S54MsTabAt u 0xfffd30#64 ∧ TipStaged128 u lv.1 ∧ u.getMem 0x1008#64 = 0#64 ∧
        u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64 ∧
        (∀ a : Word, 0x50000 ≤ a.toNat → a.toNat < 0x70000 → u.getMem a = 0#64) ∧
        (∀ a : Word, 0x7ce00 ≤ a.toNat → a.toNat < 0xfffcb8 → u.getMem a = 0#64) ∧
        Cost k 94000000 380854) ∧ Out (htLeavesM (skSeedOf sk) 3 0 none) lv) :=
    SafeSimRun0.conseq hTree0 le_rfl fun _ _ _ h _ => ⟨h, h.2⟩
  unfold keygenIdealS htTreeS
  simp only [bind_assoc, pure_bind]
  refine SafeSimRun.steps_run (m := 67000000 + (KG_SR_STEPS + 100)) hs0 ?_ (by unfold KG_STEPS; omega)
  refine SafeSimRun.bind_flat hTree ?_
  rintro u1 lv c1 ⟨⟨p1, sp1, gp1, tab1, stg1, z1, z30, z38, za, zb, hc1⟩, hout⟩ _
  have hSearch := hMS (skSeedOf sk) lv u1 hout p1 sp1 gp1 tab1 stg1 z1 z30 z38 za zb
  refine SafeSimRun.bind_flat hSearch ?_
  rintro u2 top c2 ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hc2⟩ _
  have hFin := hF u2 _ f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13
  refine hFin.conseq le_rfl ?_
  rintro t pk c3 ⟨hf, h5, h10, hpk, hc3⟩ _
  refine ⟨hf, h5, h10, hpk, ?_⟩
  simp only [ExecCost.add, KG_BL]
  have := hc1.2; have := hc3.2
  omega

/-! ### B2 — cycle budget -/

theorem emu_kg_limit : emuKgCycles KG_STEPS KG_BL < CYCLE_LIMIT := by
  unfold emuKgCycles KG_STEPS KG_BL CYCLE_LIMIT ORACLE_QUERY_RISCV_CYCLES
  decide

/-! ### B3 — images and static facts -/

/-- `Keygen.images69` with the keygen slot replaced by the compressed VM image. The `.sign` and
`.verify` cases agree definitionally with `Survive.Keygen.images69`. -/
def images69' (sg : Image) : Program → Image
  | .keygen => emuKeygenImage
  | .sign => sg
  | .verify => Survive.verifyImage

theorem installed' (sg : Image) : images69' sg .keygen = emuKeygenImage := rfl
theorem images69'_sign (sg : Image) : images69' sg .sign = sg := rfl

theorem keygen_byteSize' (sg : Image) : (images69' sg .keygen).byteSize = 3224 := emuKeygen_byteSize

theorem keygen_extent' :
    emuKeygenImage.code.length = 150 ∧ emuKeygenImage.data.length = 2624 ∧
    dataBase emuKeygenImage = 0xfff5c0 :=
  ⟨emuKeygen_codeLen, emuKeygen_dataLen, emuKeygen_dataBase⟩

theorem keygen_valid' : emuKeygenImage.Valid Red.Sizes69 layout69 :=
  ⟨emuKeygen_byteSize.trans_lt (by decide), by unfold LayoutValid; rw [emuKeygen_dataBase]; decide⟩

/-! ### B4 — host simulation and `ProgOkP` -/

theorem emu_keygen_sim_of (hMS : S54MsSpec2) (hF : S54FinishSpec)
    (imgs : Program → Image) (code : imgs .keygen = emuKeygenImage) (sk : SecretKey) :
    ExecSim
      (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
        e.compressions = blks ∧ e.cycles ≤ emuKgCycles KG_STEPS KG_BL)
      (Riscv.execute (imgs .keygen) CYCLE_LIMIT (initialState (sub69 layout69 imgs) .keygen sk))
      (keygenIdealS searchP sk) :=
  emu_keygen_sim_of_guest emu_kg_limit (s54_all_run_safe_of_search hMS hF) imgs code sk

theorem keygen_ok_of' (hMS : S54MsSpec2) (hF : S54FinishSpec)
    (imgs : Program → Image) (code : imgs .keygen = emuKeygenImage) :
    ProgOkP layout69 imgs .keygen :=
  emu_keygen_ok_of_guest emu_kg_limit (s54_all_run_safe_of_search hMS hF) imgs code

theorem keygen_ok_of (hMS : S54MsSpec2) (hF : S54FinishSpec) (sg : Image) :
    Top.ProgOkP layout69 (images69' sg) .keygen :=
  keygen_ok_of' hMS hF (images69' sg) rfl

theorem keygen_cycles_of (hMS : S54MsSpec2) (hF : S54FinishSpec) (sg : Image) (h : Hash)
    (sk : SecretKey) :
    (evalWithAnswerFn h ((Top.sub69 layout69 (images69' sg)).run .keygen sk)).cycles ≤
      emuKgCycles KG_STEPS KG_BL := by
  refine le_trans (eval_run_cycles (Top.sub69 layout69 (images69' sg)) .keygen sk h).le ?_
  exact ((emu_keygen_sim_of hMS hF (images69' sg) rfl sk).eval h).2.2.2

/-- `keygen_ok` with the finish routine discharged; only the search contract remains. -/
theorem keygen_ok_of_search (hMS : S54MsSpec2) (sg : Image) :
    Top.ProgOkP layout69 (images69' sg) .keygen :=
  keygen_ok_of hMS s54_finish_spec sg

/-- The search contract, proved in `S54KgSearchC` (its `Srch.S54MsSpec2` is a textual copy). -/
theorem s54_ms_spec2 : S54MsSpec2 := Srch.s54_ms_search_safe

/-- Keygen correctness for the VM-hosted keygen image, with no remaining hypotheses. -/
theorem keygen_ok (sg : Image) : Top.ProgOkP layout69 (images69' sg) .keygen :=
  keygen_ok_of_search s54_ms_spec2 sg

theorem keygen_cycles (sg : Image) (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h ((Top.sub69 layout69 (images69' sg)).run .keygen sk)).cycles ≤
      emuKgCycles KG_STEPS KG_BL :=
  keygen_cycles_of s54_ms_spec2 s54_finish_spec sg h sk

end ShrincsGolfCandidate.S2769.Machine.S54Kg
end
