import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
import ShrincsGolfCandidate.Wct5.Machine.BuildTree
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-!
# RV64IM Verification Proof for `submission.run .sign` (WCT5-H43 `M2-3424`)

Proves the master lockstep simulation theorem `sign_execSim` relating
`Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input)` to
`Scheme.signIdeal input`, and derives all four `Certificate` signing requirements:
- `sign_output`
- `sign_compressions`
- `sign_calls`
- `sign_termination` (`< CYCLE_LIMIT`)
-/

namespace ShrincsGolfCandidate.Wct5.Machine.SignProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
open ShrincsGolfCandidate.Wct5.Machine.BuildTree
open ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-! ### Equational Lemmas & Irreducibility Guards (Kernel Safety) -/

private theorem searchLoop_zero {β : Type} (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (ctr : Nat) :
    searchLoop inputs decode 0 ctr = pure none := rfl

private theorem searchLoop_succ {β : Type} (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (fuel ctr : Nat) :
    searchLoop inputs decode (fuel + 1) ctr =
      (hQuery (inputs ctr) >>= fun ans =>
        match decode ans with
        | some v => pure (some (ctr, v))
        | none => searchLoop inputs decode fuel (ctr + 1)) := rfl

private theorem signWctLoop_zero (skSeed : BitVec 128) (pos : Nat)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (roots sigNodes : List Node) (authHi chainHi : List Bool) :
    signWctLoop skSeed pos coords 0 roots sigNodes authHi chainHi =
      pure (roots.reverse, sigNodes, authHi, chainHi) := rfl

private theorem signWctLoop_succ (skSeed : BitVec 128) (pos : Nat)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (rem : Nat) (roots sigNodes : List Node) (authHi chainHi : List Bool)
    (j : Nat) (hj : WCT_K - (rem + 1) = j) (hjlt : j < WCT_K) :
    signWctLoop skSeed pos coords (rem + 1) roots sigNodes authHi chainHi =
      (treehashM true skSeed j pos (some (coords ⟨j, hjlt⟩).1.val)
          (some (wctUnrankFun j (coords ⟨j, hjlt⟩).2)) WCT_HC 0 >>= fun res =>
        signWctLoop skSeed pos coords rem
          (ansNode res.1 :: roots)
          (sigNodes ++ res.2.2 ++ res.2.1)
          (authHi ++ packAuthHi res.2.1)
          (chainHi ++ packChainHi (wctUnrankFun j (coords ⟨j, hjlt⟩).2) res.2.2 (wctHiCap j))) := by
  subst hj; rfl

private theorem signHtLoop_zero (skSeed : BitVec 128) (remPos : Nat)
    (curRoot : BitVec 256) (sigNodes : List Node) (authHi chainHi : List Bool)
    (ctrs : List (BitVec 23)) :
    signHtLoop skSeed 0 remPos curRoot sigNodes authHi chainHi ctrs =
      pure (some (sigNodes, authHi, chainHi, ctrs.reverse)) := rfl

private theorem signHtLoop_succ (skSeed : BitVec 128)
    (rem remPos : Nat) (curRoot : BitVec 256) (sigNodes : List Node)
    (authHi chainHi : List Bool) (ctrs : List (BitVec 23))
    (l hl leaf tree : Nat)
    (h1 : D_LAYERS - (rem + 1) = l) (h2 : htHeight l = hl)
    (h3 : remPos % 2 ^ hl = leaf) (h4 : remPos / 2 ^ hl = tree) :
    signHtLoop skSeed (rem + 1) remPos curRoot sigNodes authHi chainHi ctrs =
      (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0 >>= fun found =>
        match found with
        | none => pure none
        | some (ctrL, vHt) =>
            let vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
            treehashM false skSeed l tree (some leaf) (some vf) hl 0 >>= fun res =>
            signHtLoop skSeed rem tree res.1
              (sigNodes ++ res.2.2 ++ res.2.1)
              (authHi ++ packAuthHi res.2.1)
              (chainHi ++ packChainHi vf res.2.2 (htHiCap l))
              (BitVec.ofNat 23 ctrL :: ctrs)) := by
  subst h4 h3 h2 h1; rfl

private theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) =
      (hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun rAns =>
        searchLoop (fun c => wireHMsg c (rAns.extractLsb' 0 128) msg) decodeHMsg M_FTS 0 >>= fun found =>
          match found with
          | none => pure none
          | some (ctrFts, posBv, coords) =>
              signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [] [] [] >>= fun wctRes =>
                hQuery (wireForestRoot posBv.toNat wctRes.1) >>= fun frAns =>
                  signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat frAns wctRes.2.1 [] [] [] >>= fun htRes =>
                    match htRes with
                    | none => pure none
                    | some (allNodes, htAuthHi, htChainHi, ctrsHt) =>
                        let allHi := wctRes.2.2.1 ++ htAuthHi ++ wctRes.2.2.2 ++ htChainHi
                        pure (some (encodeSig {
                          r      := rAns.extractLsb' 0 128
                          nodeLo := fun k => nodeLo (allNodes.getD k.val 0)
                          hiBits := bitVecOfFn HI_BITS (fun i => allHi.getD i false)
                          ctrsHt := fun l => ctrsHt.getD l.val 0
                          ctrFts := BitVec.ofNat 25 ctrFts }))) := rfl

attribute [local irreducible] treehashM searchLoop signWctLoop signHtLoop signIdeal

/-! ============================================================================
    SECTION 1: Top-Level Code Slice, `CodeAt`, and Bitvector / Wire Helpers
    ============================================================================ -/

/-- The 257 top-level RV64IM instructions of `signImage` (`0x1000..0x1400`). -/
def signTopCode : List (BitVec 32) := [
  0x00001337#32, 0x00200293#32, 0x00533023#32, 0x00003383#32, 0x00803e03#32, 0x00733423#32,
  0x01c33823#32, 0x03003383#32, 0x00733c23#32, 0x03803383#32, 0x02733023#32, 0x04003383#32,
  0x02733423#32, 0x04803383#32, 0x02733823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32,
  0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x000013b7#32, 0x20038393#32,
  0x0003be03#32, 0x0083be83#32, 0x05c03823#32, 0x05d03c23#32, 0x01c33423#32, 0x01d33823#32,
  0x00000413#32, 0x01c9c4b7#32, 0x38048493#32, 0x00001937#32, 0x02041293#32, 0x0032e293#32,
  0x00593023#32, 0x00000293#32, 0x00090513#32, 0x04000593#32, 0x00001637#32, 0x24060613#32,
  0x00000073#32, 0x5bc000ef#32, 0x00051c63#32, 0x00140413#32, 0xfc9448e3#32, 0x00100293#32,
  0x00100513#32, 0x00000073#32, 0x000012b7#32, 0xda828293#32, 0x02741313#32, 0x0062b023#32,
  0x00001e37#32, 0x240e0e13#32, 0x000e3e83#32, 0x002e9d13#32, 0x015d5d13#32, 0x00400513#32,
  0x02c00593#32, 0x02000613#32, 0x390000ef#32, 0x00000d93#32, 0x00000b13#32, 0x00000a93#32,
  0x02800b93#32, 0x00200293#32, 0x005b1a63#32, 0x00500513#32, 0x02400593#32, 0x01800613#32,
  0x368000ef#32, 0x000012b7#32, 0x24828293#32, 0x001b5313#32, 0x00331313#32, 0x006282b3#32,
  0x0002b383#32, 0x001b7313#32, 0x00030463#32, 0x0203d393#32, 0x1ff3fa13#32, 0x0093d513#32,
  0x00200293#32, 0x025b5263#32, 0x00004e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x00300593#32,
  0x02b00613#32, 0x00d00c13#32, 0x00300c93#32, 0x0200006f#32, 0x00020e37#32, 0xfffe0e13#32,
  0x01c57533#32, 0x00400593#32, 0x02300613#32, 0x00e00c13#32, 0x00400c93#32, 0x378000ef#32,
  0x00100413#32, 0x000b0493#32, 0x000d0913#32, 0x00900993#32, 0x000b8893#32, 0x584000ef#32,
  0x018a8ab3#32, 0x019b8bb3#32, 0x000012b7#32, 0x70028293#32, 0x004b1313#32, 0x006282b3#32,
  0x00e2b023#32, 0x00f2b423#32, 0x01681333#32, 0x006dedb3#32, 0x001b0b13#32, 0x00500293#32,
  0xf25b46e3#32, 0x00001337#32, 0x60000293#32, 0x02ad9393#32, 0x0072e2b3#32, 0x00533023#32,
  0x01a33423#32, 0x000013b7#32, 0x70038393#32, 0x0003be03#32, 0x01c33823#32, 0x0083be03#32,
  0x01c33c23#32, 0x0103be03#32, 0x03c33023#32, 0x0183be03#32, 0x03c33423#32, 0x0203be03#32,
  0x03c33823#32, 0x0283be03#32, 0x03c33c23#32, 0x0303be03#32, 0x05c33023#32, 0x0383be03#32,
  0x05c33423#32, 0x0403be03#32, 0x05c33823#32, 0x0483be03#32, 0x05c33c23#32, 0x06033023#32,
  0x06033423#32, 0x06033823#32, 0x06033c23#32, 0x00000293#32, 0x00030513#32, 0x08000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00000b13#32, 0x000a8d93#32, 0x00800993#32,
  0x00300293#32, 0x005b5463#32, 0x00900993#32, 0x1f000c13#32, 0x00300293#32, 0x005b4863#32,
  0x1f100c13#32, 0x005b0463#32, 0x1ef00c13#32, 0x00100293#32, 0x013292b3#32, 0xfff28293#32,
  0x005d7a33#32, 0x013d5933#32, 0x00001337#32, 0x000013b7#32, 0x20038393#32, 0x01233423#32,
  0x0003be03#32, 0x01c33823#32, 0x0083be03#32, 0x01c33c23#32, 0x0103be03#32, 0x03c33023#32,
  0x0183be03#32, 0x03c33423#32, 0x02033823#32, 0x02033c23#32, 0x00400493#32, 0x008b1293#32,
  0x0054e4b3#32, 0x00ca1293#32, 0x0054e4b3#32, 0x00000413#32, 0x007a1cb7#32, 0x200c8c93#32,
  0x01841293#32, 0x0054e2b3#32, 0x00001337#32, 0x00533023#32, 0x00000293#32, 0x00030513#32,
  0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x000c0613#32, 0x24c000ef#32,
  0x00051863#32, 0x00140413#32, 0xfd9444e3#32, 0xd69ff06f#32, 0x01700293#32, 0x025b02b3#32,
  0x07428293#32, 0x0032d313#32, 0x0072f393#32, 0x00001e37#32, 0xd90e0e13#32, 0x006e0e33#32,
  0x00741eb3#32, 0x000e4f03#32, 0x01df6f33#32, 0x01ee0023#32, 0x008ede93#32, 0x001e4f03#32,
  0x01df6f33#32, 0x01ee00a3#32, 0x008ede93#32, 0x002e4f03#32, 0x01df6f33#32, 0x01ee0123#32,
  0x008ede93#32, 0x003e4f03#32, 0x01df6f33#32, 0x01ee01a3#32, 0x00000413#32, 0x000b0493#32,
  0x000d8a93#32, 0x000b8893#32, 0x368000ef#32, 0x014d8d93#32, 0x013d8db3#32, 0x00c00313#32,
  0x00300293#32, 0x005b4463#32, 0x00b00313#32, 0x006b8bb3#32, 0x00090d13#32, 0x001b0b13#32,
  0x00500293#32, 0xe85b48e3#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
]

set_option maxRecDepth 8000 in
private theorem signTopCode_len : signTopCode.length = 257 := rfl

set_option maxRecDepth 8000 in
private theorem signTopCode_take_eq :
    (signCode.drop ((0x1000#64 - 0x1000#64).toNat / 4)).take signTopCode.length =
      signTopCode := by
  change (signCode.drop 0).take 257 = signTopCode
  rfl

theorem codeAt_signTop : CodeAt signImage 0x1000#64 signTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [signTopCode_len]; decide) signTopCode_take_eq

private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

private theorem sp_init_toNat : SP_INIT.toNat = MEMORY_BYTES := by decide
private theorem sp_init_al : SP_INIT.toNat % 8 = 0 := by decide
private theorem sp_init_lo : 0x2000 ≤ SP_INIT.toNat := by decide
private theorem sp_init_hi : SP_INIT.toNat ≤ MEMORY_BYTES := by decide

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_ofNat_shr_small {a k : Nat} (ha : a < 0x10000000) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) :=
  bv_ofNat_shr (lt_trans ha (by decide))

private theorem testBit_toNat_eq_getLsbD {n : Nat} (v : BitVec n) (i : Nat) :
    v.toNat.testBit i = v.getLsbD i := rfl

private theorem getLsbD_mask64 (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num)

private theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]
  rfl

private theorem pack_wireHMsg_w0_nat (ctr : Nat) (hctr : ctr < 2 ^ 32) :
    ((BitVec.ofNat 64 ctr <<< 32) ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctr % 2 ^ 32) * 2 ^ 32) := by
  rw [BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
  have hmul : ctr * 2 ^ 32 < 2 ^ 64 := by
    calc ctr * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hctr)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add (by decide : 3 < 2 ^ 32) (by decide) hmul, Nat.mod_eq_of_lt hctr]
  rfl

private theorem hmsg_pos_extract (ans : BitVec 256) :
    (((ans.extractLsb' 0 64) <<< 2) >>> 21) = BitVec.ofNat 64 (ans.extractLsb' 19 43).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h43 : i < 43
  · have hlt64 : 21 + i < 64 := by omega
    have hnot2 : ¬ (21 + i < 2) := by omega
    have heq : 21 + i - 2 = 19 + i := by omega
    simp only [hlt64, hnot2, heq, show 19 + i < 64 by omega, decide_true, Bool.true_and]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [h43]
  · have hge : ¬ (21 + i < 64) := by omega
    have h0 : Nat.testBit (ans.extractLsb' 19 43).toNat i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (ans.extractLsb' 19 43).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [hge]

private theorem wct_coord_extract (ans : BitVec 256) (j : Fin 5) :
    let word := ans.extractLsb' (64 * (1 + j.val / 2)) 64
    let w := if j.val % 2 = 0 then word else word >>> 32
    (w &&& 0x1FF#64) = BitVec.ofNat 64 (extractRawCoord ans j).1.val ∧
    ((w >>> 9) &&& (if j.val < 2 then 0x3FFF#64 else 0x1FFFF#64)) =
      BitVec.ofNat 64 (extractRawCoord ans j).2.val := by
  dsimp only [extractRawCoord]
  have hw_bit : ∀ k, k < 26 →
      (if j.val % 2 = 0 then ans.extractLsb' (64 * (1 + j.val / 2)) 64
       else ans.extractLsb' (64 * (1 + j.val / 2)) 64 >>> 32).getLsbD k =
        ans.getLsbD (64 + 32 * j.val + k) := by
    intro k hk
    by_cases hmod : j.val % 2 = 0
    · have heq : 64 * (1 + j.val / 2) + k = 64 + 32 * j.val + k := by omega
      simp [hmod, show k < 64 by omega, heq]
    · have hmod1 : j.val % 2 = 1 := by omega
      have heq : 64 * (1 + j.val / 2) + (32 + k) = 64 + 32 * j.val + k := by omega
      simp [hmod1, show 32 + k < 64 by omega, heq]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, show (0x1FF#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) by rfl,
        getLsbD_mask64 9 i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h9 : i < 9
    · simp only [h9, decide_true, Bool.and_true]
      rw [hw_bit i (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [h9]
    · simp only [h9, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hmask : (if j.val < 2 then (0x3FFF#64 : Word) else 0x1FFFF#64) =
        BitVec.ofNat 64 (2 ^ wctRb j.val - 1) := by
      unfold wctRb WCT_RB_A WCT_RB_B; split_ifs <;> rfl
    rw [hmask, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        getLsbD_mask64 (wctRb j.val) i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    have hrb_le : wctRb j.val ≤ 17 := by unfold wctRb WCT_RB_A WCT_RB_B; split_ifs <;> omega
    by_cases hrb : i < wctRb j.val
    · simp only [hrb, decide_true, Bool.and_true]
      rw [hw_bit (9 + i) (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [hrb, Nat.add_assoc]
    · simp only [hrb, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem pack_forestRoot_w0 (roots : List Node) (hlen : roots.length = WCT_K) :
    0x600#64 ||| (BitVec.ofNat 64 (hiMaskOf roots) <<< 42) =
      packHdr0 TAG_CIRCUIT KIND_FOREST_ROOT 0 0 0 0 (hiMaskOf roots) := by
  have hhm : hiMaskOf roots < 2 ^ 5 := by
    rw [← show WCT_K = 5 by rfl, ← hlen]; exact hiMaskOf_lt_pow roots
  have hmul : hiMaskOf roots * 2 ^ 42 < 2 ^ 64 := by
    calc hiMaskOf roots * 2 ^ 42 ≤ (2 ^ 5 - 1) * 2 ^ 42 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  rw [show (0x600#64 : Word) = BitVec.ofNat 64 (KIND_FOREST_ROOT * 2 ^ 8) by rfl,
      bv_or_shift_eq_add (by decide : KIND_FOREST_ROOT * 2 ^ 8 < 2 ^ 42) (by decide) hmul]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_FOREST_ROOT % 16 = KIND_FOREST_ROOT by rfl,
      Nat.mod_eq_of_lt (lt_trans hhm (by decide : 2 ^ 5 < 2 ^ 20))]
  simp

private def packHWotsBase (l leaf : Nat) : Word :=
  ((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12))

private theorem pack_wireHWots_w0_sign (l leaf ctrL : Nat)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    (packHWotsBase l leaf ||| (BitVec.ofNat 64 ctrL <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctrL % 2 ^ 24) * 2 ^ 24) := by
  unfold packHWotsBase
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
  rw [bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]
  have ha2 : 4 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb2 : leaf * 2 ^ 12 < 2 ^ 64 := by omega
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  have hb3 : ctrL * 2 ^ 24 < 2 ^ 64 := by
    calc ctrL * 2 ^ 24 ≤ (2 ^ 24 - 1) * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hc)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

private theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 43) (hhl : hl ≤ 16) :
    (BitVec.ofNat 64 remPos &&& ((1#64 <<< hl) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (remPos % 2 ^ hl) := by
  have hpow : 1 ≤ 2 ^ hl := Nat.one_le_pow hl 2 (by decide)
  have hpow_lt : 2 ^ hl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask : (1#64 <<< hl) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hl - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
    have h1 := bv_ofNat_add_neg1 (n := 2 ^ hl - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow] at h1
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (lt_trans hrem (by decide)),
      bv_ofNat_toNat_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by omega)) hpow_lt)]

private theorem wctSigBase_step (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + wctLc j + WCT_HC = wctSigBase (j + 1) := by
  unfold WCT_K at hj; interval_cases j <;> rfl

private theorem wctSigBase_bound (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + wctLc j + WCT_HC ≤ TOTAL_NODES := by
  unfold WCT_K at hj; interval_cases j <;> decide

private theorem wctChainHiBase_ge40 (j : Nat) : 40 ≤ wctChainHiBase j := by
  cases j with
  | zero => decide
  | succ j => cases j with
    | zero => decide
    | succ j => cases j with
      | zero => decide
      | succ j => cases j with
        | zero => decide
        | succ j => cases j <;> simp [wctChainHiBase]

private theorem wctChainHiBase_step (j : Nat) (hj : j < WCT_K) :
    wctChainHiBase j + wctHiCap j = wctChainHiBase (j + 1) := by
  unfold WCT_K at hj; interval_cases j <;> rfl

private theorem wctChainHiBase_le58 (j : Nat) (hj : j ≤ WCT_K) :
    wctChainHiBase j ≤ 58 := by
  unfold WCT_K at hj; interval_cases j <;> decide

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl; interval_cases l <;> rfl

private theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl; interval_cases l <;> decide

private theorem htChainHiBase_ge58 (l : Nat) : 58 ≤ htChainHiBase l := by
  cases l with
  | zero => decide
  | succ l => cases l with
    | zero => decide
    | succ l => cases l with
      | zero => decide
      | succ l => cases l with
        | zero => decide
        | succ l => cases l <;> simp [htChainHiBase]

private theorem htChainHiBase_step (l : Nat) (hl : l < D_LAYERS) :
    htChainHiBase l + htHiCap l = htChainHiBase (l + 1) := by
  unfold D_LAYERS at hl; interval_cases l <;> rfl

private theorem htChainHiBase_le116 (l : Nat) (hl : l ≤ D_LAYERS) :
    htChainHiBase l ≤ HI_BITS := by
  unfold D_LAYERS at hl; interval_cases l <;> decide

private theorem list_getD_append_left {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : i < l1.length) : (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type} [Inhabited α] (l1 l2 : List α) (i : Nat) (d : α)
    (hi : l1.length ≤ i) : (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-! ============================================================================
    SECTION 2: Initial State Memory Layout (`initialState submission .sign`)
    ============================================================================ -/

private theorem initialState_sign_eq (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk, msg) =
      ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_SK) (bytes sk)).writeBytesAsWords
        (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase signImage)) signImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SK) (bytes sk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase signImage)) = _
  have hdb : Riscv.dataBase signImage = MEMORY_BYTES := by decide
  have hdata : signImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]
  rfl

private theorem initialState_sign_pc (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 := by
  rw [initialState_sign_eq]
  have hpc : ∀ (s : MachineState) (base : Word) (bs : List (BitVec 8)), (s.writeBytesAsWords base bs).pc = s.pc := by
    intro s base bs
    induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
    | h bs ih =>
      cases bs with
      | nil => unfold MachineState.writeBytesAsWords; rfl
      | cons b bs' =>
        rw [MachineState.writeBytesAsWords]
        exact ih _ (by change (List.drop 7 bs').length < (b :: bs').length; simp) _ _
  change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).pc = _
  rw [hpc, hpc]; rfl

private theorem initialState_sign_sp (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getReg .x2 = SP_INIT := by
  rw [initialState_sign_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_sign_sk (sk : SecretKey) (msg : Message) (k : Nat) (hk : k < 4) :
    (initialState submission .sign (sk, msg)).getMem (BitVec.ofNat 64 (8 * k)) =
      sk.extractLsb' (64 * k) 64 := by
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · have h0 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 LAYOUT_SK + BitVec.ofNat 64 (8 * k) := by
      simp [LAYOUT_SK]
    rw [h0]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SK) sk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ sk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega)] at h1
    simp [LAYOUT_MSG] at h1; omega

private theorem initialState_sign_skPrf (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧
    (initialState submission .sign (sk, msg)).getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 := by
  constructor
  · have h := initialState_sign_sk sk msg 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi]
  · have h := initialState_sign_sk sk msg 1 (by decide)
    rw [show BitVec.ofNat 64 (8 * 1) = 8#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi]

private theorem initialState_sign_skSeed (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    (initialState submission .sign (sk, msg)).getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  constructor
  · have h := initialState_sign_sk sk msg 2 (by decide)
    rw [show BitVec.ofNat 64 (8 * 2) = 16#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
  · have h := initialState_sign_sk sk msg 3 (by decide)
    rw [show BitVec.ofNat 64 (8 * 3) = 24#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

private theorem initialState_sign_msg (sk : SecretKey) (msg : Message) (k : Nat) (hk : k < 4) :
    (initialState submission .sign (sk, msg)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_sign_eq, MachineState.getMem_setReg, ← bv_ofNat_add]
  refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
  intro i hi
  exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi

private theorem initialState_sign_zero (sk : SecretKey) (msg : Message)
    (a : Word) (ha : 80 ≤ a.toNat) :
    (initialState submission .sign (sk, msg)).getMem a = 0#64 := by
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rfl
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SK]; omega)] at h1
      simp [LAYOUT_SK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega)] at h1
    simp [LAYOUT_MSG] at h1; omega

/-! ============================================================================
    SECTION 3: Frame & Signature Memory Invariants (WCT5-H43)
    ============================================================================ -/

/-- All memory words below `0x1000` are unchanged between `s` and `t`. -/
private def LowMemEq (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a

private theorem LowMemEq.refl (s : MachineState) : LowMemEq s s := fun _ _ => rfl

private theorem LowMemEq.trans {s t u : MachineState}
    (h1 : LowMemEq s t) (h2 : LowMemEq t u) : LowMemEq s u :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem LowMemEq.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : LowMemEq s t :=
  fun a ha => h a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))

private theorem LowMemEq.getByte {s t : MachineState} (h : LowMemEq s t)
    (a : Word) (ha : a.toNat < 0x1000) : t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem LowMemEq.sigHiBitAt {s t : MachineState} (h : LowMemEq s t)
    {idx : Nat} {b : Bool} (hlt : idx < 256) (hb : SigHiBitAt s idx b) :
    SigHiBitAt t idx b := by
  unfold SigHiBitAt at hb ⊢
  rw [h.getByte _ (by
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)]
    simp [LAYOUT_SIG, OFF_HI]; omega)]
  exact hb

/-- Saved `H_msg` output sits at `ADDR_DIG[0..32)`. -/
private def DigValid (mAns : BitVec 256) (s : MachineState) : Prop :=
  ∀ k < 4, s.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = mAns.extractLsb' (64 * k) 64

private theorem DigValid.of_memEqOutside {ranges : List (Nat × Nat)} {mAns : BitVec 256}
    {s t : MachineState} (h1 : DigValid mAns s) (h2 : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid mAns t := by
  intro k hk
  rw [h2]
  · exact h1 k hk
  · intro rng hrng
    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

private theorem DigValid.of_memAlignedEqOutside {ranges : List (Nat × Nat)} {mAns : BitVec 256}
    {s t : MachineState} (h1 : DigValid mAns s) (h2 : MemAlignedEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid mAns t := by
  intro k hk
  rw [h2]
  · exact h1 k hk
  · rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]; omega
  · intro rng hrng
    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

private theorem wctCntValid_of_memEqOutside {wc lc vc : Nat} (hlc : lc ≤ 5) (hvc : vc < 64)
    {ranges : List (Nat × Nat)} {s t : MachineState}
    (h1 : WctCntTableValid wc lc vc s) (h2 : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1680 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid wc lc vc t := by
  intro m hm sum hs
  rw [h2.getHalfword hal]
  · exact h1 m hm sum hs
  · intro rng hrng
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

private theorem wctCntValid_of_memAlignedEqOutside {wc lc vc : Nat} (hlc : lc ≤ 5) (hvc : vc < 64)
    {ranges : List (Nat × Nat)} {s t : MachineState}
    (h1 : WctCntTableValid wc lc vc s) (h2 : MemAlignedEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1680 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid wc lc vc t := by
  intro m hm sum hs
  rw [h2.getHalfword hal]
  · exact h1 m hm sum hs
  · intro rng hrng
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

/-- `HBUF[8..64)` holds `(R, msg, 0)` during `sign_hmsg_loop`. -/
private def HbufHMsgTail (r : BitVec 128) (msg : Message) (s : MachineState) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = r.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 16#64) = r.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 24#64) = msg.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 32#64) = msg.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 40#64) = msg.extractLsb' 128 64 ∧
  s.getMem (ADDR_HBUF + 48#64) = msg.extractLsb' 192 64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

/-- `HBUF[8..64)` holds `(tree, curRoot[0..4], 0, 0)` during `sign_hwots_loop`. -/
private def HbufHWotsTail (tree : Nat) (curRoot : BitVec 256) (s : MachineState) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree ∧
  s.getMem (ADDR_HBUF + 16#64) = curRoot.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 24#64) = curRoot.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 32#64) = curRoot.extractLsb' 128 64 ∧
  s.getMem (ADDR_HBUF + 40#64) = curRoot.extractLsb' 192 64 ∧
  s.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

/-- Cumulative signature-prefix invariant maintained across WCT and HT tree builds. -/
private structure SigPrefixInv (skSeed r : BitVec 128) (ctrFts nNodes jWct lHt : Nat)
    (sigNodes : List Node) (wctAuthHi htAuthHi wctChainHi htChainHi : List Bool)
    (s : MachineState) : Prop where
  hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64
  hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64
  hr0  : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = r.extractLsb' 0 64
  hr1  : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = r.extractLsb' 64 64
  hfts : ∀ b < 25, SigHiBitAt s (231 + b) ((BitVec.ofNat 25 ctrFts).getLsbD b)
  hlenN  : sigNodes.length = nNodes
  hnodes : ∀ i (hi : i < sigNodes.length), SigNodeLoAt s i (nodeLo sigNodes[i])
  hlenWA : wctAuthHi.length = 4 * jWct
  hWA    : ∀ i < 4 * jWct, SigHiBitAt s i (wctAuthHi.getD i false)
  hlenHA : htAuthHi.length = 4 * lHt
  hHA    : ∀ i < 4 * lHt, SigHiBitAt s (20 + i) (htAuthHi.getD i false)
  hlenWC : wctChainHi.length = wctChainHiBase jWct - 40
  hWC    : ∀ i < wctChainHiBase jWct - 40, SigHiBitAt s (40 + i) (wctChainHi.getD i false)
  hlenHC : htChainHi.length = htChainHiBase lHt - 58
  hHC    : ∀ i < htChainHiBase lHt - 58, SigHiBitAt s (58 + i) (htChainHi.getD i false)
  hzeroWA : ∀ idx, 4 * jWct ≤ idx → idx < 20 → SigHiBitAt s idx false
  hzeroHA : ∀ idx, 20 + 4 * lHt ≤ idx → idx < 40 → SigHiBitAt s idx false
  hzeroWC : ∀ idx, wctChainHiBase jWct ≤ idx → idx < 58 → SigHiBitAt s idx false
  hzeroHC : ∀ idx, htChainHiBase lHt ≤ idx → idx < 116 → SigHiBitAt s idx false

private theorem SigPrefixInv.of_lowMemEq {skSeed r : BitVec 128} {ctrFts nNodes jWct lHt : Nat}
    {sigNodes : List Node} {wctAuthHi htAuthHi wctChainHi htChainHi : List Bool}
    {s t : MachineState}
    (h : SigPrefixInv skSeed r ctrFts nNodes jWct lHt sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s)
    (hlm : LowMemEq s t) (hn : nNodes ≤ TOTAL_NODES) (hj : jWct ≤ WCT_K) (hl : lHt ≤ D_LAYERS) :
    SigPrefixInv skSeed r ctrFts nNodes jWct lHt sigNodes wctAuthHi htAuthHi wctChainHi htChainHi t where
  hsk0 := by rw [hlm 16#64 (by decide), h.hsk0]
  hsk1 := by rw [hlm 24#64 (by decide), h.hsk1]
  hr0 := by rw [hlm _ (by decide), h.hr0]
  hr1 := by rw [hlm _ (by decide), h.hr1]
  hfts := fun b hb => hlm.sigHiBitAt (by omega) (h.hfts b hb)
  hlenN := h.hlenN
  hnodes := fun i hi => by
    have := h.hlenN
    have hilt : i < TOTAL_NODES := by omega
    have hnd := h.hnodes i hi
    exact ⟨by rw [hlm _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega), hnd.1],
           by rw [hlm _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega), hnd.2]⟩
  hlenWA := h.hlenWA
  hWA := fun i hi => hlm.sigHiBitAt (by unfold WCT_K at hj; omega) (h.hWA i hi)
  hlenHA := h.hlenHA
  hHA := fun i hi => hlm.sigHiBitAt (by unfold D_LAYERS at hl; omega) (h.hHA i hi)
  hlenWC := h.hlenWC
  hWC := fun i hi => hlm.sigHiBitAt (by have := wctChainHiBase_le58 jWct hj; omega) (h.hWC i hi)
  hlenHC := h.hlenHC
  hHC := fun i hi => hlm.sigHiBitAt (by have := htChainHiBase_le116 lHt hl; simp [HI_BITS] at this; omega) (h.hHC i hi)
  hzeroWA := fun idx h1 h2 => hlm.sigHiBitAt (by omega) (h.hzeroWA idx h1 h2)
  hzeroHA := fun idx h1 h2 => hlm.sigHiBitAt (by omega) (h.hzeroHA idx h1 h2)
  hzeroWC := fun idx h1 h2 => hlm.sigHiBitAt (by omega) (h.hzeroWC idx h1 h2)
  hzeroHC := fun idx h1 h2 => hlm.sigHiBitAt (by omega) (h.hzeroHC idx h1 h2)

private theorem SigPrefixInv.of_tailBitPreserved {skSeed r : BitVec 128} {ctrFts nNodes jWct lHt : Nat}
    {sigNodes : List Node} {wctAuthHi htAuthHi wctChainHi htChainHi : List Bool}
    {s t : MachineState}
    (h : SigPrefixInv skSeed r ctrFts nNodes jWct lHt sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s)
    (hlo : ∀ a : Word, a.toNat < 0xD90 → t.getByte a = s.getByte a)
    (hbits : ∀ idx < 256, idx < 116 ∨ 231 ≤ idx →
      (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) =
        (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8))
    (hn : nNodes ≤ TOTAL_NODES) (hj : jWct ≤ WCT_K) (hl : lHt ≤ D_LAYERS) :
    SigPrefixInv skSeed r ctrFts nNodes jWct lHt sigNodes wctAuthHi htAuthHi wctChainHi htChainHi t := by
  have hmem_lo : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0xD90 → t.getMem a = s.getMem a := by
    intro a hal ha
    apply getMem_eq_of_getByte_8 a hal
    intro j hj'
    have hlt : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    exact hlo _ (by omega)
  have hbit : ∀ {idx : Nat} {b : Bool}, idx < 256 → (idx < 116 ∨ 231 ≤ idx) →
      SigHiBitAt s idx b → SigHiBitAt t idx b := by
    intro idx b hlt hor hb; unfold SigHiBitAt at hb ⊢; rw [hbits idx hlt hor]; exact hb
  exact {
    hsk0 := by rw [hmem_lo 16#64 (by decide) (by decide), h.hsk0]
    hsk1 := by rw [hmem_lo 24#64 (by decide) (by decide), h.hsk1]
    hr0 := by rw [hmem_lo _ (by decide) (by decide), h.hr0]
    hr1 := by rw [hmem_lo _ (by decide) (by decide), h.hr1]
    hfts := fun b hb => hbit (by omega) (Or.inr (by omega)) (h.hfts b hb)
    hlenN := h.hlenN
    hnodes := fun i hi => by
      have := h.hlenN
      have hilt : i < TOTAL_NODES := by omega
      have hnd := h.hnodes i hi
      exact ⟨by rw [hmem_lo _
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES]; omega)
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
                hnd.1],
             by rw [hmem_lo _
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES]; omega)
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
                hnd.2]⟩
    hlenWA := h.hlenWA
    hWA := fun i hi => hbit (by unfold WCT_K at hj; omega) (Or.inl (by unfold WCT_K at hj; omega)) (h.hWA i hi)
    hlenHA := h.hlenHA
    hHA := fun i hi => hbit (by unfold D_LAYERS at hl; omega) (Or.inl (by unfold D_LAYERS at hl; omega)) (h.hHA i hi)
    hlenWC := h.hlenWC
    hWC := fun i hi => hbit (by have := wctChainHiBase_le58 jWct hj; omega) (Or.inl (by have := wctChainHiBase_le58 jWct hj; omega)) (h.hWC i hi)
    hlenHC := h.hlenHC
    hHC := fun i hi => hbit (by have := htChainHiBase_le116 lHt hl; simp [HI_BITS] at this; omega)
      (Or.inl (by have := htChainHiBase_le116 lHt hl; simp [HI_BITS] at this; omega)) (h.hHC i hi)
    hzeroWA := fun idx h1 h2 => hbit (by omega) (Or.inl (by omega)) (h.hzeroWA idx h1 h2)
    hzeroHA := fun idx h1 h2 => hbit (by omega) (Or.inl (by omega)) (h.hzeroHA idx h1 h2)
    hzeroWC := fun idx h1 h2 => hbit (by omega) (Or.inl (by omega)) (h.hzeroWC idx h1 h2)
    hzeroHC := fun idx h1 h2 => hbit (by omega) (Or.inl (by omega)) (h.hzeroHC idx h1 h2)
  }

private theorem SigPrefixInv.wct_subtreeHiZero {skSeed r : BitVec 128} {ctrFts j : Nat}
    {sigNodes : List Node} {wctAuthHi wctChainHi : List Bool} {vf : Nat → Nat} {s : MachineState}
    (h : SigPrefixInv skSeed r ctrFts (wctSigBase j) j 0 sigNodes wctAuthHi [] wctChainHi [] s)
    (hj : j < WCT_K) (hodd : oddPrefix vf (wctLc j) ≤ wctHiCap j) :
    SigHiZero s (subtreeHiPred (treeAuthHiBase true j) WCT_HC (wctChainHiBase j) vf (treeL true j)) := by
  intro idx hlt hp
  have hcb_le : wctChainHiBase j + wctHiCap j ≤ 58 := by
    rw [wctChainHiBase_step j hj]; exact wctChainHiBase_le58 (j + 1) (by unfold WCT_K at hj ⊢; omega)
  rcases hp with ⟨lvl, hlvl, hodd', heq⟩ | ⟨hlo, hhi⟩
  · simp only [treeAuthHiBase, wctAuthHiBase, ite_true] at heq
    exact h.hzeroWA idx (by omega) (by unfold WCT_K at hj; unfold WCT_HC at hlvl; omega)
  · simp only [treeL, ite_true] at hhi
    exact h.hzeroWC idx hlo (by omega)

private theorem SigPrefixInv.ht_subtreeHiZero {skSeed r : BitVec 128} {ctrFts l : Nat}
    {sigNodes : List Node} {wctAuthHi htAuthHi wctChainHi htChainHi : List Bool}
    {vf : Nat → Nat} {s : MachineState}
    (h : SigPrefixInv skSeed r ctrFts (htSigBase l) WCT_K l sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s)
    (hl : l < D_LAYERS) (hodd : oddPrefix vf HT_L ≤ htHiCap l) :
    SigHiZero s (subtreeHiPred (treeAuthHiBase false l) (htHeight l) (htChainHiBase l) vf (treeL false l)) := by
  intro idx hlt hp
  have hcb_le : htChainHiBase l + htHiCap l ≤ 116 := by
    rw [htChainHiBase_step l hl]
    have := htChainHiBase_le116 (l + 1) (by unfold D_LAYERS at hl ⊢; omega)
    simpa [HI_BITS] using this
  have hhl_le9 : htHeight l ≤ 9 := by unfold htHeight; split_ifs <;> omega
  rcases hp with ⟨lvl, hlvl, hodd', heq⟩ | ⟨hlo, hhi⟩
  · simp only [treeAuthHiBase, htAuthHiBase, Bool.false_eq_true, ↓reduceIte] at heq
    exact h.hzeroHA idx (by omega) (by unfold D_LAYERS at hl; omega)
  · simp only [treeL, Bool.false_eq_true, ↓reduceIte] at hhi
    exact h.hzeroHC idx hlo (by omega)

private theorem SigPrefixInv.after_wctBuildTree {skSeed r : BitVec 128} {ctrFts j : Nat}
    {sigNodes chains auth : List Node} {wctAuthHi wctChainHi : List Bool} {vf : Nat → Nat}
    {s t : MachineState}
    (hpre : SigPrefixInv skSeed r ctrFts (wctSigBase j) j 0 sigNodes wctAuthHi [] wctChainHi [] s)
    (hj : j < WCT_K) (hodd : oddPrefix vf (wctLc j) ≤ wctHiCap j)
    (hlenC : chains.length = wctLc j) (hlenA : auth.length = WCT_HC)
    (hsaved : SavedHolds t (wctSigBase j) (wctChainHiBase j) vf chains)
    (hauth : AuthHolds t (wctSigBase j) (wctLc j) (wctAuthHiBase j) auth)
    (hsr : SigRegionPreserved (wctSigBase j) (wctSigBase j + wctLc j + WCT_HC)
      (subtreeHiPred (wctAuthHiBase j) WCT_HC (wctChainHiBase j) vf (wctLc j)) s t) :
    SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (j + 1) 0
      (sigNodes ++ chains ++ auth)
      (wctAuthHi ++ packAuthHi auth) []
      (wctChainHi ++ packChainHi vf chains (wctHiCap j)) [] t := by
  have hbound := wctSigBase_bound j hj
  have hstep := wctSigBase_step j hj
  have hcb_ge := wctChainHiBase_ge40 j
  have hcb_step := wctChainHiBase_step j hj
  have hcb_le : wctChainHiBase j + wctHiCap j ≤ 58 := by
    rw [hcb_step]; exact wctChainHiBase_le58 (j + 1) (by unfold WCT_K at hj ⊢; omega)
  have hdisj : ∀ idx, (idx < 4 * j ∨ (4 * (j + 1) ≤ idx ∧ idx < 40) ∨
      (40 ≤ idx ∧ idx < wctChainHiBase j) ∨ wctChainHiBase j + oddPrefix vf (wctLc j) ≤ idx) →
      ¬ subtreeHiPred (wctAuthHiBase j) WCT_HC (wctChainHiBase j) vf (wctLc j) idx := by
    intro idx hcases hp
    have h0 : oddPrefix vf 0 = 0 := by simp [oddPrefix]
    have hj5 : j < 5 := hj
    rcases hp with ⟨lvl, hlvl, hodd', heq⟩ | ⟨hlo, hhi⟩
    · simp only [wctAuthHiBase] at heq
      unfold WCT_HC at hlvl
      rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
    · rcases hcases with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h <;> omega
  refine {
    hsk0 := by rw [hsr.preserves_getMem_below60 16#64 (by decide) (by decide), hpre.hsk0]
    hsk1 := by rw [hsr.preserves_getMem_below60 24#64 (by decide) (by decide), hpre.hsk1]
    hr0 := by rw [hsr.preserves_getMem_below60 _ (by decide) (by decide), hpre.hr0]
    hr1 := by rw [hsr.preserves_getMem_below60 _ (by decide) (by decide), hpre.hr1]
    hfts := fun b hb =>
      hsr.preserves_sigTailBitAt hbound (by omega) (fun hlt => by simp [HI_BITS] at hlt; omega) (hpre.hfts b hb)
    hlenN := by simp [hpre.hlenN, hlenC, hlenA, ← hstep]; omega
    hnodes := fun i hi => by
      have hlenS := hpre.hlenN
      have hlenAll : (sigNodes ++ chains ++ auth).length = wctSigBase j + wctLc j + WCT_HC := by
        simp [hlenS, hlenC, hlenA]; omega
      have hilt : i < wctSigBase j + wctLc j + WCT_HC := by omega
      by_cases h1 : i < wctSigBase j
      · have hi1 : i < (sigNodes ++ chains).length := by simp [hlenS, hlenC]; omega
        have hi0 : i < sigNodes.length := by omega
        rw [List.getElem_append_left hi1, List.getElem_append_left hi0]
        exact hsr.preserves_sigNodeLoAt (by omega) (Or.inl h1) (hpre.hnodes i hi0)
      · by_cases h2 : i < wctSigBase j + wctLc j
        · have hi1 : i < (sigNodes ++ chains).length := by simp [hlenS, hlenC]; omega
          rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
          have hc := (hsaved (i - wctSigBase j) (by omega)).1
          rw [show wctSigBase j + (i - wctSigBase j) = i by omega] at hc
          simpa [hlenS] using hc
        · rw [List.getElem_append_right (by simp [hlenS, hlenC]; omega)]
          have ha := (hauth (i - (wctSigBase j + wctLc j)) (by omega)).1
          rw [show wctSigBase j + wctLc j + (i - (wctSigBase j + wctLc j)) = i by omega] at ha
          simpa [hlenS, hlenC] using ha
    hlenWA := by simp [hpre.hlenWA, packAuthHi_length]; omega
    hWA := fun i hi => by
      by_cases hlt : i < 4 * j
      · rw [list_getD_append_left _ _ _ _ (by rw [hpre.hlenWA]; exact hlt)]
        exact hsr.preserves_sigHiBitAt (by unfold WCT_K at hj; omega)
          (fun _ => hdisj i (Or.inl hlt)) (hpre.hWA i hlt)
      · rw [list_getD_append_right _ _ _ _ (by rw [hpre.hlenWA]; omega), hpre.hlenWA]
        have ht : i - 4 * j < 4 := by omega
        rw [packAuthHi_getD auth ht]
        have hlvl : 2 * (i - 4 * j) + 1 < auth.length := by rw [hlenA]; unfold WCT_HC; omega
        have ha := (hauth (2 * (i - 4 * j) + 1) hlvl).2 (by omega)
        have hidx : wctAuthHiBase j + (2 * (i - 4 * j) + 1) / 2 = i := by unfold wctAuthHiBase; omega
        rw [hidx] at ha
        simpa [List.getD_eq_getElem?_getD, hlvl] using ha
    hlenHA := hpre.hlenHA
    hHA := fun i hi => by omega
    hlenWC := by
      simp only [List.length_append, hpre.hlenWC, packChainHi_length vf chains (wctHiCap j) (by rw [hlenC]; exact hodd)]
      omega
    hWC := fun i hi => by
      by_cases hlt : i < wctChainHiBase j - 40
      · rw [list_getD_append_left _ _ _ _ (by rw [hpre.hlenWC]; exact hlt)]
        exact hsr.preserves_sigHiBitAt (by omega)
          (fun _ => hdisj (40 + i) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))) (hpre.hWC i hlt)
      · rw [list_getD_append_right _ _ _ _ (by rw [hpre.hlenWC]; omega), hpre.hlenWC]
        set k := i - (wctChainHiBase j - 40)
        have hk_lt : k < wctHiCap j := by omega
        have hidx : 40 + i = wctChainHiBase j + k := by omega
        rw [hidx]
        by_cases hkop : k < oddPrefix vf (wctLc j)
        · obtain ⟨ci, hci, hev, heq_op⟩ := exists_oddPrefix_eq vf (wctLc j) k hkop
          rw [← heq_op, packChainHi_getD_even vf chains (wctHiCap j) (by rw [hlenC]; exact hci) hev]
          have hci_len : ci < chains.length := by rw [hlenC]; exact hci
          have hs := (hsaved ci hci_len).2 hev
          simpa [List.getD_eq_getElem?_getD, hci_len] using hs
        · rw [packChainHi_getD_unused vf chains (wctHiCap j) (by rw [hlenC]; omega) hk_lt]
          exact hsr.preserves_sigHiBitAt (by omega)
            (fun _ => hdisj (wctChainHiBase j + k) (Or.inr (Or.inr (Or.inr (by omega)))))
            (hpre.hzeroWC (wctChainHiBase j + k) (by omega) (by omega))
    hlenHC := hpre.hlenHC
    hHC := fun i hi => by simp [htChainHiBase] at hi
    hzeroWA := fun idx h1 h2 =>
      hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj idx (Or.inr (Or.inl ⟨h1, by omega⟩))) (hpre.hzeroWA idx (by omega) h2)
    hzeroHA := fun idx h1 h2 =>
      hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj idx (Or.inr (Or.inl ⟨by unfold WCT_K at hj; omega, h2⟩))) (hpre.hzeroHA idx h1 h2)
    hzeroWC := fun idx h1 h2 =>
      hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj idx (Or.inr (Or.inr (Or.inr (by omega))))) (hpre.hzeroWC idx (by omega) h2)
    hzeroHC := fun idx h1 h2 =>
      hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj idx (Or.inr (Or.inr (Or.inr (by simp only [htChainHiBase] at h1; omega)))))
        (hpre.hzeroHC idx h1 h2)
  }

private theorem SigPrefixInv.after_htBuildTree {skSeed r : BitVec 128} {ctrFts l : Nat}
    {sigNodes chains auth : List Node} {wctAuthHi htAuthHi wctChainHi htChainHi : List Bool}
    {vf : Nat → Nat} {s t : MachineState}
    (hpre : SigPrefixInv skSeed r ctrFts (htSigBase l) WCT_K l sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s)
    (hl : l < D_LAYERS) (hodd : oddPrefix vf HT_L ≤ htHiCap l)
    (hlenC : chains.length = HT_L) (hlenA : auth.length = htHeight l)
    (hsaved : SavedHolds t (htSigBase l) (htChainHiBase l) vf chains)
    (hauth : AuthHolds t (htSigBase l) HT_L (htAuthHiBase l) auth)
    (hsr : SigRegionPreserved (htSigBase l) (htSigBase l + HT_L + htHeight l)
      (subtreeHiPred (htAuthHiBase l) (htHeight l) (htChainHiBase l) vf HT_L) s t) :
    SigPrefixInv skSeed r ctrFts (htSigBase (l + 1)) WCT_K (l + 1)
      (sigNodes ++ chains ++ auth)
      wctAuthHi (htAuthHi ++ packAuthHi auth)
      wctChainHi (htChainHi ++ packChainHi vf chains (htHiCap l)) t := by
  have hbound := htSigBase_bound l hl
  have hstep := htSigBase_step l hl
  have hcb_ge := htChainHiBase_ge58 l
  have hcb_step := htChainHiBase_step l hl
  have hcb_le : htChainHiBase l + htHiCap l ≤ 116 := by
    rw [hcb_step]
    have := htChainHiBase_le116 (l + 1) (by unfold D_LAYERS at hl ⊢; omega)
    simpa [HI_BITS] using this
  have hhl_rng : htHeight l = 8 ∨ htHeight l = 9 := by unfold htHeight; split_ifs <;> simp
  have hdisj : ∀ idx, (idx < 20 + 4 * l ∨ (20 + 4 * (l + 1) ≤ idx ∧ idx < htChainHiBase l) ∨
      htChainHiBase l + oddPrefix vf HT_L ≤ idx) →
      ¬ subtreeHiPred (htAuthHiBase l) (htHeight l) (htChainHiBase l) vf HT_L idx := by
    intro idx hcases hp
    have h0 : oddPrefix vf 0 = 0 := by simp [oddPrefix]
    have hl5 : l < 5 := hl
    rcases hp with ⟨lvl, hlvl, hodd', heq⟩ | ⟨hlo, hhi⟩
    · simp only [htAuthHiBase] at heq
      rcases hcases with h | ⟨h1, h2⟩ | h <;> (rcases hhl_rng with h8 | h9 <;> omega)
    · rcases hcases with h | ⟨h1, h2⟩ | h <;> omega
  refine {
    hsk0 := by rw [hsr.preserves_getMem_below60 16#64 (by decide) (by decide), hpre.hsk0]
    hsk1 := by rw [hsr.preserves_getMem_below60 24#64 (by decide) (by decide), hpre.hsk1]
    hr0 := by rw [hsr.preserves_getMem_below60 _ (by decide) (by decide), hpre.hr0]
    hr1 := by rw [hsr.preserves_getMem_below60 _ (by decide) (by decide), hpre.hr1]
    hfts := fun b hb =>
      hsr.preserves_sigTailBitAt hbound (by omega) (fun hlt => by simp [HI_BITS] at hlt; omega) (hpre.hfts b hb)
    hlenN := by simp [hpre.hlenN, hlenC, hlenA, ← hstep]; omega
    hnodes := fun i hi => by
      have hlenS := hpre.hlenN
      have hlenAll : (sigNodes ++ chains ++ auth).length = htSigBase l + HT_L + htHeight l := by
        simp [hlenS, hlenC, hlenA]; omega
      have hilt : i < htSigBase l + HT_L + htHeight l := by omega
      by_cases h1 : i < htSigBase l
      · have hi1 : i < (sigNodes ++ chains).length := by simp [hlenS, hlenC]; omega
        have hi0 : i < sigNodes.length := by omega
        rw [List.getElem_append_left hi1, List.getElem_append_left hi0]
        exact hsr.preserves_sigNodeLoAt (by omega) (Or.inl h1) (hpre.hnodes i hi0)
      · by_cases h2 : i < htSigBase l + HT_L
        · have hi1 : i < (sigNodes ++ chains).length := by simp [hlenS, hlenC]; omega
          rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
          have hc := (hsaved (i - htSigBase l) (by omega)).1
          rw [show htSigBase l + (i - htSigBase l) = i by omega] at hc
          simpa [hlenS] using hc
        · rw [List.getElem_append_right (by simp [hlenS, hlenC]; omega)]
          have ha := (hauth (i - (htSigBase l + HT_L)) (by omega)).1
          rw [show htSigBase l + HT_L + (i - (htSigBase l + HT_L)) = i by omega] at ha
          simpa [hlenS, hlenC] using ha
    hlenWA := hpre.hlenWA
    hWA := fun i hi =>
      hsr.preserves_sigHiBitAt (by unfold WCT_K at hi; omega)
        (fun _ => hdisj i (Or.inl (by unfold WCT_K at hi; omega))) (hpre.hWA i hi)
    hlenHA := by simp [hpre.hlenHA, packAuthHi_length]; omega
    hHA := fun i hi => by
      by_cases hlt : i < 4 * l
      · rw [list_getD_append_left _ _ _ _ (by rw [hpre.hlenHA]; exact hlt)]
        exact hsr.preserves_sigHiBitAt (by unfold D_LAYERS at hl; omega)
          (fun _ => hdisj (20 + i) (Or.inl (by omega))) (hpre.hHA i hlt)
      · rw [list_getD_append_right _ _ _ _ (by rw [hpre.hlenHA]; omega), hpre.hlenHA]
        have ht : i - 4 * l < 4 := by omega
        rw [packAuthHi_getD auth ht]
        have hlvl : 2 * (i - 4 * l) + 1 < auth.length := by rw [hlenA]; rcases hhl_rng with h8 | h9 <;> omega
        have ha := (hauth (2 * (i - 4 * l) + 1) hlvl).2 (by omega)
        have hidx : htAuthHiBase l + (2 * (i - 4 * l) + 1) / 2 = 20 + i := by unfold htAuthHiBase; omega
        rw [hidx] at ha
        simpa [List.getD_eq_getElem?_getD, hlvl] using ha
    hlenWC := hpre.hlenWC
    hWC := fun i hi => by
      have hi18 : i < 18 := by simpa [WCT_K, wctChainHiBase] using hi
      exact hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj (40 + i) (Or.inr (Or.inl ⟨by unfold D_LAYERS at hl; omega, by omega⟩))) (hpre.hWC i hi)
    hlenHC := by
      simp only [List.length_append, hpre.hlenHC, packChainHi_length vf chains (htHiCap l) (by rw [hlenC]; exact hodd)]
      omega
    hHC := fun i hi => by
      by_cases hlt : i < htChainHiBase l - 58
      · rw [list_getD_append_left _ _ _ _ (by rw [hpre.hlenHC]; exact hlt)]
        exact hsr.preserves_sigHiBitAt (by omega)
          (fun _ => hdisj (58 + i) (Or.inr (Or.inl ⟨by unfold D_LAYERS at hl; omega, by omega⟩))) (hpre.hHC i hlt)
      · rw [list_getD_append_right _ _ _ _ (by rw [hpre.hlenHC]; omega), hpre.hlenHC]
        set k := i - (htChainHiBase l - 58)
        have hk_lt : k < htHiCap l := by omega
        have hidx : 58 + i = htChainHiBase l + k := by omega
        rw [hidx]
        by_cases hkop : k < oddPrefix vf HT_L
        · obtain ⟨ci, hci, hev, heq_op⟩ := exists_oddPrefix_eq vf HT_L k hkop
          rw [← heq_op, packChainHi_getD_even vf chains (htHiCap l) (by rw [hlenC]; exact hci) hev]
          have hci_len : ci < chains.length := by rw [hlenC]; exact hci
          have hs := (hsaved ci hci_len).2 hev
          simpa [List.getD_eq_getElem?_getD, hci_len] using hs
        · rw [packChainHi_getD_unused vf chains (htHiCap l) (by rw [hlenC]; omega) hk_lt]
          exact hsr.preserves_sigHiBitAt (by omega)
            (fun _ => hdisj (htChainHiBase l + k) (Or.inr (Or.inr (by omega))))
            (hpre.hzeroHC (htChainHiBase l + k) (by omega) (by omega))
    hzeroWA := fun idx h1 h2 => by unfold WCT_K at h1; omega
    hzeroHA := fun idx h1 h2 =>
      hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj idx (Or.inr (Or.inl ⟨h1, by omega⟩))) (hpre.hzeroHA idx (by omega) h2)
    hzeroWC := fun idx h1 h2 => by simp [WCT_K, wctChainHiBase] at h1; omega
    hzeroHC := fun idx h1 h2 =>
      hsr.preserves_sigHiBitAt (by omega)
        (fun _ => hdisj idx (Or.inr (Or.inr (by omega)))) (hpre.hzeroHC idx (by omega) h2)
  }

/-- Cumulative packed 23-bit HT counters invariant on tail bits `[116..231)`. -/
private structure CtrHtTailInv (lHt : Nat) (ctrs : List (BitVec 23)) (s : MachineState) : Prop where
  hlen  : ctrs.length = lHt
  hbits : ∀ l (hl : l < lHt) (b : Nat), b < 23 →
    SigHiBitAt s (HI_BITS + 23 * l + b) ((ctrs.reverse[l]'(by simp [hlen, hl])).getLsbD b)
  hzero : ∀ idx, HI_BITS + 23 * lHt ≤ idx → idx < 231 → SigHiBitAt s idx false

private theorem CtrHtTailInv.of_lowMemEq {lHt : Nat} {ctrs : List (BitVec 23)}
    {s t : MachineState} (h : CtrHtTailInv lHt ctrs s) (hlm : LowMemEq s t) (hl : lHt ≤ D_LAYERS) :
    CtrHtTailInv lHt ctrs t where
  hlen := h.hlen
  hbits := fun l hlt b hb => hlm.sigHiBitAt (by simp [HI_BITS, D_LAYERS] at *; omega) (h.hbits l hlt b hb)
  hzero := fun idx h1 h2 => hlm.sigHiBitAt (by omega) (h.hzero idx h1 h2)

private theorem CtrHtTailInv.of_sigRegionPreserved {nLo nHi lHt : Nat} {hiP : Nat → Prop}
    {ctrs : List (BitVec 23)} {s t : MachineState}
    (h : CtrHtTailInv lHt ctrs s) (hsr : SigRegionPreserved nLo nHi hiP s t)
    (hhi : nHi ≤ TOTAL_NODES) (hl : lHt ≤ D_LAYERS) :
    CtrHtTailInv lHt ctrs t where
  hlen := h.hlen
  hbits := fun l hlt b hb =>
    hsr.preserves_sigTailBitAt hhi (by simp [HI_BITS, D_LAYERS] at *; omega)
      (fun hlt' => by omega) (h.hbits l hlt b hb)
  hzero := fun idx h1 h2 =>
    hsr.preserves_sigTailBitAt hhi (by omega) (fun hlt' => by omega) (h.hzero idx h1 h2)

/-! ============================================================================
    SECTION 4: Symbolic Basic Blocks of `signTopCode` (WCT5-H43)
    ============================================================================ -/

private def sgBlkPrfPre     : List (BitVec 32) := (signTopCode.drop 0).take 21
private def sgBlkPrfPost    : List (BitVec 32) := (signTopCode.drop 22).take 12
private def sgBlkHMsgPre    : List (BitVec 32) := (signTopCode.drop 34).take 8
private def sgBlkHMsgChk    : List (BitVec 32) := (signTopCode.drop 44).take 1
private def sgBlkHMsgNext   : List (BitVec 32) := (signTopCode.drop 45).take 2
private def sgBlkFail       : List (BitVec 32) := (signTopCode.drop 47).take 2
private def sgBlkHMsgOk     : List (BitVec 32) := (signTopCode.drop 50).take 12
private def sgBlkWctInit    : List (BitVec 32) := (signTopCode.drop 63).take 4
private def sgBlkWctBwcChk  : List (BitVec 32) := (signTopCode.drop 67).take 2
private def sgBlkWctBwcArg  : List (BitVec 32) := (signTopCode.drop 69).take 3
private def sgBlkWctCoord0  : List (BitVec 32) := (signTopCode.drop 73).take 8
private def sgBlkWctCoordSh : List (BitVec 32) := (signTopCode.drop 81).take 1
private def sgBlkWctShape0  : List (BitVec 32) := (signTopCode.drop 82).take 4
private def sgBlkWctShapeA  : List (BitVec 32) := (signTopCode.drop 86).take 8
private def sgBlkWctShapeB  : List (BitVec 32) := (signTopCode.drop 94).take 7
private def sgBlkWctCallP   : List (BitVec 32) := (signTopCode.drop 102).take 5
private def sgBlkWctPost    : List (BitVec 32) := (signTopCode.drop 108).take 13
private def sgBlkFrPre      : List (BitVec 32) := (signTopCode.drop 121).take 37
private def sgBlkFrPost     : List (BitVec 32) := (signTopCode.drop 159).take 2
private def sgBlkHtH0       : List (BitVec 32) := (signTopCode.drop 161).take 3
private def sgBlkHtH1       : List (BitVec 32) := (signTopCode.drop 164).take 1
private def sgBlkHtV0       : List (BitVec 32) := (signTopCode.drop 165).take 3
private def sgBlkHtV1       : List (BitVec 32) := (signTopCode.drop 168).take 2
private def sgBlkHtV2       : List (BitVec 32) := (signTopCode.drop 170).take 1
private def sgBlkHtSetup    : List (BitVec 32) := (signTopCode.drop 171).take 27
private def sgBlkHWotsPre   : List (BitVec 32) := (signTopCode.drop 198).take 9
private def sgBlkHWotsArg   : List (BitVec 32) := (signTopCode.drop 208).take 1
private def sgBlkHWotsChk   : List (BitVec 32) := (signTopCode.drop 210).take 1
private def sgBlkHWotsNext  : List (BitVec 32) := (signTopCode.drop 211).take 2
private def sgBlkHWotsFail  : List (BitVec 32) := (signTopCode.drop 213).take 1
private def sgBlkCtrPrep    : List (BitVec 32) := (signTopCode.drop 214).take 9
private def sgBlkCtrOr      : List (BitVec 32) := (signTopCode.drop 224).take 1
private def sgBlkCtrSh      : List (BitVec 32) := (signTopCode.drop 226).take 1
private def sgBlkHtCallP    : List (BitVec 32) := (signTopCode.drop 238).take 4
private def sgBlkHtPost0    : List (BitVec 32) := (signTopCode.drop 243).take 5
private def sgBlkHtPost1    : List (BitVec 32) := (signTopCode.drop 248).take 1
private def sgBlkHtPost2    : List (BitVec 32) := (signTopCode.drop 249).take 5
private def sgBlkOk         : List (BitVec 32) := (signTopCode.drop 254).take 2

shrincs_block sgSymPrfPre     := symRun {} sgBlkPrfPre     0x1000#64 26
shrincs_block sgSymPrfPost    := symRun {} sgBlkPrfPost    0x1000#64 18
shrincs_block sgSymHMsgPre    := symRun {} sgBlkHMsgPre    0x1000#64 12
shrincs_block sgSymHMsgChk    := symRun {} sgBlkHMsgChk    0x1000#64 8
shrincs_block sgSymHMsgNext   := symRun {} sgBlkHMsgNext   0x1000#64 8
shrincs_block sgSymFail       := symRun {} sgBlkFail       0x1000#64 8
shrincs_block sgSymHMsgOk     := symRun {} sgBlkHMsgOk     0x1000#64 16
shrincs_block sgSymWctInit    := symRun {} sgBlkWctInit    0x1000#64 8
shrincs_block sgSymWctBwcChk  := symRun {} sgBlkWctBwcChk  0x1000#64 8
shrincs_block sgSymWctBwcArg  := symRun {} sgBlkWctBwcArg  0x1000#64 8
shrincs_block sgSymWctCoord0  := symRun {} sgBlkWctCoord0  0x1000#64 12
shrincs_block sgSymWctCoordSh := symRun {} sgBlkWctCoordSh 0x1000#64 8
shrincs_block sgSymWctShape0  := symRun {} sgBlkWctShape0  0x1000#64 8
shrincs_block sgSymWctShapeA  := symRun {} sgBlkWctShapeA  0x1000#64 12
shrincs_block sgSymWctShapeB  := symRun {} sgBlkWctShapeB  0x1000#64 12
shrincs_block sgSymWctCallP   := symRun {} sgBlkWctCallP   0x1000#64 10
shrincs_block sgSymWctPost    := symRun {} sgBlkWctPost    0x1000#64 18
shrincs_block sgSymFrPre      := symRun {} sgBlkFrPre      0x1000#64 42
shrincs_block sgSymFrPost     := symRun {} sgBlkFrPost     0x1000#64 8
shrincs_block sgSymHtH0       := symRun {} sgBlkHtH0       0x1000#64 8
shrincs_block sgSymHtH1       := symRun {} sgBlkHtH1       0x1000#64 8
shrincs_block sgSymHtV0       := symRun {} sgBlkHtV0       0x1000#64 8
shrincs_block sgSymHtV1       := symRun {} sgBlkHtV1       0x1000#64 8
shrincs_block sgSymHtV2       := symRun {} sgBlkHtV2       0x1000#64 8
shrincs_block sgSymHtSetup    := symRun {} sgBlkHtSetup    0x1000#64 32
shrincs_block sgSymHWotsPre   := symRun {} sgBlkHWotsPre   0x1000#64 14
shrincs_block sgSymHWotsArg   := symRun {} sgBlkHWotsArg   0x1000#64 8
shrincs_block sgSymHWotsChk   := symRun {} sgBlkHWotsChk   0x1000#64 8
shrincs_block sgSymHWotsNext  := symRun {} sgBlkHWotsNext  0x1000#64 8
shrincs_block sgSymHWotsFail  := symRun {} sgBlkHWotsFail  0x1000#64 8
shrincs_block sgSymCtrPrep    := symRun {} sgBlkCtrPrep    0x1000#64 14
shrincs_block sgSymCtrOr      := symRun {} sgBlkCtrOr      0x1000#64 8
shrincs_block sgSymCtrSh      := symRun {} sgBlkCtrSh      0x1000#64 8
shrincs_block sgSymHtCallP    := symRun {} sgBlkHtCallP    0x1000#64 8
shrincs_block sgSymHtPost0    := symRun {} sgBlkHtPost0    0x1000#64 10
shrincs_block sgSymHtPost1    := symRun {} sgBlkHtPost1    0x1000#64 8
shrincs_block sgSymHtPost2    := symRun {} sgBlkHtPost2    0x1000#64 10
shrincs_block sgSymOk         := symRun {} sgBlkOk         0x1000#64 8

private theorem sgIndepPrfPre     : allPcIndep sgBlkPrfPre     = true := rfl
private theorem sgIndepPrfPost    : allPcIndep sgBlkPrfPost    = true := rfl
private theorem sgIndepHMsgPre    : allPcIndep sgBlkHMsgPre    = true := rfl
private theorem sgIndepHMsgChk    : allPcIndep sgBlkHMsgChk    = true := rfl
private theorem sgIndepHMsgNext   : allPcIndep sgBlkHMsgNext   = true := rfl
private theorem sgIndepFail       : allPcIndep sgBlkFail       = true := rfl
private theorem sgIndepHMsgOk     : allPcIndep sgBlkHMsgOk     = true := rfl
private theorem sgIndepWctInit    : allPcIndep sgBlkWctInit    = true := rfl
private theorem sgIndepWctBwcChk  : allPcIndep sgBlkWctBwcChk  = true := rfl
private theorem sgIndepWctBwcArg  : allPcIndep sgBlkWctBwcArg  = true := rfl
private theorem sgIndepWctCoord0  : allPcIndep sgBlkWctCoord0  = true := rfl
private theorem sgIndepWctCoordSh : allPcIndep sgBlkWctCoordSh = true := rfl
private theorem sgIndepWctShape0  : allPcIndep sgBlkWctShape0  = true := rfl
private theorem sgIndepWctShapeA  : allPcIndep sgBlkWctShapeA  = true := rfl
private theorem sgIndepWctShapeB  : allPcIndep sgBlkWctShapeB  = true := rfl
private theorem sgIndepWctCallP   : allPcIndep sgBlkWctCallP   = true := rfl
private theorem sgIndepWctPost    : allPcIndep sgBlkWctPost    = true := rfl
private theorem sgIndepFrPre      : allPcIndep sgBlkFrPre      = true := rfl
private theorem sgIndepFrPost     : allPcIndep sgBlkFrPost     = true := rfl
private theorem sgIndepHtH0       : allPcIndep sgBlkHtH0       = true := rfl
private theorem sgIndepHtH1       : allPcIndep sgBlkHtH1       = true := rfl
private theorem sgIndepHtV0       : allPcIndep sgBlkHtV0       = true := rfl
private theorem sgIndepHtV1       : allPcIndep sgBlkHtV1       = true := rfl
private theorem sgIndepHtV2       : allPcIndep sgBlkHtV2       = true := rfl
private theorem sgIndepHtSetup    : allPcIndep sgBlkHtSetup    = true := rfl
private theorem sgIndepHWotsPre   : allPcIndep sgBlkHWotsPre   = true := rfl
private theorem sgIndepHWotsArg   : allPcIndep sgBlkHWotsArg   = true := rfl
private theorem sgIndepHWotsChk   : allPcIndep sgBlkHWotsChk   = true := rfl
private theorem sgIndepHWotsNext  : allPcIndep sgBlkHWotsNext  = true := rfl
private theorem sgIndepHWotsFail  : allPcIndep sgBlkHWotsFail  = true := rfl
private theorem sgIndepCtrPrep    : allPcIndep sgBlkCtrPrep    = true := rfl
private theorem sgIndepCtrOr      : allPcIndep sgBlkCtrOr      = true := rfl
private theorem sgIndepCtrSh      : allPcIndep sgBlkCtrSh      = true := rfl
private theorem sgIndepHtCallP    : allPcIndep sgBlkHtCallP    = true := rfl
private theorem sgIndepHtPost0    : allPcIndep sgBlkHtPost0    = true := rfl
private theorem sgIndepHtPost1    : allPcIndep sgBlkHtPost1    = true := rfl
private theorem sgIndepHtPost2    : allPcIndep sgBlkHtPost2    = true := rfl
private theorem sgIndepOk         : allPcIndep sgBlkOk         = true := rfl

private theorem sgPresPrfPre     : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymPrfPre.res.st.regs = true := rfl
private theorem sgPresPrfPost    : regFilePreserved [.x7, .x8, .x9, .x18, .x28, .x29] sgSymPrfPost.res.st.regs = true := rfl
private theorem sgPresHMsgPre    : regFilePreserved [.x5, .x10, .x11, .x12] sgSymHMsgPre.res.st.regs = true := rfl
private theorem sgPresHMsgChk    : regFilePreserved [] sgSymHMsgChk.res.st.regs = true := rfl
private theorem sgPresHMsgNext   : regFilePreserved [.x8] sgSymHMsgNext.res.st.regs = true := rfl
private theorem sgPresFail       : regFilePreserved [.x5, .x10] sgSymFail.res.st.regs = true := rfl
private theorem sgPresHMsgOk     : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x26, .x28, .x29] sgSymHMsgOk.res.st.regs = true := rfl
private theorem sgPresWctInit    : regFilePreserved [.x21, .x22, .x23, .x27] sgSymWctInit.res.st.regs = true := rfl
private theorem sgPresWctBwcChk  : regFilePreserved [.x5] sgSymWctBwcChk.res.st.regs = true := rfl
private theorem sgPresWctBwcArg  : regFilePreserved [.x10, .x11, .x12] sgSymWctBwcArg.res.st.regs = true := rfl
private theorem sgPresWctCoord0  : regFilePreserved [.x5, .x6, .x7] sgSymWctCoord0.res.st.regs = true := rfl
private theorem sgPresWctCoordSh : regFilePreserved [.x7] sgSymWctCoordSh.res.st.regs = true := rfl
private theorem sgPresWctShape0  : regFilePreserved [.x5, .x10, .x20] sgSymWctShape0.res.st.regs = true := rfl
private theorem sgPresWctShapeA  : regFilePreserved [.x10, .x11, .x12, .x24, .x25, .x28] sgSymWctShapeA.res.st.regs = true := rfl
private theorem sgPresWctShapeB  : regFilePreserved [.x10, .x11, .x12, .x24, .x25, .x28] sgSymWctShapeB.res.st.regs = true := rfl
private theorem sgPresWctCallP   : regFilePreserved [.x8, .x9, .x17, .x18, .x19] sgSymWctCallP.res.st.regs = true := rfl
private theorem sgPresWctPost    : regFilePreserved [.x5, .x6, .x21, .x22, .x23, .x27] sgSymWctPost.res.st.regs = true := rfl
private theorem sgPresFrPre      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymFrPre.res.st.regs = true := rfl
private theorem sgPresFrPost     : regFilePreserved [.x22, .x27] sgSymFrPost.res.st.regs = true := rfl
private theorem sgPresHtH0       : regFilePreserved [.x5, .x19] sgSymHtH0.res.st.regs = true := rfl
private theorem sgPresHtH1       : regFilePreserved [.x19] sgSymHtH1.res.st.regs = true := rfl
private theorem sgPresHtV0       : regFilePreserved [.x5, .x24] sgSymHtV0.res.st.regs = true := rfl
private theorem sgPresHtV1       : regFilePreserved [.x24] sgSymHtV1.res.st.regs = true := rfl
private theorem sgPresHtV2       : regFilePreserved [.x24] sgSymHtV2.res.st.regs = true := rfl
private theorem sgPresHtSetup    : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x20, .x25, .x28] sgSymHtSetup.res.st.regs = true := rfl
private theorem sgPresHWotsPre   : regFilePreserved [.x5, .x6, .x10, .x11, .x12] sgSymHWotsPre.res.st.regs = true := rfl
private theorem sgPresHWotsArg   : regFilePreserved [.x12] sgSymHWotsArg.res.st.regs = true := rfl
private theorem sgPresHWotsChk   : regFilePreserved [] sgSymHWotsChk.res.st.regs = true := rfl
private theorem sgPresHWotsNext  : regFilePreserved [.x8] sgSymHWotsNext.res.st.regs = true := rfl
private theorem sgPresHWotsFail  : regFilePreserved [] sgSymHWotsFail.res.st.regs = true := rfl
private theorem sgPresCtrPrep    : regFilePreserved [.x5, .x6, .x7, .x28, .x29] sgSymCtrPrep.res.st.regs = true := rfl
private theorem sgPresCtrOr      : regFilePreserved [.x30] sgSymCtrOr.res.st.regs = true := rfl
private theorem sgPresCtrSh      : regFilePreserved [.x29] sgSymCtrSh.res.st.regs = true := rfl
private theorem sgPresHtCallP    : regFilePreserved [.x8, .x9, .x17, .x21] sgSymHtCallP.res.st.regs = true := rfl
private theorem sgPresHtPost0    : regFilePreserved [.x5, .x6, .x27] sgSymHtPost0.res.st.regs = true := rfl
private theorem sgPresHtPost1    : regFilePreserved [.x6] sgSymHtPost1.res.st.regs = true := rfl
private theorem sgPresHtPost2    : regFilePreserved [.x5, .x22, .x23, .x26] sgSymHtPost2.res.st.regs = true := rfl
private theorem sgPresOk         : regFilePreserved [.x5, .x10] sgSymOk.res.st.regs = true := rfl

private theorem sgMemNilHMsgChk    : sgSymHMsgChk.res.st.mem = [] := rfl
private theorem sgMemNilHMsgNext   : sgSymHMsgNext.res.st.mem = [] := rfl
private theorem sgMemNilFail       : sgSymFail.res.st.mem = [] := rfl
private theorem sgMemNilWctInit    : sgSymWctInit.res.st.mem = [] := rfl
private theorem sgMemNilWctBwcChk  : sgSymWctBwcChk.res.st.mem = [] := rfl
private theorem sgMemNilWctBwcArg  : sgSymWctBwcArg.res.st.mem = [] := rfl
private theorem sgMemNilWctCoord0  : sgSymWctCoord0.res.st.mem = [] := rfl
private theorem sgMemNilWctCoordSh : sgSymWctCoordSh.res.st.mem = [] := rfl
private theorem sgMemNilWctShape0  : sgSymWctShape0.res.st.mem = [] := rfl
private theorem sgMemNilWctShapeA  : sgSymWctShapeA.res.st.mem = [] := rfl
private theorem sgMemNilWctShapeB  : sgSymWctShapeB.res.st.mem = [] := rfl
private theorem sgMemNilWctCallP   : sgSymWctCallP.res.st.mem = [] := rfl
private theorem sgMemNilFrPost     : sgSymFrPost.res.st.mem = [] := rfl
private theorem sgMemNilHtH0       : sgSymHtH0.res.st.mem = [] := rfl
private theorem sgMemNilHtH1       : sgSymHtH1.res.st.mem = [] := rfl
private theorem sgMemNilHtV0       : sgSymHtV0.res.st.mem = [] := rfl
private theorem sgMemNilHtV1       : sgSymHtV1.res.st.mem = [] := rfl
private theorem sgMemNilHtV2       : sgSymHtV2.res.st.mem = [] := rfl
private theorem sgMemNilHWotsArg   : sgSymHWotsArg.res.st.mem = [] := rfl
private theorem sgMemNilHWotsChk   : sgSymHWotsChk.res.st.mem = [] := rfl
private theorem sgMemNilHWotsNext  : sgSymHWotsNext.res.st.mem = [] := rfl
private theorem sgMemNilHWotsFail  : sgSymHWotsFail.res.st.mem = [] := rfl
private theorem sgMemNilCtrPrep    : sgSymCtrPrep.res.st.mem = [] := rfl
private theorem sgMemNilCtrOr      : sgSymCtrOr.res.st.mem = [] := rfl
private theorem sgMemNilCtrSh      : sgSymCtrSh.res.st.mem = [] := rfl
private theorem sgMemNilHtCallP    : sgSymHtCallP.res.st.mem = [] := rfl
private theorem sgMemNilHtPost0    : sgSymHtPost0.res.st.mem = [] := rfl
private theorem sgMemNilHtPost1    : sgSymHtPost1.res.st.mem = [] := rfl
private theorem sgMemNilHtPost2    : sgSymHtPost2.res.st.mem = [] := rfl
private theorem sgMemNilOk         : sgSymOk.res.st.mem = [] := rfl

private theorem decode_jal_ch   : decodeInstruction 0x5bc000ef#32 = some (.base (.JAL .x1 0x5bc#21)) := rfl
private theorem decode_jal_bwc1 : decodeInstruction 0x390000ef#32 = some (.base (.JAL .x1 0x390#21)) := rfl
private theorem decode_jal_bwc2 : decodeInstruction 0x368000ef#32 = some (.base (.JAL .x1 0x368#21)) := rfl
private theorem decode_jal_wu   : decodeInstruction 0x378000ef#32 = some (.base (.JAL .x1 0x378#21)) := rfl
private theorem decode_jal_bt1  : decodeInstruction 0x584000ef#32 = some (.base (.JAL .x1 0x584#21)) := rfl
private theorem decode_jal_dw   : decodeInstruction 0x24c000ef#32 = some (.base (.JAL .x1 0x24c#21)) := rfl
private theorem decode_lbu_c0   : decodeInstruction 0x000e4f03#32 = some (.base (.LBU .x30 .x28 0#12)) := rfl
private theorem decode_sb_c0    : decodeInstruction 0x01ee0023#32 = some (.base (.SB .x28 .x30 0#12)) := rfl
private theorem decode_lbu_c1   : decodeInstruction 0x001e4f03#32 = some (.base (.LBU .x30 .x28 1#12)) := rfl
private theorem decode_sb_c1    : decodeInstruction 0x01ee00a3#32 = some (.base (.SB .x28 .x30 1#12)) := rfl
private theorem decode_lbu_c2   : decodeInstruction 0x002e4f03#32 = some (.base (.LBU .x30 .x28 2#12)) := rfl
private theorem decode_sb_c2    : decodeInstruction 0x01ee0123#32 = some (.base (.SB .x28 .x30 2#12)) := rfl
private theorem decode_lbu_c3   : decodeInstruction 0x003e4f03#32 = some (.base (.LBU .x30 .x28 3#12)) := rfl
private theorem decode_sb_c3    : decodeInstruction 0x01ee01a3#32 = some (.base (.SB .x28 .x30 3#12)) := rfl
private theorem decode_jal_bt2  : decodeInstruction 0x368000ef#32 = some (.base (.JAL .x1 0x368#21)) := rfl

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : signTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch signImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_signTop idx w hw s hpc

/-! ============================================================================
    SECTION 5: Halt / Failure Helper (`sign_fail`) & Phase 2 (`sign_hmsg_loop`)
    ============================================================================ -/

private theorem signFail_steps (s : MachineState) (hpc : s.pc = SG_PC_sign_fail) :
    ∃ t : MachineState,
      Steps signImage s 2 2 t ∧
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt signImage SG_PC_sign_fail sgBlkFail := by
    simpa [sgBlkFail, SG_PC_sign_fail] using
      CodeAt.sub codeAt_signTop 47 2 (by rw [signTopCode_len]; decide)
  have hst : Steps signImage s 2 2 _ := symRun_reloc sgSymFail sgIndepFail hsub s hpc trivial
  set t := sgSymFail.res.st.toState s (sgSymFail.res.pc.eval s + (SG_PC_sign_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 49) := by
    simp only [t, SymState.toState_pc, sgSymFail.res, E.eval]
    exact bv_reloc_pc0 SG_PC_sign_fail 8#64
  have hecall : signTopCode[49]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 49 _ hecall t htpc, decode_ecall]
  · simp [t, sgSymFail.res, RegFile.get, E.eval]
  · simp [t, sgSymFail.res, RegFile.get, E.eval]

private theorem signFail_simRun (s : MachineState) (hpc : s.pc = SG_PC_sign_fail) :
    SimRun signImage s (pure (none : Option (Bytes S_BYTES))) 2
      (fun t res c =>
        res = none ∧
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = 1#64 ∧
        c = ⟨2, 2, 0, 0⟩) := by
  obtain ⟨t, hst, hf, hx5, hx10⟩ := signFail_steps s hpc
  refine (SimRun.of_steps_val (none : Option (Bytes S_BYTES)) hst).conseq le_rfl ?_
  rintro u res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨rfl, hf, hx5, hx10, rfl⟩

/-- Symbolic-fuel lockstep simulation of `sign_hmsg_loop` (`idx 34..46`) against
    `searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr`. -/
private theorem signHMsg_loop (sStart : MachineState) (r : BitVec 128) (msg : Message) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = M_FTS →
      s.pc = SG_PC_sign_hmsg_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = BitVec.ofNat 64 M_FTS →
      s.getReg .x18 = ADDR_HBUF →
      HbufHMsgTail r msg s →
      LowMemEq sStart s →
      SimRun signImage s (searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr) (48 * fuel)
        (fun t res cost =>
          cost.steps ≤ 48 * fuel ∧
          cost.cycles ≤ 177 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrFts, (posBv, coords)) =>
              ∃ mAns : BitVec 256,
                ctrFts < M_FTS ∧
                posBv = mAns.extractLsb' 19 43 ∧
                (∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
                  (coords j).2.val = (extractRawCoord mAns j).2.val) ∧
                t.pc = SG_PC_sign_hmsg_ok ∧
                t.getReg .x2 = SP_INIT ∧
                t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
                LowMemEq sStart t ∧
                DigValid mAns t) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hmsg_loop sgBlkHMsgPre := by
    simpa [sgBlkHMsgPre, SG_PC_sign_hmsg_loop] using
      CodeAt.sub codeAt_signTop 34 8 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 44)) sgBlkHMsgChk :=
    CodeAt.sub codeAt_signTop 44 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 45)) sgBlkHMsgNext :=
    CodeAt.sub codeAt_signTop 45 2 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[42]? = some 0x00000073#32 := rfl
  have hjal_ch_code : signTopCode[43]? = some 0x5bc000ef#32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hsp hx8 hx9 hx18 htail hlow
    have hctr_lt : ctr < M_FTS := by omega
    have hctr_u32 : ctr < 2 ^ 32 := lt_trans hctr_lt (by unfold M_FTS; omega)
    -- 1. sgBlkHMsgPre (8 steps): write w0 to HBUF[0], setup hash args
    have hoblPre : sgSymHMsgPre.res.obligs s := by
      simp [Result.obligs, sgSymHMsgPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, ADDR_HBUF]; decide
    have hstPre : Steps signImage s 8 8 _ := symRun_reloc sgSymHMsgPre sgIndepHMsgPre hsubPre s hpc hoblPre
    set s1 := sgSymHMsgPre.res.st.toState s
      (sgSymHMsgPre.res.pc.eval s + (SG_PC_sign_hmsg_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHMsgPre s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 42) := by
      simp only [s1, SymState.toState_pc, sgSymHMsgPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hmsg_loop 0x20#64
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval, hx18,
        BitVec.add_zero, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, hx18]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_DIG := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, ADDR_DIG]
    have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
      rw [top_fetch_eq 42 _ hecall_code s1 hpc1, decode_ecall]
    have hvalid : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_DIG 1 hs1_x10 hs1_x11 hs1_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s1 = wireHMsg ctr r msg := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
      unfold wireHMsg
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
        simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx18, hx8, hsh32, show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = ADDR_HBUF by decide, ↓reduceIte]
        exact pack_wireHMsg_w0_nat ctr hctr_u32
      · rw [hmem1_ne _ (by decide)]; exact htail.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.2
    have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
    rw [searchLoop_succ]
    refine (SimRun.bind hPreHash
      (m₂ := 39 + 48 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × GoodDigest)) (c : ExecCost) =>
        c.steps ≤ 39 + 48 * fuel' ∧
        c.cycles ≤ 39 + 177 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrFts, posBv, coords) =>
            ∃ mAns : BitVec 256,
              ctrFts < M_FTS ∧
              posBv = mAns.extractLsb' 19 43 ∧
              (∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
                (coords j).2.val = (extractRawCoord mAns j).2.val) ∧
              t.pc = SG_PC_sign_hmsg_ok ∧
              t.getReg .x2 = SP_INIT ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
              LowMemEq sStart t ∧
              DigValid mAns t)
      (fun sHash mAns c1 ⟨cH, ⟨hsH, hcH⟩, _, _⟩ _ => by
      subst hsH
      have hpcH : (writeHash s1 mAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 43) := by
        rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
      have hwDig := writeHash_getMem_words s1 mAns
      rw [hs1_x12] at hwDig
      have hdigH : DigValid mAns (writeHash s1 mAns) := by
        intro k hk
        have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · simpa using hwDig.1
        · exact hwDig.2.1
        · exact hwDig.2.2.1
        · exact hwDig.2.2.2
      have hmemH_out : MemEqOutside [(0x1000, 0x1008), (0x1240, 0x1260)] s (writeHash s1 mAns) := by
        intro a ha
        have h0 := ha (0x1000, 0x1008) (by simp)
        have h1 := ha (0x1240, 0x1260) (by simp)
        rw [writeHash_getMem_ne s1 mAns a
          (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
          (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
          (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
          (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1),
          hmem1_ne a (by intro h; rw [h] at h0; simp [ADDR_HBUF] at h0)]
      have hlowH : LowMemEq sStart (writeHash s1 mAns) :=
        hlow.trans (LowMemEq.of_memEqOutside hmemH_out (fun rng hrng => by
          simp at hrng; rcases hrng with rfl | rfl <;> decide))
      have htailH : HbufHMsgTail r msg (writeHash s1 mAns) := by
        have hkeep : ∀ off : Word, off ∈ ([8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
            (writeHash s1 mAns).getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
          apply hmemH_out
          intro rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff hrng
          rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rcases hrng with rfl | rfl <;> simp [ADDR_HBUF])
        exact ⟨by rw [hkeep 8#64 (by simp)]; exact htail.1,
               by rw [hkeep 16#64 (by simp)]; exact htail.2.1,
               by rw [hkeep 24#64 (by simp)]; exact htail.2.2.1,
               by rw [hkeep 32#64 (by simp)]; exact htail.2.2.2.1,
               by rw [hkeep 40#64 (by simp)]; exact htail.2.2.2.2.1,
               by rw [hkeep 48#64 (by simp)]; exact htail.2.2.2.2.2.1,
               by rw [hkeep 56#64 (by simp)]; exact htail.2.2.2.2.2.2⟩
      -- 2. jal ra, check_hmsg (1 step) + checkHMsg_spec (kCh <= 31) + sgBlkHMsgChk (1 step)
      have hfJalCh : fetch signImage (writeHash s1 mAns) = some (.base (.JAL .x1 0x5bc#21)) := by
        rw [top_fetch_eq 43 _ hjal_ch_code _ hpcH, decode_jal_ch]
      have hstJalCh := Steps.of_jal_ra hfJalCh
      set s2 := ((writeHash s1 mAns).setReg .x1 ((writeHash s1 mAns).pc + 4#64)).setPC
        ((writeHash s1 mAns).pc + signExtend21 0x5bc#21)
      have hpc2 : s2.pc = SG_PC_check_hmsg := by
        change (writeHash s1 mAns).pc + signExtend21 0x5bc#21 = _; rw [hpcH]; decide
      have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
      have hdig2 : ∀ k < 4, s2.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = mAns.extractLsb' (64 * k) 64 := by
        intro k hk; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hdigH k hk
      obtain ⟨kCh, s3, hkCh, hstCh, hpc3, hch3, hregs3, hmem3⟩ :=
        checkHMsg_spec codeAt_checkHMsg_sign mAns s2 hpc2
          (by simpa using hdig2 0 (by decide)) (hdig2 1 (by decide))
          (hdig2 2 (by decide)) (hdig2 3 (by decide))
      have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
        rw [hpc3, hs2_ra]; decide
      have hstChk : Steps signImage s3 1 1 _ := symRun_reloc sgSymHMsgChk sgIndepHMsgChk hsubChk s3 hpc3' trivial
      set s4 := sgSymHMsgChk.res.st.toState s3
        (sgSymHMsgChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 44) - 0x1000#64))
      have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHMsgChk s3 _
      have hmem4 : ∀ a, s4.getMem a = (writeHash s1 mAns).getMem a := fun a => by
        rw [SymState.memEq_of_nil sgMemNilHMsgChk s3 _ a, hmem3 a]
        dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hStepChChk : Steps signImage (writeHash s1 mAns) (1 + kCh + 1) (1 + kCh + 1) s4 :=
        Steps.of_eq ((hstJalCh.trans hstCh).trans hstChk) (by omega) (by omega)
      have hs4_sp : s4.getReg .x2 = SP_INIT := by
        rw [hregs4 .x2 (by simp), hregs3 .x2 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs1 .x2 (by decide), hsp]
      have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by
        rw [hregs4 .x8 (by simp), hregs3 .x8 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs1 .x8 (by decide), hx8]
      have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 M_FTS := by
        rw [hregs4 .x9 (by simp), hregs3 .x9 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs1 .x9 (by decide), hx9]
      have hs4_18 : s4.getReg .x18 = ADDR_HBUF := by
        rw [hregs4 .x18 (by simp), hregs3 .x18 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs1 .x18 (by decide), hx18]
      cases hdm : decodeHMsg mAns with
      | some d =>
        have hs3_10 : s3.getReg .x10 = 1#64 := by rw [hch3, hdm]; rfl
        have hpc4 : s4.pc = SG_PC_sign_hmsg_ok := by
          simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10,
            show (1#64 != 0#64) = true by decide, ↓reduceIte]
          decide
        have hd_parts : d.1 = mAns.extractLsb' 19 43 ∧
            ∀ j : Fin 5, (d.2 j).1 = (extractRawCoord mAns j).1 ∧
              (d.2 j).2.val = (extractRawCoord mAns j).2.val := by
          unfold decodeHMsg at hdm
          split_ifs at hdm with hcond
          cases hdm; exact ⟨rfl, fun j => ⟨rfl, rfl⟩⟩
        refine (SimRun.of_steps_val (some (ctr, d)) hStepChChk).conseq (m₂ := 39 + 48 * fuel') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by dsimp; omega, by dsimp; omega, mAns, hctr_lt, hd_parts.1, hd_parts.2, hpc4,
          hs4_sp, hs4_8,
          fun a ha => (hmem4 a).trans (hlowH a ha),
          fun k hk => by rw [hmem4]; exact hdigH k hk⟩
      | none =>
        have hs3_10 : s3.getReg .x10 = 0#64 := by rw [hch3, hdm]; rfl
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
          simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10,
            show (0#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 44)) 4#64
        -- 3. sgBlkHMsgNext (2 steps)
        have hstNext : Steps signImage s4 2 2 _ := symRun_reloc sgSymHMsgNext sgIndepHMsgNext hsubNext s4 hpc4 trivial
        set s5 := sgSymHMsgNext.res.st.toState s4
          (sgSymHMsgNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
        have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHMsgNext s4 _
        have hmem5 : ∀ a, s5.getMem a = (writeHash s1 mAns).getMem a := fun a =>
          (SymState.memEq_of_nil sgMemNilHMsgNext s4 _ a).trans (hmem4 a)
        have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 M_FTS) = decide (ctr + 1 < M_FTS) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
          exact bv_ofNat_slt_small (by unfold M_FTS at hcf; omega) (by unfold M_FTS; omega)
        have hStepAll : Steps signImage (writeHash s1 mAns) (1 + kCh + 1 + 2) (1 + kCh + 1 + 2) s5 :=
          Steps.of_eq (hStepChChk.trans hstNext) (by omega) (by omega)
        cases fuel' with
        | zero =>
          have hge : ¬ (ctr + 1 < M_FTS) := by omega
          have hpc5 : s5.pc = SG_PC_sign_fail := by
            simp only [s5, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_9, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          rw [searchLoop_zero]
          refine (SimRun.of_steps_val none hStepAll).conseq (m₂ := 39 + 48 * 0) (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨by dsimp; omega, by dsimp; omega, hpc5⟩
        | succ fuel'' =>
          have hlt : ctr + 1 < M_FTS := by omega
          have hpc5 : s5.pc = SG_PC_sign_hmsg_loop := by
            simp only [s5, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_9, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
            (by rw [hregs5 .x2 (by decide), hs4_sp])
            (by simp only [s5, SymState.toState_getReg, sgSymHMsgNext.res, RegFile.get, E.eval, BinOp.eval,
                  hs4_8, bv_ofNat_add])
            (by rw [hregs5 .x9 (by decide), hs4_9])
            (by rw [hregs5 .x18 (by decide), hs4_18])
            ⟨by rw [hmem5]; exact htailH.1,
             by rw [hmem5]; exact htailH.2.1,
             by rw [hmem5]; exact htailH.2.2.1,
             by rw [hmem5]; exact htailH.2.2.2.1,
             by rw [hmem5]; exact htailH.2.2.2.2.1,
             by rw [hmem5]; exact htailH.2.2.2.2.2.1,
             by rw [hmem5]; exact htailH.2.2.2.2.2.2⟩
            (fun a ha => (hmem5 a).trans (hlowH a ha))
          refine (SimRun.steps_then hStepAll hrec).conseq (m₂ := 39 + 48 * (fuel'' + 1)) (by omega) ?_
          rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
          exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
      (m₂ := 48 * (fuel' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ============================================================================
    SECTION 6: Phase 3 — 2-Shape WCT-Forest Loop (`sign_wct_loop`)
    ============================================================================ -/

private def WCT_ITER_STEPS  : Nat := 2500000
private def WCT_ITER_CYCLES : Nat := 15600000

private theorem btMem_aligned :
    ∀ rng ∈ ((0x0060, 0x0E50) :: (SP_INIT.toNat - 64, SP_INIT.toNat) :: btScratchMem),
      rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide)

private theorem wct_step_bound {kBwc kSh kSp kWu rem' : Nat}
    (h0 : kBwc ≤ 50000) (h1 : kSh ≤ 1) (h2 : kSp ≤ 8) (h3 : kWu ≤ 420) :
    kBwc + 8 + kSh + 4 + kSp + 1 + kWu + 5 + 1 + (52 + subtreeMaxSteps true WCT_HC) + (13 + WCT_ITER_STEPS * rem') ≤
      WCT_ITER_STEPS * (rem' + 1) := by
  have hsub : subtreeMaxSteps true WCT_HC = 2426740 := rfl
  rw [hsub]; simp only [WCT_ITER_STEPS]; omega

private theorem wct_cost_steps_bound {kBwc kSh kSp kWu rem' cBs c2s : Nat}
    (h0 : kBwc ≤ 50000) (h1 : kSh ≤ 1) (h2 : kSp ≤ 8) (h3 : kWu ≤ 420)
    (hB : cBs ≤ 52 + subtreeMaxSteps true WCT_HC) (h2s : c2s ≤ 13 + WCT_ITER_STEPS * rem') :
    kBwc + 8 + kSh + 4 + kSp + 1 + kWu + 5 + 1 + cBs + c2s ≤ WCT_ITER_STEPS * (rem' + 1) := by
  have hsub : subtreeMaxSteps true WCT_HC = 2426740 := rfl
  rw [hsub] at hB
  simp only [WCT_ITER_STEPS] at h2s ⊢; omega

private theorem wct_cost_cycles_bound {kBwc kSh kSp kWu rem' cBc c2c : Nat}
    (h0 : kBwc ≤ 50000) (h1 : kSh ≤ 1) (h2 : kSp ≤ 8) (h3 : kWu ≤ 420)
    (hB : cBc ≤ 52 + subtreeMaxCycles true WCT_HC) (h2c : c2c ≤ 13 + WCT_ITER_CYCLES * rem') :
    kBwc + 8 + kSh + 4 + kSp + 1 + kWu + 5 + 1 + cBc + c2c ≤ WCT_ITER_CYCLES * (rem' + 1) := by
  have hsub : subtreeMaxCycles true WCT_HC = 15503080 := rfl
  rw [hsub] at hB
  simp only [WCT_ITER_CYCLES] at h2c ⊢; omega

private theorem signWct_loop (skSeed r : BitVec 128) (ctrFts : Nat) (mAns : BitVec 256) (pos : Nat)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
      (coords j).2.val = (extractRawCoord mAns j).2.val)
    (_hpos : pos < 2 ^ 43) :
    ∀ (rem j : Nat) (roots sigNodes : List Node) (wctAuthHi wctChainHi : List Bool) (s : MachineState),
      1 ≤ rem → j + rem = WCT_K → (hlen_r : roots.length = j) →
      s.pc = SG_PC_sign_wct_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (wctSigBase j) →
      s.getReg .x22 = BitVec.ofNat 64 j →
      s.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) →
      s.getReg .x26 = BitVec.ofNat 64 pos →
      s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) →
      SigPrefixInv skSeed r ctrFts (wctSigBase j) j 0 sigNodes wctAuthHi [] wctChainHi [] s →
      CtrHtTailInv 0 [] s →
      DigValid mAns s →
      (j ≠ 2 → WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s) →
      (∀ k (hk : k < j),
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) =
          nodeLo0 (roots.reverse[k]'(by rw [List.length_reverse, hlen_r]; exact hk)) ∧
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) =
          nodeLo1 (roots.reverse[k]'(by rw [List.length_reverse, hlen_r]; exact hk))) →
      SimRun signImage s (signWctLoop skSeed pos coords rem roots sigNodes wctAuthHi wctChainHi)
        (WCT_ITER_STEPS * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 121) ∧
          t.getReg .x2 = SP_INIT ∧
          t.getReg .x21 = BitVec.ofNat 64 (htSigBase 0) ∧
          t.getReg .x23 = BitVec.ofNat 64 (htChainHiBase 0) ∧
          t.getReg .x26 = BitVec.ofNat 64 pos ∧
          t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          res.1.length = WCT_K ∧
          SigPrefixInv skSeed r ctrFts (htSigBase 0) WCT_K 0 res.2.1 res.2.2.1 [] res.2.2.2 [] t ∧
          CtrHtTailInv 0 [] t ∧
          (∀ k (hk : k < res.1.length),
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (res.1[k]'hk) ∧
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (res.1[k]'hk)) ∧
          cost.steps ≤ WCT_ITER_STEPS * rem ∧
          cost.cycles ≤ WCT_ITER_CYCLES * rem) := by
  have hsubBwcChk : CodeAt signImage SG_PC_sign_wct_loop sgBlkWctBwcChk := by
    simpa [sgBlkWctBwcChk, SG_PC_sign_wct_loop] using
      CodeAt.sub codeAt_signTop 67 2 (by rw [signTopCode_len]; decide)
  have hsubBwcArg : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 69)) sgBlkWctBwcArg :=
    CodeAt.sub codeAt_signTop 69 3 (by rw [signTopCode_len]; decide)
  have hsubC0 : CodeAt signImage SG_PC_sw_no_bwc2 sgBlkWctCoord0 := by
    simpa [sgBlkWctCoord0, SG_PC_sw_no_bwc2] using
      CodeAt.sub codeAt_signTop 73 8 (by rw [signTopCode_len]; decide)
  have hsubCSh : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 81)) sgBlkWctCoordSh :=
    CodeAt.sub codeAt_signTop 81 1 (by rw [signTopCode_len]; decide)
  have hsubSp0 : CodeAt signImage SG_PC_sw_no_sh sgBlkWctShape0 := by
    simpa [sgBlkWctShape0, SG_PC_sw_no_sh] using
      CodeAt.sub codeAt_signTop 82 4 (by rw [signTopCode_len]; decide)
  have hsubSpA : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 86)) sgBlkWctShapeA :=
    CodeAt.sub codeAt_signTop 86 8 (by rw [signTopCode_len]; decide)
  have hsubSpB : CodeAt signImage SG_PC_sw_shape_b sgBlkWctShapeB := by
    simpa [sgBlkWctShapeB, SG_PC_sw_shape_b] using
      CodeAt.sub codeAt_signTop 94 7 (by rw [signTopCode_len]; decide)
  have hsubCP : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 102)) sgBlkWctCallP :=
    CodeAt.sub codeAt_signTop 102 5 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 108)) sgBlkWctPost :=
    CodeAt.sub codeAt_signTop 108 13 (by rw [signTopCode_len]; decide)
  have hjal_bwc2_code : signTopCode[72]? = some 0x368000ef#32 := rfl
  have hjal_wu_code   : signTopCode[101]? = some 0x378000ef#32 := rfl
  have hjal_bt_code   : signTopCode[107]? = some 0x584000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro j roots sigNodes wctAuthHi wctChainHi s _ hjrem hlen hpc hsp hs21 hs22 hs23 hs26 hs27
      hsig hctr hdig hcnt hfroot
    have hjlt : j < WCT_K := by unfold WCT_K at *; omega
    have hj_eq : WCT_K - (rem' + 1) = j := by omega
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have hsh9 : (9#64 : Word).toNat % 64 = 9 := rfl
    have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
    -- 0. Optional Shape-B table rebuild at j = 2 (idx 67..72 -> 73 = SG_PC_sw_no_bwc2)
    have hStepBwc : ∃ (kBwc : Nat) (s0 : MachineState),
        kBwc ≤ 50000 ∧
        Steps signImage s kBwc kBwc s0 ∧
        s0.pc = SG_PC_sw_no_bwc2 ∧
        WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s0 ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s s0 ∧
        MemEqOutside buildWctCntMem s s0 := by
      have hstChk : Steps signImage s 2 2 _ := symRun_reloc sgSymWctBwcChk sgIndepWctBwcChk hsubBwcChk s hpc trivial
      set sa := sgSymWctBwcChk.res.st.toState s
        (sgSymWctBwcChk.res.pc.eval s + (SG_PC_sign_wct_loop - 0x1000#64))
      have hregsA : RegsPreserved [.x5] s sa := SymState.regsPreserved sgPresWctBwcChk s _
      have hmemA : ∀ a, sa.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilWctBwcChk s _
      have hne2_eq : (BitVec.ofNat 64 j != 2#64) = decide (j ≠ 2) := by
        cases h2 : decide (j = 2) with
        | true =>
          have hj2 : j = 2 := of_decide_eq_true h2
          subst hj2; decide
        | false =>
          have hjne : j ≠ 2 := of_decide_eq_false h2
          have hne_bv : BitVec.ofNat 64 j ≠ 2#64 := fun heq => by
            have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this
            exact hjne this
          simp [hne_bv, hjne]
      by_cases hj2 : j = 2
      · have hpca : sa.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 69) := by
          simp only [sa, SymState.toState_pc, sgSymWctBwcChk.res, E.eval, CmpOp.eval, hs22, hj2]
          exact bv_reloc_pc0 SG_PC_sign_wct_loop 8#64
        have hstArg : Steps signImage sa 3 3 _ := symRun_reloc sgSymWctBwcArg sgIndepWctBwcArg hsubBwcArg sa hpca trivial
        set sb := sgSymWctBwcArg.res.st.toState sa
          (sgSymWctBwcArg.res.pc.eval sa + (0x1000#64 + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
        have hregsB : RegsPreserved [.x10, .x11, .x12] sa sb := SymState.regsPreserved sgPresWctBwcArg sa _
        have hmemB : ∀ a, sb.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil sgMemNilWctBwcArg sa _ a).trans (hmemA a)
        have hpcb : sb.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 72) := by
          simp only [sb, SymState.toState_pc, sgSymWctBwcArg.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 69)) 0xc#64
        have hfJal : fetch signImage sb = some (.base (.JAL .x1 0x368#21)) := by
          rw [top_fetch_eq 72 _ hjal_bwc2_code sb hpcb, decode_jal_bwc2]
        have hstJal := Steps.of_jal_ra hfJal
        set sc := (sb.setReg .x1 (sb.pc + 4#64)).setPC (sb.pc + signExtend21 0x368#21)
        have hpcc : sc.pc = SG_PC_build_wct_cnt := by
          change sb.pc + signExtend21 0x368#21 = _; rw [hpcb]; decide
        have hsc_ra : sc.getReg .x1 = SG_PC_sw_no_bwc2 := by
          dsimp only [sc]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcb]; decide
        obtain ⟨kb, s0, hkb, hstB, hpc0, hcnt0, hregs0, hmem0⟩ :=
          buildWctCnt_spec codeAt_buildWctCnt_sign WCT_WC_B WCT_LC_B WCT_VC_B
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun m hm sum hs => dpBounded_wctB_lt hm hs) sc hpcc
            (by dsimp only [sc]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [sb, sgSymWctBwcArg.res, RegFile.get, E.eval, WCT_LC_B])
            (by dsimp only [sc]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [sb, sgSymWctBwcArg.res, RegFile.get, E.eval, WCT_VC_B])
            (by dsimp only [sc]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [sb, sgSymWctBwcArg.res, RegFile.get, E.eval, WCT_WC_B])
        have hregs_s_sb : RegsPreserved [.x5, .x10, .x11, .x12] s sb :=
          hregsA.trans hregsB (by decide) (by decide)
        have hregs_sb_sc : RegsPreserved [.x1] sb sc :=
          (setReg_regsPreserved (by decide) sb _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hregs_s_sc : RegsPreserved [.x1, .x5, .x10, .x11, .x12] s sc :=
          hregs_s_sb.trans hregs_sb_sc (by decide) (by decide)
        refine ⟨2 + 3 + 1 + kb, s0, by simp [WCT_WC_B, WCT_LC_B, WCT_VC_B] at hkb; omega,
          Steps.of_eq (((hstChk.trans hstArg).trans hstJal).trans hstB) (by omega) (by omega),
          by rw [hpc0, hsc_ra]; decide,
          by subst hj2; simpa [wctWc, wctLc, wctVc] using hcnt0,
          hregs_s_sc.trans hregs0 (by decide) (by decide),
          fun a ha => by rw [hmem0 a ha]; dsimp only [sc]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemB a]⟩
      · have hne_bv : (BitVec.ofNat 64 j != 2#64) = true := by rw [hne2_eq]; exact decide_eq_true hj2
        have hpca : sa.pc = SG_PC_sw_no_bwc2 := by
          simp only [sa, SymState.toState_pc, sgSymWctBwcChk.res, E.eval, CmpOp.eval, hs22, hne_bv, ↓reduceIte]
          decide
        exact ⟨2, sa, by omega, hstChk, hpca,
          fun m hm sum hs => by unfold MachineState.getHalfword; rw [hmemA]; exact hcnt hj2 m hm sum hs,
          hregsA.mono (by decide), fun a _ => hmemA a⟩
    obtain ⟨kBwc, s0, hkBwc, hstBwc, hpc0, hcnt0, hregs0, hmem0⟩ := hStepBwc
    have hs0_22 : s0.getReg .x22 = BitVec.ofNat 64 j := by rw [hregs0 .x22 (by decide), hs22]
    have hdig0 : DigValid mAns s0 :=
      hdig.of_memEqOutside hmem0 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; omega)
    -- 1. Extract word from DIG[1 + j/2] (sgBlkWctCoord0 + optional sgBlkWctCoordSh)
    have hdigAddr : 0x1248#64 + ((BitVec.ofNat 64 j >>> 1) <<< 3) =
        ADDR_DIG + BitVec.ofNat 64 (8 * (1 + j / 2)) := by
      rw [bv_ofNat_shr_small (by unfold WCT_K at hjlt; omega), bv_ofNat_shl,
          show (0x1248#64 : Word) = BitVec.ofNat 64 0x1248 by rfl,
          show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_add]
      congr 1; omega
    have hoblC0 : sgSymWctCoord0.res.obligs s0 := by
      simp only [Result.obligs, sgSymWctCoord0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hs0_22, hsh1, hsh3]
      rw [show (BitVec.ofNat 64 j >>> 1 <<< 3) + 0x1248#64 = 0x1248#64 + (BitVec.ofNat 64 j >>> 1 <<< 3) by
            rw [BitVec.add_comm], hdigAddr]
      rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
        (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
    have hstC0 : Steps signImage s0 8 8 _ := symRun_reloc sgSymWctCoord0 sgIndepWctCoord0 hsubC0 s0 hpc0 hoblC0
    set s1 := sgSymWctCoord0.res.st.toState s0 (sgSymWctCoord0.res.pc.eval s0 + (SG_PC_sw_no_bwc2 - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7] s0 s1 := SymState.regsPreserved sgPresWctCoord0 s0 _
    have hmem1 : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil sgMemNilWctCoord0 s0 _
    have hs1_x7 : s1.getReg .x7 = mAns.extractLsb' (64 * (1 + j / 2)) 64 := by
      simp only [s1, SymState.toState_getReg, sgSymWctCoord0.res, RegFile.get, E.eval, BinOp.eval,
        hs0_22, hsh1, hsh3]
      rw [show (BitVec.ofNat 64 j >>> 1 <<< 3) + 0x1248#64 = 0x1248#64 + (BitVec.ofNat 64 j >>> 1 <<< 3) by
            rw [BitVec.add_comm], hdigAddr]
      exact hdig0 (1 + j / 2) (by unfold WCT_K at hjlt; omega)
    have hand1 : (BitVec.ofNat 64 j &&& 1#64) = BitVec.ofNat 64 (j % 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
          show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          bv_ofNat_toNat_small (by omega)]
    have hStepCoordMid : ∃ (kSh : Nat) (s2 : MachineState),
        kSh ≤ 1 ∧
        Steps signImage s1 kSh kSh s2 ∧
        s2.pc = SG_PC_sw_no_sh ∧
        s2.getReg .x7 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
                         else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) ∧
        RegsPreserved [.x7] s1 s2 ∧
        (∀ a, s2.getMem a = s0.getMem a) := by
      by_cases hmod : j % 2 = 0
      · have hpc1 : s1.pc = SG_PC_sw_no_sh := by
          simp only [s1, SymState.toState_pc, sgSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
            hs0_22, hand1, hmod, beq_self_eq_true, ↓reduceIte]
          decide
        exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [hmod, hs1_x7], RegsPreserved.refl _ _, hmem1⟩
      · have hmod1 : j % 2 = 1 := by omega
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 81) := by
          simp only [s1, SymState.toState_pc, sgSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
            hs0_22, hand1, hmod1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sw_no_bwc2 0x20#64
        have hstSh : Steps signImage s1 1 1 _ := symRun_reloc sgSymWctCoordSh sgIndepWctCoordSh hsubCSh s1 hpc1 trivial
        set s2 := sgSymWctCoordSh.res.st.toState s1
          (sgSymWctCoordSh.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstSh, ?_, ?_, SymState.regsPreserved sgPresWctCoordSh s1 _,
          fun a => (SymState.memEq_of_nil sgMemNilWctCoordSh s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, sgSymWctCoordSh.res, E.eval]
          decide
        · simp only [s2, SymState.toState_getReg, sgSymWctCoordSh.res, RegFile.get, E.eval, BinOp.eval,
            hs1_x7, hsh32, hmod, ↓reduceIte]
    obtain ⟨kSh, s2, hkSh, hstSh, hpc2, hs2_x7, hregs2, hmem2⟩ := hStepCoordMid
    -- 2. sgBlkWctShape0 (4 steps) + Shape A (8 steps) or Shape B (7 steps) -> SG_PC_sw_unrank (idx 101)
    let jFin : Fin 5 := ⟨j, hjlt⟩
    set coord := coords jFin
    have hcoord_ext := wct_coord_extract mAns jFin
    dsimp only at hcoord_ext
    have hstSp0 : Steps signImage s2 4 4 _ := symRun_reloc sgSymWctShape0 sgIndepWctShape0 hsubSp0 s2 hpc2 trivial
    set s2a := sgSymWctShape0.res.st.toState s2 (sgSymWctShape0.res.pc.eval s2 + (SG_PC_sw_no_sh - 0x1000#64))
    have hregs2a : RegsPreserved [.x5, .x10, .x20] s2 s2a := SymState.regsPreserved sgPresWctShape0 s2 _
    have hmem2a : ∀ a, s2a.getMem a = s0.getMem a := fun a =>
      (SymState.memEq_of_nil sgMemNilWctShape0 s2 _ a).trans (hmem2 a)
    have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 j := by
      rw [hregs2 .x22 (by decide), hregs1 .x22 (by decide), hs0_22]
    have hs2a_s4 : s2a.getReg .x20 = BitVec.ofNat 64 coord.1.val := by
      simp only [s2a, SymState.toState_getReg, sgSymWctShape0.res, RegFile.get, E.eval, BinOp.eval, hs2_x7]
      rw [(hcoords jFin).1]; exact hcoord_ext.1
    have hs2a_a0 : s2a.getReg .x10 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
        else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) >>> 9 := by
      simp only [s2a, SymState.toState_getReg, sgSymWctShape0.res, RegFile.get, E.eval, BinOp.eval, hs2_x7, hsh9]
    have hslt2 : BitVec.slt (BitVec.ofNat 64 j) 2#64 = decide (j < 2) := by
      rw [show (2#64 : Word) = BitVec.ofNat 64 2 by rfl]
      exact bv_ofNat_slt_small (by unfold WCT_K at hjlt; omega) (by decide)
    have hStepShape : ∃ (kSp : Nat) (s3 : MachineState),
        kSp ≤ 8 ∧
        Steps signImage s2a kSp kSp s3 ∧
        s3.pc = SG_PC_sw_unrank ∧
        s3.getReg .x10 = BitVec.ofNat 64 coord.2.val ∧
        s3.getReg .x11 = BitVec.ofNat 64 (wctLc j - 1) ∧
        s3.getReg .x12 = BitVec.ofNat 64 (wctVc j) ∧
        s3.getReg .x24 = BitVec.ofNat 64 (wctLc j + WCT_HC) ∧
        s3.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) ∧
        RegsPreserved [.x10, .x11, .x12, .x24, .x25, .x28] s2a s3 ∧
        (∀ a, s3.getMem a = s0.getMem a) := by
      by_cases hj2 : j < 2
      · have hpc2a : s2a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 86) := by
          simp only [s2a, SymState.toState_pc, sgSymWctShape0.res, E.eval, CmpOp.eval, hs2_22, hslt2,
            hj2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sw_no_sh 0x10#64
        have hstA : Steps signImage s2a 8 8 _ := symRun_reloc sgSymWctShapeA sgIndepWctShapeA hsubSpA s2a hpc2a trivial
        set s3 := sgSymWctShapeA.res.st.toState s2a
          (sgSymWctShapeA.res.pc.eval s2a + (0x1000#64 + BitVec.ofNat 64 (4 * 86) - 0x1000#64))
        refine ⟨8, s3, le_rfl, hstA, ?_, ?_, ?_, ?_, ?_, ?_,
          SymState.regsPreserved sgPresWctShapeA s2a _,
          fun a => (SymState.memEq_of_nil sgMemNilWctShapeA s2a _ a).trans (hmem2a a)⟩
        · simp only [s3, SymState.toState_pc, sgSymWctShapeA.res, E.eval]; decide
        · simp only [s3, SymState.toState_getReg, sgSymWctShapeA.res, RegFile.get, E.eval, BinOp.eval, hs2a_a0]
          have hc2 := hcoord_ext.2
          simp only [jFin, hj2, ↓reduceIte] at hc2
          rw [(hcoords jFin).2]; exact hc2
        · simp [s3, sgSymWctShapeA.res, RegFile.get, E.eval, wctLc, WCT_LC_A, hj2]
        · simp [s3, sgSymWctShapeA.res, RegFile.get, E.eval, wctVc, WCT_VC_A, hj2]
        · simp [s3, sgSymWctShapeA.res, RegFile.get, E.eval, wctLc, WCT_LC_A, WCT_HC, hj2]
        · simp [s3, sgSymWctShapeA.res, RegFile.get, E.eval, wctHiCap, WCT_HI_CAP_A, hj2]
      · have hpc2a : s2a.pc = SG_PC_sw_shape_b := by
          simp only [s2a, SymState.toState_pc, sgSymWctShape0.res, E.eval, CmpOp.eval, hs2_22, hslt2,
            hj2, decide_false, Bool.not_false, ↓reduceIte]
          decide
        have hstB : Steps signImage s2a 7 7 _ := symRun_reloc sgSymWctShapeB sgIndepWctShapeB hsubSpB s2a hpc2a trivial
        set s3 := sgSymWctShapeB.res.st.toState s2a
          (sgSymWctShapeB.res.pc.eval s2a + (SG_PC_sw_shape_b - 0x1000#64))
        refine ⟨7, s3, by omega, hstB, ?_, ?_, ?_, ?_, ?_, ?_,
          SymState.regsPreserved sgPresWctShapeB s2a _,
          fun a => (SymState.memEq_of_nil sgMemNilWctShapeB s2a _ a).trans (hmem2a a)⟩
        · simp only [s3, SymState.toState_pc, sgSymWctShapeB.res, E.eval]; decide
        · simp only [s3, SymState.toState_getReg, sgSymWctShapeB.res, RegFile.get, E.eval, BinOp.eval, hs2a_a0]
          have hc2 := hcoord_ext.2
          simp only [jFin, hj2, ↓reduceIte] at hc2
          rw [(hcoords jFin).2]; exact hc2
        · simp [s3, sgSymWctShapeB.res, RegFile.get, E.eval, wctLc, WCT_LC_B, hj2]
        · simp [s3, sgSymWctShapeB.res, RegFile.get, E.eval, wctVc, WCT_VC_B, hj2]
        · simp [s3, sgSymWctShapeB.res, RegFile.get, E.eval, wctLc, WCT_LC_B, WCT_HC, hj2]
        · simp [s3, sgSymWctShapeB.res, RegFile.get, E.eval, wctHiCap, WCT_HI_CAP_B, hj2]
    obtain ⟨kSp, s3, hkSp, hstSp, hpc3, hs3_a0, hs3_a1, hs3_a2, hs3_24, hs3_25, hregs3, hmem3⟩ := hStepShape
    -- 3. jal ra, wct_unrank (1 step) + wctUnrank_spec
    have hpc3_idx : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 101) := by rw [hpc3]; decide
    have hfJalWu : fetch signImage s3 = some (.base (.JAL .x1 0x378#21)) := by
      rw [top_fetch_eq 101 _ hjal_wu_code s3 hpc3_idx, decode_jal_wu]
    have hstJalWu := Steps.of_jal_ra hfJalWu
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x378#21)
    have hpc4 : s4.pc = SG_PC_wct_unrank := by
      change s3.pc + signExtend21 0x378#21 = _; rw [hpc3_idx]; decide
    have hs4_ra : s4.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 102) := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3_idx]; decide
    have hcnt4 : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s4 := fun m hm sum hs => by
      unfold MachineState.getHalfword; dsimp only [s4]
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]; exact hcnt0 m hm sum hs
    obtain ⟨kWu, s5, hkWu, hstWu, hpc5, _, hdig5, hregs5, hmem5⟩ :=
      wctUnrank_spec codeAt_wctUnrank_sign j coord.2 s4 hpc4
        (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a0])
        (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a1])
        (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a2])
        hcnt4
    have hpc5' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 102) := by
      rw [hpc5, hs4_ra]; decide
    -- 4. sgBlkWctCallP (5 steps) + jal ra, build_tree (1 step)
    have hstCP : Steps signImage s5 5 5 _ := symRun_reloc sgSymWctCallP sgIndepWctCallP hsubCP s5 hpc5' trivial
    set s6 := sgSymWctCallP.res.st.toState s5
      (sgSymWctCallP.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 102) - 0x1000#64))
    have hregs6 : RegsPreserved [.x8, .x9, .x17, .x18, .x19] s5 s6 := SymState.regsPreserved sgPresWctCallP s5 _
    have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilWctCallP s5 _
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 107) := by
      simp only [s6, SymState.toState_pc, sgSymWctCallP.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 102)) 0x14#64
    have hfJalBt : fetch signImage s6 = some (.base (.JAL .x1 0x584#21)) := by
      rw [top_fetch_eq 107 _ hjal_bt_code s6 hpc6, decode_jal_bt1]
    have hstJalBt := Steps.of_jal_ra hfJalBt
    set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x584#21)
    have hpc7 : s7.pc = SG_PC_build_tree := by
      change s6.pc + signExtend21 0x584#21 = _; rw [hpc6]; decide
    have hs7_ra : s7.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 108) := by
      dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
    -- Preserved regs & memory from s to s7
    have hregs_s0_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x24, .x25, .x28] s0 s4 := by
      have h12 : RegsPreserved [.x5, .x6, .x7] s0 s2 := hregs1.trans hregs2 (by decide) (by decide)
      have h12a : RegsPreserved [.x5, .x6, .x7, .x10, .x20] s0 s2a := h12.trans hregs2a (by decide) (by decide)
      have h13 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x20, .x24, .x25, .x28] s0 s3 :=
        h12a.trans hregs3 (by decide) (by decide)
      have h4 : RegsPreserved [.x1] s3 s4 :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact h13.trans h4 (by decide) (by decide)
    have hregs_s_s4 : RegsPreserved
        [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x20, .x24, .x25, .x28, .x29, .x30, .x31] s s4 :=
      hregs0.trans hregs_s0_s4 (by decide) (by decide)
    have hregs_s_s5 : RegsPreserved
        [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x20, .x24, .x25, .x28, .x29, .x30, .x31] s s5 :=
      hregs_s_s4.trans hregs5 (by decide) (by decide)
    have hregs_s5_s7 : RegsPreserved [.x1, .x8, .x9, .x17, .x18, .x19] s5 s7 := by
      have h67 : RegsPreserved [.x1] s6 s7 :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs6.trans h67 (by decide) (by decide)
    have hregs_s_s7 : RegsPreserved
        [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x17, .x18, .x19, .x20, .x24, .x25, .x28, .x29, .x30, .x31] s s7 :=
      hregs_s_s5.trans hregs_s5_s7 (by decide) (by decide)
    have hmem_s0_s7 : MemEqOutside wctUnrankMem s0 s7 := fun a ha => by
      dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a, hmem5 a ha]
      dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
    have hmem_s_s7 : MemEqOutside [(0x1300, 0x1308), (0x1400, 0x1680)] s s7 := fun a ha => by
      rw [hmem_s0_s7 a (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; exact ha (0x1300, 0x1308) (by simp)),
          hmem0 a (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; exact ha (0x1400, 0x1680) (by simp))]
    have hlow7 : LowMemEq s s7 :=
      LowMemEq.of_memEqOutside hmem_s_s7 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl <;> decide)
    have hsig7 : SigPrefixInv skSeed r ctrFts (wctSigBase j) j 0 sigNodes wctAuthHi [] wctChainHi [] s7 :=
      hsig.of_lowMemEq hlow7 (by have := wctSigBase_bound j hjlt; omega) (by omega) (by decide)
    have hctr7 : CtrHtTailInv 0 [] s7 := hctr.of_lowMemEq hlow7 (by decide)
    have hdig7 : DigValid mAns s7 :=
      hdig.of_memEqOutside hmem_s_s7 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl <;> omega)
    have hcnt7 : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s7 :=
      wctCntValid_of_memEqOutside (by unfold wctLc WCT_LC_A WCT_LC_B; split_ifs <;> omega)
        (by unfold wctVc WCT_VC_A WCT_VC_B; split_ifs <;> omega) hcnt0 hmem_s0_s7
        (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; decide)
        (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; omega)
    have hPreSteps : Steps signImage s (kBwc + 8 + kSh + 4 + kSp + 1 + kWu + 5 + 1)
        (kBwc + 8 + kSh + 4 + kSp + 1 + kWu + 5 + 1) s7 :=
      Steps.of_eq ((((((((hstBwc.trans hstC0).trans hstSh).trans hstSp0).trans hstSp).trans
        hstJalWu).trans hstWu).trans hstCP).trans hstJalBt) (by omega) (by omega)
    -- 5. Call buildTree_spec!
    set vf := wctUnrankFun j coord.2
    have hodd_le : oddPrefix vf (wctLc j) ≤ wctHiCap j := wctUnrankFun_odd_le j coord.2
    have hhi_le : wctChainHiBase j + oddPrefix vf (treeL true j) ≤ HI_BITS := by
      have hcb_le : wctChainHiBase j + wctHiCap j ≤ 58 := by
        rw [wctChainHiBase_step j hjlt]; exact wctChainHiBase_le58 (j + 1) (by unfold WCT_K at hjlt ⊢; omega)
      simp only [treeL, ite_true, HI_BITS]; omega
    have hbt := buildTree_spec buildTreeLayout_sign true skSeed j pos WCT_HC (wctSigBase j) (wctChainHiBase j)
      (some coord.1.val) (some vf) (by unfold WCT_K at hjlt; omega) (by decide) s7 hpc7
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_lo)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_hi)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_al)
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval])
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x22 (by decide), hs22])
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x26 (by decide), hs26])
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval, WCT_HC])
      (by rw [hregs_s_s7 .x21 (by decide), hs21])
      hsig7.hsk0 hsig7.hsk1
      ⟨coord.1.isLt,
       by rw [hregs_s5_s7 .x20 (by decide), hregs5 .x20 (by decide)]
          dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs3 .x20 (by decide), hs2a_s4],
       fun ci hci => by
         simp only [treeL, treeMaxStep, ite_true] at hci ⊢
         have := wctUnrankFun_lt j coord.2 hci
         dsimp only [vf]; omega,
       fun ci hci => by
         simp only [treeL, ite_true] at hci
         have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
           unfold MachineState.getByte; dsimp only [s7]
           rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
         rw [hgb, hdig5 ci hci],
       by simp only [treeL, ite_true]; exact wctSigBase_bound j hjlt,
       wctChainHiBase_ge40 j,
       hhi_le,
       by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x23 (by decide), hs23],
       hsig7.wct_subtreeHiZero hjlt hodd_le⟩
    -- 6. Rewrite signWctLoop and bind buildTree_spec with post-block + recursion
    rw [signWctLoop_succ skSeed pos coords rem' roots sigNodes wctAuthHi wctChainHi j hj_eq hjlt]
    have hBtRun := SimRun.steps_then hPreSteps hbt
    refine (SimRun.bind hBtRun
      (m₂ := 13 + WCT_ITER_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node × List Bool × List Bool) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 121) ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x21 = BitVec.ofNat 64 (htSigBase 0) ∧
        t.getReg .x23 = BitVec.ofNat 64 (htChainHiBase 0) ∧
        t.getReg .x26 = BitVec.ofNat 64 pos ∧
        t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        res.1.length = WCT_K ∧
        SigPrefixInv skSeed r ctrFts (htSigBase 0) WCT_K 0 res.2.1 res.2.2.1 [] res.2.2.2 [] t ∧
        CtrHtTailInv 0 [] t ∧
        (∀ k (hk : k < res.1.length),
          t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (res.1[k]'hk) ∧
          t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (res.1[k]'hk)) ∧
        c.steps ≤ 13 + WCT_ITER_STEPS * rem' ∧
        c.cycles ≤ 13 + WCT_ITER_CYCLES * rem')
      (fun s8 resBt cBt ⟨cB,
        ⟨hpc8, _, hs8_14, hs8_15, hs8_16, hregs8, ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, hmem8⟩, hcyB⟩, _, _⟩ _ => by
      rcases resBt with ⟨rawRootJ, authJ, chainsJ⟩
      dsimp only at hs8_14 hs8_15 hs8_16 hlenA hauth8 hlenS hsaved8 hsr8
      have hpar9 : ansNodeParity (WCT_HC % 2 == 1) rawRootJ = ansNode rawRootJ := rfl
      rw [hpar9] at hs8_14 hs8_15 hs8_16
      set rootJ := ansNode rawRootJ
      have hpc8' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 108) := by
        rw [hpc8, hs7_ra]; decide
      have hs7_sp : s7.getReg .x2 = SP_INIT := by rw [hregs_s_s7 .x2 (by decide), hsp]
      rw [hs7_sp] at hmem8
      have hs8_sp : s8.getReg .x2 = SP_INIT := by rw [hregs8 .x2 (by decide), hs7_sp]
      have hs8_21 : s8.getReg .x21 = BitVec.ofNat 64 (wctSigBase j) := by
        rw [hregs8 .x21 (by decide), hregs_s_s7 .x21 (by decide), hs21]
      have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 j := by
        rw [hregs8 .x22 (by decide), hregs_s_s7 .x22 (by decide), hs22]
      have hs8_23 : s8.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) := by
        rw [hregs8 .x23 (by decide), hregs_s_s7 .x23 (by decide), hs23]
      have hs8_24 : s8.getReg .x24 = BitVec.ofNat 64 (wctLc j + WCT_HC) := by
        rw [hregs8 .x24 (by decide), hregs_s5_s7 .x24 (by decide), hregs5 .x24 (by decide)]
        dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_24]
      have hs8_25 : s8.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) := by
        rw [hregs8 .x25 (by decide), hregs_s5_s7 .x25 (by decide), hregs5 .x25 (by decide)]
        dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_25]
      have hs8_26 : s8.getReg .x26 = BitVec.ofNat 64 pos := by
        rw [hregs8 .x26 (by decide), hregs_s_s7 .x26 (by decide), hs26]
      have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) := by
        rw [hregs8 .x27 (by decide), hregs_s_s7 .x27 (by decide), hs27]
      have hsig8 : SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (j + 1) 0
          (sigNodes ++ chainsJ ++ authJ) (wctAuthHi ++ packAuthHi authJ) []
          (wctChainHi ++ packChainHi vf chainsJ (wctHiCap j)) [] s8 := by
        simp only [treeL, treeAuthHiBase, ite_true] at hlenS hauth8 hsr8
        exact hsig7.after_wctBuildTree hjlt hodd_le hlenS hlenA hsaved8 hauth8 hsr8
      have hctr8 : CtrHtTailInv 0 [] s8 :=
        hctr7.of_sigRegionPreserved hsr8 (by simp only [treeL, ite_true]; exact wctSigBase_bound j hjlt) (by decide)
      have hdig8 : DigValid mAns s8 :=
        hdig7.of_memAlignedEqOutside hmem8 (fun rng hrng => by
          simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide))
      have hcnt8 : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s8 :=
        wctCntValid_of_memAlignedEqOutside (by unfold wctLc WCT_LC_A WCT_LC_B; split_ifs <;> omega)
          (by unfold wctVc WCT_VC_A WCT_VC_B; split_ifs <;> omega) hcnt7 hmem8 btMem_aligned (fun rng hrng => by
          simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide))
      have hfroot8 : ∀ k (hk : k < j),
          s8.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) =
            nodeLo0 (roots.reverse[k]'(by rw [List.length_reverse, hlen]; exact hk)) ∧
          s8.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) =
            nodeLo1 (roots.reverse[k]'(by rw [List.length_reverse, hlen]; exact hk)) := by
        intro k hk
        have hkeep : ∀ off < 80, off % 8 = 0 → s8.getMem (ADDR_FROOT + BitVec.ofNat 64 off) =
            s.getMem (ADDR_FROOT + BitVec.ofNat 64 off) := fun off hoff hmod => by
          rw [hmem8, hmem_s_s7]
          · intro rng hrng; simp at hrng; rcases hrng with rfl | rfl <;>
            (rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]; omega)
          · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            omega
          · intro rng hrng
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); simp [MEMORY_BYTES]; omega)
        rw [hkeep (16 * k) (by unfold WCT_K at hjlt; omega) (by omega),
            hkeep (16 * k + 8) (by unfold WCT_K at hjlt; omega) (by omega)]
        exact hfroot k hk
      -- 7. sgBlkWctPost (13 steps)
      have hfAddr0 : (BitVec.ofNat 64 j <<< 4) + 0x1700#64 = ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
        rw [bv_ofNat_shl, show (0x1700#64 : Word) = BitVec.ofNat 64 0x1700 by rfl,
            show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hfAddr8 : (BitVec.ofNat 64 j <<< 4) + 0x1708#64 = ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
        rw [bv_ofNat_shl, show (0x1708#64 : Word) = BitVec.ofNat 64 0x1708 by rfl,
            show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hoblPost : sgSymWctPost.res.obligs s8 := by
        simp only [Result.obligs, sgSymWctPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8]
        refine ⟨?_, ?_⟩
        · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 8
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
        · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 8
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
      have hstPost : Steps signImage s8 13 13 _ :=
        symRun_reloc sgSymWctPost sgIndepWctPost hsubPost s8 hpc8' hoblPost
      set s9 := sgSymWctPost.res.st.toState s8
        (sgSymWctPost.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
      have hregs9 : RegsPreserved [.x5, .x6, .x21, .x22, .x23, .x27] s8 s9 := SymState.regsPreserved sgPresWctPost s8 _
      have hs9_sp : s9.getReg .x2 = SP_INIT := by rw [hregs9 .x2 (by decide), hs8_sp]
      have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (wctSigBase (j + 1)) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_21, hs8_24, bv_ofNat_add]
        rw [← wctSigBase_step j hjlt]; congr 1
      have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 (j + 1) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_22, bv_ofNat_add]
      have hs9_23 : s9.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase (j + 1)) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_23, hs8_25, bv_ofNat_add]
        rw [wctChainHiBase_step j hjlt]
      have hs9_26 : s9.getReg .x26 = BitVec.ofNat 64 pos := by rw [hregs9 .x26 (by decide), hs8_26]
      have hs9_27 : s9.getReg .x27 = BitVec.ofNat 64 (hiMaskOf (rootJ :: roots).reverse) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_27, hs8_16, hs8_22]
        have hmodj : (BitVec.ofNat 64 j).toNat % 64 = j := by
          rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; unfold WCT_K at hjlt; omega
        rw [hmodj]
        have hhm_lt : hiMaskOf roots.reverse < 2 ^ j := by
          simpa [hlen] using hiMaskOf_lt_pow roots.reverse
        have hmul : nodeHiBit rootJ * 2 ^ j < 2 ^ 64 := by
          have hb : nodeHiBit rootJ ≤ 1 := by unfold nodeHiBit; split <;> decide
          have : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold WCT_K at hjlt; omega)
          nlinarith
        rw [bv_or_shift_eq_add hhm_lt (by unfold WCT_K at hjlt; omega) hmul,
            List.reverse_cons, hiMaskOf_append_singleton, List.length_reverse, hlen]
      have hmem9_out : MemEqOutside [(0x1700, 0x1750)] s8 s9 := by
        intro a ha
        have h1 := ha (0x1700, 0x1750) (by simp)
        simp only [s9, SymState.toState_getMem, sgSymWctPost.res, memEval, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8]
        have hne0 : a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
          intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at h1
          unfold WCT_K at hjlt; omega
        have hne8 : a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
          intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at h1
          unfold WCT_K at hjlt; omega
        simp [hne0, hne8]
      have hlow9 : LowMemEq s8 s9 :=
        LowMemEq.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; decide)
      have hsig9 : SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (j + 1) 0
          (sigNodes ++ chainsJ ++ authJ) (wctAuthHi ++ packAuthHi authJ) []
          (wctChainHi ++ packChainHi vf chainsJ (wctHiCap j)) [] s9 :=
        hsig8.of_lowMemEq hlow9 (by rw [← wctSigBase_step j hjlt]; exact wctSigBase_bound j hjlt)
          (by unfold WCT_K at hjlt ⊢; omega) (by decide)
      have hctr9 : CtrHtTailInv 0 [] s9 := hctr8.of_lowMemEq hlow9 (by decide)
      have hdig9 : DigValid mAns s9 :=
        hdig8.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; omega)
      have hcnt9 : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s9 :=
        wctCntValid_of_memEqOutside (by unfold wctLc WCT_LC_A WCT_LC_B; split_ifs <;> omega)
          (by unfold wctVc WCT_VC_A WCT_VC_B; split_ifs <;> omega) hcnt8 hmem9_out
          (fun rng hrng => by simp at hrng; subst hrng; decide)
          (fun rng hrng => by simp at hrng; subst hrng; omega)
      have hfroot9 : ∀ k (hk : k < j + 1),
          s9.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) =
            nodeLo0 ((rootJ :: roots).reverse[k]'(by simp [hk, hlen])) ∧
          s9.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) =
            nodeLo1 ((rootJ :: roots).reverse[k]'(by simp [hk, hlen])) := by
        intro k hk
        simp only [s9, SymState.toState_getMem, sgSymWctPost.res, memEval, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8, hs8_14, hs8_15]
        by_cases hkj : k = j
        · subst hkj
          have hne : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          simp only [hne, ↓reduceIte, List.reverse_cons]
          have hget : (roots.reverse ++ [rootJ])[k]'(by simp [hlen]) = rootJ := by
            rw [List.getElem_append_right (by simp [hlen])]; simp [hlen]
          rw [hget]; exact ⟨rfl, rfl⟩
        · have hne00 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne08 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne80 : ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne88 : ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          simp only [hne00, hne08, hne80, hne88, ↓reduceIte, List.reverse_cons]
          have hget : (roots.reverse ++ [rootJ])[k]'(by simp [hlen]; omega) =
              roots.reverse[k]'(by simp [hlen]; omega) :=
            List.getElem_append_left (by simp [hlen]; omega)
          rw [hget]; exact hfroot8 k (by omega)
      have hslt : BitVec.slt (BitVec.ofNat 64 j + 1#64) 5#64 = decide (j + 1 < 5) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
            show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
        exact bv_ofNat_slt_small (by unfold WCT_K at hjlt; omega) (by decide)
      cases rem' with
      | zero =>
        have hj4 : j + 1 = 5 := by unfold WCT_K at hjrem; omega
        have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 121) := by
          simp only [s9, SymState.toState_pc, sgSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hj4, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 108)) 0x34#64
        rw [signWctLoop_zero]
        refine (SimRun.of_steps_val
          ((rootJ :: roots).reverse, sigNodes ++ chainsJ ++ authJ,
            wctAuthHi ++ packAuthHi authJ, wctChainHi ++ packChainHi vf chainsJ (wctHiCap j)) hstPost).conseq
          (m₂ := 13 + WCT_ITER_STEPS * 0) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hpc9, hs9_sp, by simpa [hj4, wctSigBase, htSigBase] using hs9_21,
          by simpa [hj4, wctChainHiBase, htChainHiBase] using hs9_23, hs9_26, hs9_27,
          by simp [hlen, WCT_K, hj4],
          by simpa [hj4, wctSigBase, htSigBase, WCT_K] using hsig9, hctr9,
          fun k hk => hfroot9 k (by simp [hlen] at hk; omega), by dsimp; omega, by dsimp; omega⟩
      | succ rem'' =>
        have hlt5 : j + 1 < 5 := by unfold WCT_K at hjrem; omega
        have hpc9 : s9.pc = SG_PC_sign_wct_loop := by
          simp only [s9, SymState.toState_pc, sgSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hlt5, decide_true, ↓reduceIte]
          decide
        have hcnt9_next : j + 1 ≠ 2 → WctCntTableValid (wctWc (j + 1)) (wctLc (j + 1)) (wctVc (j + 1)) s9 := by
          intro hne2
          have hwc_eq : wctWc (j + 1) = wctWc j := by unfold wctWc; split_ifs <;> omega
          have hlc_eq : wctLc (j + 1) = wctLc j := by unfold wctLc; split_ifs <;> omega
          have hvc_eq : wctVc (j + 1) = wctVc j := by unfold wctVc; split_ifs <;> omega
          rw [hwc_eq, hlc_eq, hvc_eq]; exact hcnt9
        have hrec := ih (j + 1) (rootJ :: roots) (sigNodes ++ chainsJ ++ authJ)
          (wctAuthHi ++ packAuthHi authJ) (wctChainHi ++ packChainHi vf chainsJ (wctHiCap j)) s9
          (by omega) (by omega) (by simp [hlen])
          hpc9 hs9_sp hs9_21 hs9_22 hs9_23 hs9_26 hs9_27 hsig9 hctr9 hdig9 hcnt9_next hfroot9
        refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 13 + WCT_ITER_STEPS * (rem'' + 1)) le_rfl ?_
        rintro t res c ⟨c', ⟨htpc, htsp, ht21, ht23, ht26, ht27, htlen, htsig, htctr, htfroot, hst', hcy'⟩, _, rfl⟩ _
        exact ⟨htpc, htsp, ht21, ht23, ht26, ht27, htlen, htsig, htctr, htfroot,
          by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩)).conseq
      (m₂ := WCT_ITER_STEPS * (rem' + 1)) (wct_step_bound hkBwc hkSh hkSp hkWu) ?_
    rintro t res cost ⟨s8, resBt, c1, c2, ⟨cB, ⟨_, _, _, _, _, _, _, hcyB⟩, hstB, rfl⟩, _,
      ⟨htpc, htsp, ht21, ht23, ht26, ht27, htlen, htsig, htctr, htfroot, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, htsp, ht21, ht23, ht26, ht27, htlen, htsig, htctr, htfroot,
      wct_cost_steps_bound hkBwc hkSh hkSp hkWu hstB hst2,
      wct_cost_cycles_bound hkBwc hkSh hkSp hkWu hcyB hcy2⟩

/-! ============================================================================
    SECTION 7: Phase 4 — ForestRoot Hash (`0x11e4..0x1284`)
    ============================================================================ -/

private theorem signForestRoot_spec (skSeed r : BitVec 128) (ctrFts pos : Nat)
    (treeRoots wctSigNodes : List Node) (wctAuthHi wctChainHi : List Bool)
    (_hpos : pos < 2 ^ 43) (hlen : treeRoots.length = WCT_K)
    (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 121))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs21 : s.getReg .x21 = BitVec.ofNat 64 (htSigBase 0))
    (hs23 : s.getReg .x23 = BitVec.ofNat 64 (htChainHiBase 0))
    (hs26 : s.getReg .x26 = BitVec.ofNat 64 pos)
    (hs27 : s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hsig : SigPrefixInv skSeed r ctrFts (htSigBase 0) WCT_K 0 wctSigNodes wctAuthHi [] wctChainHi [] s)
    (hctr : CtrHtTailInv 0 [] s)
    (hfroot : ∀ k (hk : k < treeRoots.length),
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (treeRoots[k]'hk) ∧
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (treeRoots[k]'hk)) :
    SimRun signImage s (hQuery (wireForestRoot pos treeRoots)) 40
      (fun t frAns cost =>
        t.pc = SG_PC_sign_ht_loop ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 (htChainHiBase 0) ∧
        t.getReg .x26 = BitVec.ofNat 64 pos ∧
        t.getReg .x27 = BitVec.ofNat 64 (htSigBase 0) ∧
        HoutEq t frAns ∧
        SigPrefixInv skSeed r ctrFts (htSigBase 0) WCT_K 0 wctSigNodes wctAuthHi [] wctChainHi [] t ∧
        CtrHtTailInv 0 [] t ∧
        cost = ⟨40, 299, 2, 1⟩) := by
  have hsubPre : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 121)) sgBlkFrPre :=
    CodeAt.sub codeAt_signTop 121 37 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 159)) sgBlkFrPost :=
    CodeAt.sub codeAt_signTop 159 2 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[158]? = some 0x00000073#32 := rfl
  have hstPre : Steps signImage s 37 37 _ := symRun_reloc sgSymFrPre sgIndepFrPre hsubPre s hpc trivial
  set sPre := sgSymFrPre.res.st.toState s
    (sgSymFrPre.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 121) - 0x1000#64))
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s sPre :=
    SymState.regsPreserved sgPresFrPre s _
  have hpcPre : sPre.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 158) := by
    simp only [sPre, SymState.toState_pc, sgSymFrPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 121)) 0x94#64
  have hPre_x5 : sPre.getReg .x5 = 0#64 := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval]
  have hPre_x10 : sPre.getReg .x10 = ADDR_HBUF := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 (64 * 2) := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval]
  have hPre_x12 : sPre.getReg .x12 = ADDR_HOUT := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch signImage sPre = some (.base .ECALL) := by
    rw [top_fetch_eq 158 _ hecall_code sPre hpcPre, decode_ecall]
  have hvalid : hashArgumentsValid sPre = true :=
    hashArgumentsValid_of sPre ADDR_HBUF ADDR_HOUT 2 hPre_x10 hPre_x11 hPre_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput sPre = wireForestRoot pos treeRoots := by
    rw [hashInput_eq_mkQuery sPre ADDR_HBUF 2 (by decide) hPre_x10 hPre_x11 (by decide) (by decide)]
    unfold wireForestRoot wireCircuit
    apply mkQuery_congr; intro j hj
    have hlen5 : treeRoots.length = 5 := hlen
    have hnone : ∀ idx, 5 ≤ idx → treeRoots[idx]? = none := fun idx hidx =>
      List.getElem?_eq_none (by omega)
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                  j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs27, ↓reduceIte]
      exact pack_forestRoot_w0 treeRoots hlen
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs26, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 8) = 0x1040#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 9) = 0x1048#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 10) = 0x1050#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 11) = 0x1058#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 12) = 0x1060#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 13) = 0x1068#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 14) = 0x1070#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 15) = 0x1078#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
  have hlowPre : LowMemEq s sPre := by
    intro a ha
    have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64, 0x1030#64,
        0x1038#64, 0x1040#64, 0x1048#64, 0x1050#64, 0x1058#64, 0x1060#64, 0x1068#64, 0x1070#64, 0x1078#64] : List Word),
        a ≠ k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
    simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval]
    simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
          hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
          hne 0x1030#64 (by simp), hne 0x1038#64 (by simp), hne 0x1040#64 (by simp),
          hne 0x1048#64 (by simp), hne 0x1050#64 (by simp), hne 0x1058#64 (by simp),
          hne 0x1060#64 (by simp), hne 0x1068#64 (by simp), hne 0x1070#64 (by simp),
          hne 0x1078#64 (by simp)]
  have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hPre_x5 hvalid hquery)
  let postOut (u : MachineState) : MachineState :=
    sgSymFrPost.res.st.toState u (sgSymFrPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
  have hAll := SimRun.then_steps hPreHash (f := postOut) (k := 2) (cyc := 2)
    (fun u ans _ ⟨_, ⟨hu, _⟩, _, _⟩ _ => by
      subst hu
      have hpcU : (writeHash sPre ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 159) := by
        rw [writeHash_pc, hpcPre, BitVec.add_assoc]; rfl
      exact symRun_reloc sgSymFrPost sgIndepFrPost hsubPost (writeHash sPre ans) hpcU trivial)
  refine hAll.conseq (m₂ := 40) (by omega) ?_
  rintro t frAns cost ⟨u, c1, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words sPre frAns
  rw [hPre_x12] at hw
  have hregsPost : RegsPreserved [.x22, .x27]
      (writeHash sPre frAns) (postOut (writeHash sPre frAns)) :=
    SymState.regsPreserved sgPresFrPost _ _
  have hmemPost : ∀ a, (postOut (writeHash sPre frAns)).getMem a = (writeHash sPre frAns).getMem a :=
    SymState.memEq_of_nil sgMemNilFrPost _ _
  have hlowAll : LowMemEq s (postOut (writeHash sPre frAns)) := fun a ha => by
    rw [hmemPost a, writeHash_getMem_ne sPre frAns a
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha),
      hlowPre a ha]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hsig.of_lowMemEq hlowAll (by decide) le_rfl (by decide),
    hctr.of_lowMemEq hlowAll (by decide), ?_⟩
  · simp only [postOut, SymState.toState_pc, sgSymFrPost.res, E.eval]; decide
  · rw [hregsPost .x2 (by decide), writeHash_getReg, hregsPre .x2 (by decide), hsp]
  · simp [postOut, sgSymFrPost.res, RegFile.get, E.eval]
  · rw [hregsPost .x23 (by decide), writeHash_getReg, hregsPre .x23 (by decide), hs23]
  · rw [hregsPost .x26 (by decide), writeHash_getReg, hregsPre .x26 (by decide), hs26]
  · simp [postOut, sgSymFrPost.res, RegFile.get, E.eval, writeHash_getReg, hregsPre .x21 (by decide), hs21]
  · exact ⟨by rw [hmemPost, hw.1], by rw [hmemPost, hw.2.1],
           by rw [hmemPost, hw.2.2.1], by rw [hmemPost, hw.2.2.2]⟩
  · simp [ExecCost.add, blocks_wireForestRoot, ORACLE_QUERY_RISCV_CYCLES]

/-! ============================================================================
    SECTION 8: Phase 5 — Hypertree Search & Build Loop (`sign_ht_loop`)
    ============================================================================ -/

private def hwotsLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31]

/-- Symbolic-fuel lockstep simulation of `sign_hwots_loop` (`idx 198..213`) against
    `searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) fuel ctr`. -/
private theorem signHWots_loop (l tree leaf : Nat) (curRoot : BitVec 256)
    (hl : l < D_LAYERS) (hlf : leaf < 4096) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = M_WOTS →
      s.pc = SG_PC_sign_hwots_loop →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = packHWotsBase l leaf →
      s.getReg .x24 = BitVec.ofNat 64 (htV l) →
      s.getReg .x25 = BitVec.ofNat 64 M_WOTS →
      HbufHWotsTail tree curRoot s →
      SimRun signImage s
        (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) fuel ctr)
        (210 * fuel)
        (fun t res cost =>
          cost.steps ≤ 210 * fuel ∧
          cost.cycles ≤ 460 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrL, vHt) =>
              ctrL < M_WOTS ∧
              wotsOddCount vHt ≤ htHiCap l ∧
              t.pc = SG_PC_sign_hwots_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              RegsPreserved hwotsLoopClob s t ∧
              LowMemEq s t ∧
              (∀ i : Fin 20, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val)) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hwots_loop sgBlkHWotsPre := by
    simpa [sgBlkHWotsPre, SG_PC_sign_hwots_loop] using
      CodeAt.sub codeAt_signTop 198 9 (by rw [signTopCode_len]; decide)
  have hsubArg : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 208)) sgBlkHWotsArg :=
    CodeAt.sub codeAt_signTop 208 1 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 210)) sgBlkHWotsChk :=
    CodeAt.sub codeAt_signTop 210 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 211)) sgBlkHWotsNext :=
    CodeAt.sub codeAt_signTop 211 2 (by rw [signTopCode_len]; decide)
  have hsubFail : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 213)) sgBlkHWotsFail :=
    CodeAt.sub codeAt_signTop 213 1 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[207]? = some 0x00000073#32 := rfl
  have hjal_dw_code : signTopCode[209]? = some 0x24c000ef#32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx8 hx9 hx24 hx25 htail
    have hctr_lt : ctr < M_WOTS := by omega
    have hctr_u24 : ctr < 2 ^ 24 := lt_trans hctr_lt (by unfold M_WOTS; omega)
    -- 1. sgBlkHWotsPre (9 steps)
    have hstPre : Steps signImage s 9 9 _ := symRun_reloc sgSymHWotsPre sgIndepHWotsPre hsubPre s hpc trivial
    set s1 := sgSymHWotsPre.res.st.toState s
      (sgSymHWotsPre.res.pc.eval s + (SG_PC_sign_hwots_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHWotsPre s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 207) := by
      simp only [s1, SymState.toState_pc, sgSymHWotsPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hwots_loop 0x24#64
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval,
        show (0x1000#64 : Word) = ADDR_HBUF by rfl, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
      rw [top_fetch_eq 207 _ hecall_code s1 hpc1, decode_ecall]
    have hvalid : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s1 = wireHWots l tree leaf ctr curRoot := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
      unfold wireHWots
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
        simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx8, hx9, hsh24, ADDR_HBUF, ↓reduceIte]
        exact pack_wireHWots_w0_sign l leaf ctr (by unfold D_LAYERS at hl; omega) hlf hctr_u24
      · rw [hmem1_ne _ (by decide)]; exact htail.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.2
    have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
    rw [searchLoop_succ]
    refine (SimRun.bind hPreHash
      (m₂ := 200 + 210 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 200 + 210 * fuel' ∧
        c.cycles ≤ 320 + 460 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrL, vHt) =>
            ctrL < M_WOTS ∧
            wotsOddCount vHt ≤ htHiCap l ∧
            t.pc = SG_PC_sign_hwots_ok ∧
            t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            RegsPreserved hwotsLoopClob s t ∧
            LowMemEq s t ∧
            (∀ i : Fin 20, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val))
      (fun sHash wAns c1 ⟨cH, ⟨hsH, hcH⟩, _, _⟩ _ => by
      subst hsH
      have hpcH : (writeHash s1 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 208) := by
        rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
      have hwOut := writeHash_getMem_words s1 wAns
      rw [hs1_x12] at hwOut
      -- 2. sgBlkHWotsArg (1 step): a2 = s8 = htV l; jal ra, decode_wots (1 step) + decodeWots_spec
      have hstArg : Steps signImage (writeHash s1 wAns) 1 1 _ :=
        symRun_reloc sgSymHWotsArg sgIndepHWotsArg hsubArg (writeHash s1 wAns) hpcH trivial
      set s1a := sgSymHWotsArg.res.st.toState (writeHash s1 wAns)
        (sgSymHWotsArg.res.pc.eval (writeHash s1 wAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 208) - 0x1000#64))
      have hregs1a : RegsPreserved [.x12] (writeHash s1 wAns) s1a :=
        SymState.regsPreserved sgPresHWotsArg _ _
      have hmem1a : ∀ a, s1a.getMem a = (writeHash s1 wAns).getMem a :=
        SymState.memEq_of_nil sgMemNilHWotsArg _ _
      have hpc1a : s1a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 209) := by
        simp only [s1a, SymState.toState_pc, sgSymHWotsArg.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 208)) 4#64
      have hfJalDw : fetch signImage s1a = some (.base (.JAL .x1 0x24c#21)) := by
        rw [top_fetch_eq 209 _ hjal_dw_code s1a hpc1a, decode_jal_dw]
      have hstJalDw := Steps.of_jal_ra hfJalDw
      set s2 := (s1a.setReg .x1 (s1a.pc + 4#64)).setPC (s1a.pc + signExtend21 0x24c#21)
      have hpc2 : s2.pc = SG_PC_decode_wots := by
        change s1a.pc + signExtend21 0x24c#21 = _; rw [hpc1a]; decide
      have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 210) := by
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1a]; decide
      have hs2_a2 : s2.getReg .x12 = BitVec.ofNat 64 (htV l) := by
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        simp [s1a, sgSymHWotsArg.res, RegFile.get, E.eval, writeHash_getReg, hregs1 .x24 (by decide), hx24]
      obtain ⟨kDw, cDw, s3, hkDw, hcDw, hstDw, hpc3, hdec3, hregs3, hmem3⟩ :=
        decodeWots_spec codeAt_decodeWots_sign l wAns s2 hpc2 hs2_a2
          (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a, hwOut.1])
          (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a, hwOut.2.1])
          (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a, hwOut.2.2.1])
          (by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a, hwOut.2.2.2])
      have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 210) := by
        rw [hpc3, hs2_ra]; decide
      -- 3. sgBlkHWotsChk (1 step)
      have hstChk : Steps signImage s3 1 1 _ := symRun_reloc sgSymHWotsChk sgIndepHWotsChk hsubChk s3 hpc3' trivial
      set s4 := sgSymHWotsChk.res.st.toState s3
        (sgSymHWotsChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 210) - 0x1000#64))
      have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHWotsChk s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHWotsChk s3 _
      have hregs_s_s4 : RegsPreserved hwotsLoopClob s s4 := by
        have h1w : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s (writeHash s1 wAns) :=
          hregs1.trans (writeHash_regsPreserved [] s1 wAns) (fun _ h => h) (by simp)
        have h1a : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1a :=
          h1w.trans hregs1a (fun _ h => h) (by decide)
        have hw2 : RegsPreserved [.x1] s1a s2 :=
          (setReg_regsPreserved (by decide) _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have h12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s2 :=
          h1a.trans hw2 (by decide) (by decide)
        have h13 : RegsPreserved hwotsLoopClob s s3 :=
          h12.trans hregs3 (by decide) (by decide)
        exact h13.trans hregs4 (fun _ h => h) (by simp)
      have hmem_s_s4 : MemEqOutside [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1318)] s s4 := by
        intro a ha
        have h0 := ha (0x1000, 0x1008) (by simp)
        have h1 := ha (0x1200, 0x1220) (by simp)
        have h2 := ha (0x1300, 0x1318) (by simp)
        rw [hmem4 a, hmem3 a (fun rng hrng => by simp [decodeWotsMem] at hrng; subst hrng; exact h2)]
        dsimp only [s2]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a,
            writeHash_getMem_ne s1 wAns a
              (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
              (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
              (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
              (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
            hmem1_ne a (by intro h; rw [h] at h0; simp [ADDR_HBUF] at h0)]
      have hlow4 : LowMemEq s s4 :=
        LowMemEq.of_memEqOutside hmem_s_s4 (fun rng hrng => by
          simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
      have htail4 : HbufHWotsTail tree curRoot s4 := by
        have hkeep : ∀ off : Word, off ∈ ([8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
            s4.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
          apply hmem_s_s4
          intro rng hrng
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff hrng
          rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            (rcases hrng with rfl | rfl | rfl <;> simp [ADDR_HBUF])
        exact ⟨by rw [hkeep 8#64 (by simp)]; exact htail.1,
               by rw [hkeep 16#64 (by simp)]; exact htail.2.1,
               by rw [hkeep 24#64 (by simp)]; exact htail.2.2.1,
               by rw [hkeep 32#64 (by simp)]; exact htail.2.2.2.1,
               by rw [hkeep 40#64 (by simp)]; exact htail.2.2.2.2.1,
               by rw [hkeep 48#64 (by simp)]; exact htail.2.2.2.2.2.1,
               by rw [hkeep 56#64 (by simp)]; exact htail.2.2.2.2.2.2⟩
      have hStepDwChk : Steps signImage (writeHash s1 wAns) (1 + 1 + kDw + 1) (1 + 1 + cDw + 1) s4 :=
        Steps.of_eq (((hstArg.trans hstJalDw).trans hstDw).trans hstChk) (by omega) (by omega)
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
        rw [hregs3 .x8 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregs1a .x8 (by decide), writeHash_getReg, hregs1 .x8 (by decide), hx8]
      cases hdw : decodeWots l wAns with
      | some vHt =>
        rw [hdw] at hdec3
        rcases hdec3 with ⟨hs3_10, _, hdig3⟩
        have hodd_cap : wotsOddCount vHt ≤ htHiCap l := by
          have hiff := (decodeWots_some_iff l wAns vHt).mp hdw
          exact wotsOddCount_le_htHiCap hl hiff.2.2.2.1 hiff.2.2.2.2
        have hpc4 : s4.pc = SG_PC_sign_hwots_ok := by
          simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hs3_10,
            show (1#64 != 0#64) = true by decide, ↓reduceIte]
          decide
        refine (SimRun.of_steps_val (some (ctr, vHt)) hStepDwChk).conseq
          (m₂ := 200 + 210 * fuel') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by dsimp; omega, by dsimp; omega, hctr_lt, hodd_cap, hpc4, by rw [hregs4 .x8 (by simp), hs3_8],
          hregs_s_s4, hlow4, fun i => by unfold MachineState.getByte; rw [hmem4]; exact hdig3 i⟩
      | none =>
        rw [hdw] at hdec3
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 211) := by
          simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hdec3,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 210)) 4#64
        -- 4. sgBlkHWotsNext (2 steps)
        have hstNext : Steps signImage s4 2 2 _ :=
          symRun_reloc sgSymHWotsNext sgIndepHWotsNext hsubNext s4 hpc4 trivial
        set s5 := sgSymHWotsNext.res.st.toState s4
          (sgSymHWotsNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 211) - 0x1000#64))
        have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHWotsNext s4 _
        have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilHWotsNext s4 _
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregs4 .x8 (by simp), hs3_8]
        have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 M_WOTS := by rw [hregs_s_s4 .x25 (by decide), hx25]
        have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 M_WOTS) = decide (ctr + 1 < M_WOTS) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
          exact bv_ofNat_slt_small (by unfold M_WOTS at hcf; omega) (by unfold M_WOTS; omega)
        cases fuel' with
        | zero =>
          have hge : ¬ (ctr + 1 < M_WOTS) := by omega
          have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 213) := by
            simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_25, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 211)) 8#64
          -- 5. sgBlkHWotsFail (1 step): jal x0, sign_fail
          have hstFailJ : Steps signImage s5 1 1 _ :=
            symRun_reloc sgSymHWotsFail sgIndepHWotsFail hsubFail s5 hpc5 trivial
          set s6 := sgSymHWotsFail.res.st.toState s5
            (sgSymHWotsFail.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 213) - 0x1000#64))
          have hpc6 : s6.pc = SG_PC_sign_fail := by
            simp only [s6, SymState.toState_pc, sgSymHWotsFail.res, E.eval]
            decide
          have hStepFail : Steps signImage (writeHash s1 wAns) (1 + 1 + kDw + 1 + 2 + 1) (1 + 1 + cDw + 1 + 2 + 1) s6 :=
            Steps.of_eq ((hStepDwChk.trans hstNext).trans hstFailJ) (by omega) (by omega)
          rw [searchLoop_zero]
          refine (SimRun.of_steps_val none hStepFail).conseq (m₂ := 200 + 210 * 0) (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨by dsimp; omega, by dsimp; omega, hpc6⟩
        | succ fuel'' =>
          have hlt : ctr + 1 < M_WOTS := by omega
          have hpc5 : s5.pc = SG_PC_sign_hwots_loop := by
            simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_25, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hregs_s_s5 : RegsPreserved hwotsLoopClob s s5 :=
            hregs_s_s4.trans hregs5 (fun _ h => h) (by decide)
          have hlow5 : LowMemEq s s5 := fun a ha => (hmem5 a).trans (hlow4 a ha)
          have hStepNext : Steps signImage (writeHash s1 wAns) (1 + 1 + kDw + 1 + 2) (1 + 1 + cDw + 1 + 2) s5 :=
            Steps.of_eq (hStepDwChk.trans hstNext) (by omega) (by omega)
          have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
            (by simp only [s5, SymState.toState_getReg, sgSymHWotsNext.res, RegFile.get, E.eval, BinOp.eval,
                  hs4_8, bv_ofNat_add])
            (by rw [hregs_s_s5 .x9 (by decide), hx9])
            (by rw [hregs_s_s5 .x24 (by decide), hx24])
            (by rw [hregs_s_s5 .x25 (by decide), hx25])
            ⟨by rw [hmem5]; exact htail4.1,
             by rw [hmem5]; exact htail4.2.1,
             by rw [hmem5]; exact htail4.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.2.2.2⟩
          refine (SimRun.steps_then hStepNext hrec).conseq (m₂ := 200 + 210 * (fuel'' + 1)) (by omega) ?_
          rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
          cases res with
          | none => exact hmatch
          | some p =>
            rcases hmatch with ⟨hplt, hoc, hpc_t, ht8, hregs_t, hlow_t, hdig_t⟩
            exact ⟨hplt, hoc, hpc_t, ht8, hregs_s_s5.trans hregs_t (fun _ h => h) (fun _ h => h),
              hlow5.trans hlow_t, hdig_t⟩)).conseq
      (m₂ := 210 * (fuel' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-- Single read-modify-write byte OR triple (`lbu x30, off(x28); or x30, x30, x29; sb x30, off(x28)`). -/
private theorem ctrOrByte_steps (idxBase byteAddr : Nat) (off : BitVec 12) (v : Word)
    (hoff_val : signExtend12 off = BitVec.ofNat 64 off.toNat)
    (hbyte_lt : byteAddr + off.toNat < MEMORY_BYTES)
    (hlbu_code : ∃ w, signTopCode[idxBase]? = some w ∧ decodeInstruction w = some (.base (.LBU .x30 .x28 off)))
    (hor_code : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * (idxBase + 1))) sgBlkCtrOr)
    (hsb_code : ∃ w, signTopCode[idxBase + 2]? = some w ∧ decodeInstruction w = some (.base (.SB .x28 .x30 off)))
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idxBase))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 byteAddr)
    (hx29 : s.getReg .x29 = v) :
    ∃ t : MachineState,
      Steps signImage s 3 3 t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * (idxBase + 3)) ∧
      RegsPreserved [.x30] s t ∧
      (∀ a : Word, t.getMem a =
        (s.setByte (BitVec.ofNat 64 (byteAddr + off.toNat))
          (s.getByte (BitVec.ofNat 64 (byteAddr + off.toNat)) ||| v.truncate 8)).getMem a) := by
  rcases hlbu_code with ⟨wL, hwL, hdL⟩
  rcases hsb_code with ⟨wS, hwS, hdS⟩
  have haddr : BitVec.ofNat 64 byteAddr + signExtend12 off = BitVec.ofNat 64 (byteAddr + off.toNat) := by
    rw [hoff_val, bv_ofNat_add]
  have hval : accessValid (BitVec.ofNat 64 (byteAddr + off.toNat)) 1 = true :=
    accessValid_of_nat _ 1
      (by rw [bv_ofNat_toNat_of_lt (lt_trans hbyte_lt (by decide))]; omega) (by omega)
  have hfL : fetch signImage s = some (.base (.LBU .x30 .x28 off)) := by
    rw [top_fetch_eq idxBase wL hwL s hpc, hdL]
  have hstL := Steps.of_lbu hfL (by rw [hx28, haddr]; exact hval)
  set s1 := (s.setReg .x30 ((s.getByte (s.getReg .x28 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * (idxBase + 1)) := by
    change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]
    congr 2
  have hregs1 : RegsPreserved [.x30] s s1 :=
    (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hstO : Steps signImage s1 1 1 _ := symRun_reloc sgSymCtrOr sgIndepCtrOr hor_code s1 hpc1 trivial
  set s2 := sgSymCtrOr.res.st.toState s1
    (sgSymCtrOr.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * (idxBase + 1)) - 0x1000#64))
  have hregs2 : RegsPreserved [.x30] s1 s2 := SymState.regsPreserved sgPresCtrOr s1 _
  have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil sgMemNilCtrOr s1 _ a).trans (hmem1 a)
  have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * (idxBase + 2)) := by
    simp only [s2, SymState.toState_pc, sgSymCtrOr.res, E.eval]
    rw [show (4100#64 : Word) = 0x1000#64 + 4#64 by rfl,
        bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * (idxBase + 1))) 4#64,
        show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]
    congr 2
  have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 byteAddr := by
    rw [hregs2 .x28 (by decide), hregs1 .x28 (by decide), hx28]
  have hs2_30 : s2.getReg .x30 =
      ((s.getByte (BitVec.ofNat 64 (byteAddr + off.toNat))).zeroExtend 64) ||| v := by
    have hs1_30 : s1.getReg .x30 = (s.getByte (BitVec.ofNat 64 (byteAddr + off.toNat))).zeroExtend 64 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hx28, haddr]
    have hs1_29 : s1.getReg .x29 = v := by rw [hregs1 .x29 (by decide), hx29]
    simp only [s2, SymState.toState_getReg, sgSymCtrOr.res, RegFile.get, E.eval, BinOp.eval, hs1_30, hs1_29]
  have htrunc : (s2.getReg .x30).truncate 8 =
      s.getByte (BitVec.ofNat 64 (byteAddr + off.toNat)) ||| v.truncate 8 := by
    rw [hs2_30]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.truncate_eq_setWidth, hi]
  have hfS : fetch signImage s2 = some (.base (.SB .x28 .x30 off)) := by
    rw [top_fetch_eq (idxBase + 2) wS hwS s2 hpc2, hdS]
  have hstS := Steps.of_sb hfS (by rw [hs2_28, haddr]; exact hval)
  set t := (s2.setByte (s2.getReg .x28 + signExtend12 off) ((s2.getReg .x30).truncate 8)).setPC (s2.pc + 4#64)
  refine ⟨t, Steps.of_eq ((hstL.trans hstO).trans hstS) rfl rfl, ?_, ?_, ?_⟩
  · change s2.pc + 4#64 = _
    rw [hpc2, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]
    congr 2
  · have hr3 : RegsPreserved [] s2 t :=
      (setByte_regsPreserved [] s2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact (hregs1.trans hregs2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)
  · intro a
    dsimp only [t]
    rw [MachineState.getMem_setPC, hs2_28, haddr, htrunc]
    unfold MachineState.setByte
    by_cases he : a = alignToDword (BitVec.ofNat 64 (byteAddr + off.toNat))
    · subst he; simp [MachineState.getMem_setMem_eq, hmem2]
    · simp [MachineState.getMem_setMem_ne he, hmem2]

/-- Pack 23-bit `ctrL` via bitwise OR into tail bits `[116 + 23*l .. 116 + 23*(l+1))` (`idx 214..237`). -/
private theorem writeCtrHt_steps (l ctrL : Nat) (ctrs : List (BitVec 23))
    (hl : l < D_LAYERS) (hctrL : ctrL < 2 ^ 23) (s : MachineState)
    (hpc : s.pc = SG_PC_sign_hwots_ok)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctrL)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 l)
    (hctr : CtrHtTailInv l ctrs s) :
    ∃ t : MachineState,
      Steps signImage s 24 27 t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 238) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x0D90, 0x0DB0)] s t ∧
      (∀ a : Word, a.toNat < 0xD90 → t.getByte a = s.getByte a) ∧
      (∀ idx < 256, idx < HI_BITS + 23 * l ∨ HI_BITS + 23 * (l + 1) ≤ idx →
        (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) =
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8)) ∧
      CtrHtTailInv (l + 1) (BitVec.ofNat 23 ctrL :: ctrs) t := by
  have hsubPrep : CodeAt signImage SG_PC_sign_hwots_ok sgBlkCtrPrep := by
    simpa [sgBlkCtrPrep, SG_PC_sign_hwots_ok] using
      CodeAt.sub codeAt_signTop 214 9 (by rw [signTopCode_len]; decide)
  have hsubOr0 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 224)) sgBlkCtrOr :=
    CodeAt.sub codeAt_signTop 224 1 (by rw [signTopCode_len]; decide)
  have hsubOr1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 228)) sgBlkCtrOr := by
    have h := CodeAt.sub codeAt_signTop 228 1 (by rw [signTopCode_len]; decide)
    simpa [show (signTopCode.drop 228).take 1 = sgBlkCtrOr from rfl] using h
  have hsubOr2 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 232)) sgBlkCtrOr := by
    have h := CodeAt.sub codeAt_signTop 232 1 (by rw [signTopCode_len]; decide)
    simpa [show (signTopCode.drop 232).take 1 = sgBlkCtrOr from rfl] using h
  have hsubOr3 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 236)) sgBlkCtrOr := by
    have h := CodeAt.sub codeAt_signTop 236 1 (by rw [signTopCode_len]; decide)
    simpa [show (signTopCode.drop 236).take 1 = sgBlkCtrOr from rfl] using h
  have hsubSh0 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 226)) sgBlkCtrSh :=
    CodeAt.sub codeAt_signTop 226 1 (by rw [signTopCode_len]; decide)
  have hsubSh1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 230)) sgBlkCtrSh := by
    have h := CodeAt.sub codeAt_signTop 230 1 (by rw [signTopCode_len]; decide)
    simpa [show (signTopCode.drop 230).take 1 = sgBlkCtrSh from rfl] using h
  have hsubSh2 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 234)) sgBlkCtrSh := by
    have h := CodeAt.sub codeAt_signTop 234 1 (by rw [signTopCode_len]; decide)
    simpa [show (signTopCode.drop 234).take 1 = sgBlkCtrSh from rfl] using h
  set bitStart := 116 + 23 * l
  set byteStart := bitStart / 8
  set bitOff := bitStart % 8
  have hbyteStart_le : byteStart ≤ 26 := by unfold D_LAYERS at hl; omega
  have hbitOff_lt : bitOff < 8 := Nat.mod_lt _ (by decide)
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  -- 1. sgBlkCtrPrep (9 steps, 12 cycles)
  have hstPrep : Steps signImage s 9 12 _ := symRun_reloc sgSymCtrPrep sgIndepCtrPrep hsubPrep s hpc trivial
  set s0 := sgSymCtrPrep.res.st.toState s (sgSymCtrPrep.res.pc.eval s + (SG_PC_sign_hwots_ok - 0x1000#64))
  have hregs0 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s0 := SymState.regsPreserved sgPresCtrPrep s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilCtrPrep s _
  have hpc0 : s0.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 223) := by
    simp only [s0, SymState.toState_pc, sgSymCtrPrep.res, E.eval]
    exact bv_reloc_pc0 SG_PC_sign_hwots_ok 0x24#64
  have hmul23 : BitVec.ofNat 64 l * 23#64 = BitVec.ofNat 64 (23 * l) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_small (by unfold D_LAYERS at hl; omega),
        show (23#64 : Word).toNat = 23 by rfl, bv_ofNat_toNat_small (by unfold D_LAYERS at hl; omega)]
    rw [Nat.mod_eq_of_lt (by unfold D_LAYERS at hl; omega)]; omega
  have hbitStart_bv : BitVec.ofNat 64 l * 23#64 + 116#64 = BitVec.ofNat 64 bitStart := by
    rw [hmul23, show (116#64 : Word) = BitVec.ofNat 64 116 by rfl, bv_ofNat_add]
    congr 1; omega
  have hbyteStart_bv : BitVec.ofNat 64 bitStart >>> 3 = BitVec.ofNat 64 byteStart :=
    bv_ofNat_shr_small (by unfold D_LAYERS at hl; omega)
  have hbitOff_bv : (BitVec.ofNat 64 bitStart &&& 7#64) = BitVec.ofNat 64 bitOff := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by unfold D_LAYERS at hl; omega),
        show (7#64 : Word).toNat = 2 ^ 3 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        bv_ofNat_toNat_small (by omega)]
  have hs0_28 : s0.getReg .x28 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteStart) := by
    simp only [s0, SymState.toState_getReg, sgSymCtrPrep.res, RegFile.get, E.eval, BinOp.eval,
      hx22, hsh3, hbitStart_bv, hbyteStart_bv]
    rw [BitVec.add_comm, show (3472#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI) by decide,
        bv_ofNat_add]
  have hs0_29 : s0.getReg .x29 = BitVec.ofNat 64 ctrL <<< bitOff := by
    simp only [s0, SymState.toState_getReg, sgSymCtrPrep.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx22, hbitStart_bv, hbitOff_bv]
    rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  set v0 : Word := BitVec.ofNat 64 ctrL <<< bitOff
  set baseByte := LAYOUT_SIG + OFF_HI + byteStart
  -- 2. Four read-modify-write bytes j = 0, 1, 2, 3
  obtain ⟨s1, hstB0, hpc1, hregsB0, hmemB0⟩ := ctrOrByte_steps 223 baseByte 0#12 v0
    (by decide) (by simp [baseByte, LAYOUT_SIG, OFF_HI, MEMORY_BYTES]; omega)
    ⟨0x000e4f03#32, rfl, decode_lbu_c0⟩ hsubOr0 ⟨0x01ee0023#32, rfl, decode_sb_c0⟩
    s0 hpc0 hs0_28 hs0_29
  have hstSh0 : Steps signImage s1 1 1 _ := symRun_reloc sgSymCtrSh sgIndepCtrSh hsubSh0 s1 hpc1 trivial
  set s1' := sgSymCtrSh.res.st.toState s1 (sgSymCtrSh.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 226) - 0x1000#64))
  have hregsSh0 : RegsPreserved [.x29] s1 s1' := SymState.regsPreserved sgPresCtrSh s1 _
  have hmemSh0 : ∀ a, s1'.getMem a = s1.getMem a := SymState.memEq_of_nil sgMemNilCtrSh s1 _
  have hpc1' : s1'.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 227) := by
    simp only [s1', SymState.toState_pc, sgSymCtrSh.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 226)) 4#64
  have hs1'_28 : s1'.getReg .x28 = BitVec.ofNat 64 baseByte := by
    rw [hregsSh0 .x28 (by decide), hregsB0 .x28 (by decide), hs0_28]
  have hs1'_29 : s1'.getReg .x29 = v0 >>> 8 := by
    simp only [s1', SymState.toState_getReg, sgSymCtrSh.res, RegFile.get, E.eval, BinOp.eval, hsh8,
      hregsB0 .x29 (by decide), hs0_29]
  obtain ⟨s2, hstB1, hpc2, hregsB1, hmemB1⟩ := ctrOrByte_steps 227 baseByte 1#12 (v0 >>> 8)
    (by decide) (by simp [baseByte, LAYOUT_SIG, OFF_HI, MEMORY_BYTES]; omega)
    ⟨0x001e4f03#32, rfl, decode_lbu_c1⟩ hsubOr1 ⟨0x01ee00a3#32, rfl, decode_sb_c1⟩
    s1' hpc1' hs1'_28 hs1'_29
  have hstSh1 : Steps signImage s2 1 1 _ := symRun_reloc sgSymCtrSh sgIndepCtrSh hsubSh1 s2 hpc2 trivial
  set s2' := sgSymCtrSh.res.st.toState s2 (sgSymCtrSh.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 230) - 0x1000#64))
  have hregsSh1 : RegsPreserved [.x29] s2 s2' := SymState.regsPreserved sgPresCtrSh s2 _
  have hmemSh1 : ∀ a, s2'.getMem a = s2.getMem a := SymState.memEq_of_nil sgMemNilCtrSh s2 _
  have hpc2' : s2'.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 231) := by
    simp only [s2', SymState.toState_pc, sgSymCtrSh.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 230)) 4#64
  have hs2'_28 : s2'.getReg .x28 = BitVec.ofNat 64 baseByte := by
    rw [hregsSh1 .x28 (by decide), hregsB1 .x28 (by decide), hs1'_28]
  have hs2'_29 : s2'.getReg .x29 = v0 >>> 16 := by
    simp only [s2', SymState.toState_getReg, sgSymCtrSh.res, RegFile.get, E.eval, BinOp.eval, hsh8,
      hregsB1 .x29 (by decide), hs1'_29]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  obtain ⟨s3, hstB2, hpc3, hregsB2, hmemB2⟩ := ctrOrByte_steps 231 baseByte 2#12 (v0 >>> 16)
    (by decide) (by simp [baseByte, LAYOUT_SIG, OFF_HI, MEMORY_BYTES]; omega)
    ⟨0x002e4f03#32, rfl, decode_lbu_c2⟩ hsubOr2 ⟨0x01ee0123#32, rfl, decode_sb_c2⟩
    s2' hpc2' hs2'_28 hs2'_29
  have hstSh2 : Steps signImage s3 1 1 _ := symRun_reloc sgSymCtrSh sgIndepCtrSh hsubSh2 s3 hpc3 trivial
  set s3' := sgSymCtrSh.res.st.toState s3 (sgSymCtrSh.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 234) - 0x1000#64))
  have hregsSh2 : RegsPreserved [.x29] s3 s3' := SymState.regsPreserved sgPresCtrSh s3 _
  have hmemSh2 : ∀ a, s3'.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilCtrSh s3 _
  have hpc3' : s3'.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 235) := by
    simp only [s3', SymState.toState_pc, sgSymCtrSh.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 234)) 4#64
  have hs3'_28 : s3'.getReg .x28 = BitVec.ofNat 64 baseByte := by
    rw [hregsSh2 .x28 (by decide), hregsB2 .x28 (by decide), hs2'_28]
  have hs3'_29 : s3'.getReg .x29 = v0 >>> 24 := by
    simp only [s3', SymState.toState_getReg, sgSymCtrSh.res, RegFile.get, E.eval, BinOp.eval, hsh8,
      hregsB2 .x29 (by decide), hs2'_29]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  obtain ⟨t, hstB3, hpct, hregsB3, hmemB3⟩ := ctrOrByte_steps 235 baseByte 3#12 (v0 >>> 24)
    (by decide) (by simp [baseByte, LAYOUT_SIG, OFF_HI, MEMORY_BYTES]; omega)
    ⟨0x003e4f03#32, rfl, decode_lbu_c3⟩ hsubOr3 ⟨0x01ee01a3#32, rfl, decode_sb_c3⟩
    s3' hpc3' hs3'_28 hs3'_29
  -- 3. Combine steps, regs, and exact byte-level semantics
  have hregs_all : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s t := by
    have h01 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1 := hregs0.trans hregsB0 (by decide) (by decide)
    have h01' : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s1' := h01.trans hregsSh0 (fun _ h => h) (by decide)
    have h02 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s2 := h01'.trans hregsB1 (fun _ h => h) (by decide)
    have h02' : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s2' := h02.trans hregsSh1 (fun _ h => h) (by decide)
    have h03 : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s3 := h02'.trans hregsB2 (fun _ h => h) (by decide)
    have h03' : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s3' := h03.trans hregsSh2 (fun _ h => h) (by decide)
    exact h03'.trans hregsB3 (fun _ h => h) (by decide)
  have hmeo_sb : ∀ (u : MachineState) (j : Nat) (hj : j < 4) (bv : BitVec 8),
      MemEqOutside [(0x0D90, 0x0DB0)] u (u.setByte (BitVec.ofNat 64 (baseByte + j)) bv) := by
    intro u j hj bv
    apply setByte_memEqOutside
    intro addr haddr heq
    have h1 := haddr (0x0D90, 0x0DB0) (by simp)
    rw [heq, alignToDword_toNat,
        bv_ofNat_toNat_small (by simp [baseByte, LAYOUT_SIG, OFF_HI]; omega)] at h1
    simp [baseByte, LAYOUT_SIG, OFF_HI] at h1; omega
  have hmem_all : MemEqOutside [(0x0D90, 0x0DB0)] s t := by
    have m0 : MemEqOutside [(0x0D90, 0x0DB0)] s0 s1 := fun a ha => by
      rw [hmemB0]; exact hmeo_sb s0 0 (by decide) _ a ha
    have m1 : MemEqOutside [(0x0D90, 0x0DB0)] s1' s2 := fun a ha => by
      rw [hmemB1]; exact hmeo_sb s1' 1 (by decide) _ a ha
    have m2 : MemEqOutside [(0x0D90, 0x0DB0)] s2' s3 := fun a ha => by
      rw [hmemB2]; exact hmeo_sb s2' 2 (by decide) _ a ha
    have m3 : MemEqOutside [(0x0D90, 0x0DB0)] s3' t := fun a ha => by
      rw [hmemB3]; exact hmeo_sb s3' 3 (by decide) _ a ha
    exact ((((((MemEqOutside.trans (fun a _ => hmem0 a) m0).trans (fun a _ => hmemSh0 a)).trans m1).trans
      (fun a _ => hmemSh1 a)).trans m2).trans (fun a _ => hmemSh2 a)).trans m3
  -- Exact getByte characterization across all addresses
  have hbyte_step : ∀ (u1 u2 : MachineState) (j : Nat) (w : Word),
      (∀ a, u2.getMem a = (u1.setByte (BitVec.ofNat 64 (baseByte + j))
        (u1.getByte (BitVec.ofNat 64 (baseByte + j)) ||| w.truncate 8)).getMem a) →
      ∀ a : Word, u2.getByte a =
        if a = BitVec.ofNat 64 (baseByte + j) then u1.getByte a ||| w.truncate 8 else u1.getByte a := by
    intro u1 u2 j w hmem a
    unfold MachineState.getByte
    rw [hmem]
    split_ifs with heq
    · subst heq; exact getByte_setByte_eq u1 _ _
    · exact getByte_setByte_ne u1 _ a _ heq
  have hne_j : ∀ (j1 j2 : Nat), j1 < 4 → j2 < 4 → j1 ≠ j2 →
      BitVec.ofNat 64 (baseByte + j1) ≠ BitVec.ofNat 64 (baseByte + j2) := by
    intro j1 j2 h1 h2 hne heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [baseByte, LAYOUT_SIG, OFF_HI]; omega),
        bv_ofNat_toNat_small (by simp [baseByte, LAYOUT_SIG, OFF_HI]; omega)] at this
    omega
  have ht_byte : ∀ a : Word,
      t.getByte a =
        if a = BitVec.ofNat 64 (baseByte + 0) then s.getByte a ||| v0.truncate 8
        else if a = BitVec.ofNat 64 (baseByte + 1) then s.getByte a ||| (v0 >>> 8).truncate 8
        else if a = BitVec.ofNat 64 (baseByte + 2) then s.getByte a ||| (v0 >>> 16).truncate 8
        else if a = BitVec.ofNat 64 (baseByte + 3) then s.getByte a ||| (v0 >>> 24).truncate 8
        else s.getByte a := by
    intro a
    have gb3 := hbyte_step s3' t 3 (v0 >>> 24) hmemB3 a
    have gb2 := hbyte_step s2' s3 2 (v0 >>> 16) hmemB2 a
    have gb1 := hbyte_step s1' s2 1 (v0 >>> 8) hmemB1 a
    have gb0 := hbyte_step s0 s1 0 v0 hmemB0 a
    have gs3' : s3'.getByte a = s3.getByte a := by unfold MachineState.getByte; rw [hmemSh2]
    have gs2' : s2'.getByte a = s2.getByte a := by unfold MachineState.getByte; rw [hmemSh1]
    have gs1' : s1'.getByte a = s1.getByte a := by unfold MachineState.getByte; rw [hmemSh0]
    have gs0  : s0.getByte a = s.getByte a := by unfold MachineState.getByte; rw [hmem0]
    rw [gb3, gs3', gb2, gs2', gb1, gs1', gb0, gs0]
    by_cases h0 : a = BitVec.ofNat 64 (baseByte + 0)
    · rw [if_pos h0, h0]
      rw [if_neg (hne_j 0 3 (by decide) (by decide) (by decide)),
          if_neg (hne_j 0 2 (by decide) (by decide) (by decide)),
          if_neg (hne_j 0 1 (by decide) (by decide) (by decide)), if_pos rfl]
    · rw [if_neg h0]
      by_cases h1 : a = BitVec.ofNat 64 (baseByte + 1)
      · rw [if_pos h1, h1]
        rw [if_neg (hne_j 1 3 (by decide) (by decide) (by decide)),
            if_neg (hne_j 1 2 (by decide) (by decide) (by decide)),
            if_pos rfl, if_neg (hne_j 1 0 (by decide) (by decide) (by decide))]
      · rw [if_neg h1]
        by_cases h2 : a = BitVec.ofNat 64 (baseByte + 2)
        · rw [if_pos h2, h2]
          rw [if_neg (hne_j 2 3 (by decide) (by decide) (by decide)),
              if_pos rfl,
              if_neg (hne_j 2 1 (by decide) (by decide) (by decide)),
              if_neg (hne_j 2 0 (by decide) (by decide) (by decide))]
        · rw [if_neg h2]
          by_cases h3 : a = BitVec.ofNat 64 (baseByte + 3)
          · rw [if_pos h3, h3]
            rw [if_neg (hne_j 3 2 (by decide) (by decide) (by decide)),
                if_neg (hne_j 3 1 (by decide) (by decide) (by decide)),
                if_neg (hne_j 3 0 (by decide) (by decide) (by decide))]
          · rw [if_neg h3, if_neg h2, if_neg h1, if_neg h0]
  have hbytes_lo : ∀ a : Word, a.toNat < 0xD90 → t.getByte a = s.getByte a := by
    intro a ha
    have hne : ∀ j < 4, a ≠ BitVec.ofNat 64 (baseByte + j) := fun j hj heq => by
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [baseByte, LAYOUT_SIG, OFF_HI]; omega)] at this
      simp [baseByte, LAYOUT_SIG, OFF_HI] at this; omega
    rw [ht_byte a, if_neg (hne 0 (by decide)), if_neg (hne 1 (by decide)),
        if_neg (hne 2 (by decide)), if_neg (hne 3 (by decide))]
  -- Master bit-level formula for EVERY bit idx < 256 in the 32-byte tail!
  have ht_bit : ∀ idx < 256,
      (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) =
        if bitStart ≤ idx ∧ idx < bitStart + 23 then
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) ||
            (BitVec.ofNat 23 ctrL).getLsbD (idx - bitStart)
        else
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) := by
    intro idx hidx
    have hmod8 : idx % 8 < 8 := Nat.mod_lt _ (by decide)
    have heq_byte : ∀ j < 4,
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) = BitVec.ofNat 64 (baseByte + j)) ↔
          idx / 8 = byteStart + j := by
      intro j hj
      constructor
      · intro h
        have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega),
            bv_ofNat_toNat_small (by simp [baseByte, LAYOUT_SIG, OFF_HI]; omega)] at this
        simp [baseByte] at this; omega
      · intro h; simp [baseByte, h]; congr 1; omega
    have hmask_bit : ∀ j < 4, idx / 8 = byteStart + j →
        ((v0 >>> (8 * j)).truncate 8).getLsbD (idx % 8) =
          if bitStart ≤ idx ∧ idx < bitStart + 23 then
            (BitVec.ofNat 23 ctrL).getLsbD (idx - bitStart)
          else false := by
      intro j hj hdiv
      simp only [v0, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hmod8, decide_true, Bool.true_and,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, show 8 * j + idx % 8 < 64 by omega]
      by_cases hge : bitStart ≤ idx
      · have hnotlt : ¬ (8 * j + idx % 8 < bitOff) := by omega
        have hsub : 8 * j + idx % 8 - bitOff = idx - bitStart := by omega
        simp only [hnotlt, decide_false, Bool.not_false, Bool.true_and, hsub]
        by_cases hlt23 : idx < bitStart + 23
        · simp only [hge, hlt23, and_self, ↓reduceIte, BitVec.getLsbD_ofNat,
            show idx - bitStart < 64 by omega, show idx - bitStart < 23 by omega, decide_true, Bool.true_and]
        · simp only [hge, hlt23, and_false, ↓reduceIte, BitVec.getLsbD_ofNat,
            show idx - bitStart < 64 by omega, decide_true, Bool.true_and]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hctrL (Nat.pow_le_pow_right (by decide) (by omega)))
      · have hlt_off : 8 * j + idx % 8 < bitOff := by omega
        simp [hge, hlt_off]
    rw [ht_byte]
    by_cases h0 : idx / 8 = byteStart + 0
    · have ha : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) = BitVec.ofNat 64 (baseByte + 0) :=
        (heq_byte 0 (by decide)).mpr h0
      rw [if_pos ha, BitVec.getLsbD_or]
      have hm := hmask_bit 0 (by decide) h0
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at hm
      rw [hm]; split_ifs <;> simp
    · have ha0 : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) ≠ BitVec.ofNat 64 (baseByte + 0) :=
        fun h => h0 ((heq_byte 0 (by decide)).mp h)
      rw [if_neg ha0]
      by_cases h1 : idx / 8 = byteStart + 1
      · have ha : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) = BitVec.ofNat 64 (baseByte + 1) :=
          (heq_byte 1 (by decide)).mpr h1
        rw [if_pos ha, BitVec.getLsbD_or]
        have hm := hmask_bit 1 (by decide) h1
        rw [hm]; split_ifs <;> simp
      · have ha1 : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) ≠ BitVec.ofNat 64 (baseByte + 1) :=
          fun h => h1 ((heq_byte 1 (by decide)).mp h)
        rw [if_neg ha1]
        by_cases h2 : idx / 8 = byteStart + 2
        · have ha : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) = BitVec.ofNat 64 (baseByte + 2) :=
            (heq_byte 2 (by decide)).mpr h2
          rw [if_pos ha, BitVec.getLsbD_or]
          have hm := hmask_bit 2 (by decide) h2
          rw [hm]; split_ifs <;> simp
        · have ha2 : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) ≠ BitVec.ofNat 64 (baseByte + 2) :=
            fun h => h2 ((heq_byte 2 (by decide)).mp h)
          rw [if_neg ha2]
          by_cases h3 : idx / 8 = byteStart + 3
          · have ha : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) = BitVec.ofNat 64 (baseByte + 3) :=
              (heq_byte 3 (by decide)).mpr h3
            rw [if_pos ha, BitVec.getLsbD_or]
            have hm := hmask_bit 3 (by decide) h3
            rw [hm]; split_ifs <;> simp
          · have ha3 : BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8) ≠ BitVec.ofNat 64 (baseByte + 3) :=
              fun h => h3 ((heq_byte 3 (by decide)).mp h)
            rw [if_neg ha3]
            have hout : ¬ (bitStart ≤ idx ∧ idx < bitStart + 23) := by omega
            simp [hout]
  have hbit_out : ∀ idx < 256, idx < HI_BITS + 23 * l ∨ HI_BITS + 23 * (l + 1) ≤ idx →
      (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) =
        (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).getLsbD (idx % 8) := by
    intro idx hidx hor
    rw [ht_bit idx hidx, if_neg (by simp [HI_BITS, bitStart] at hor ⊢; omega)]
  refine ⟨t, Steps.of_eq (((((((hstPrep.trans hstB0).trans hstSh0).trans hstB1).trans hstSh1).trans
      hstB2).trans hstSh2).trans hstB3) rfl rfl,
    hpct, hregs_all, hmem_all, hbytes_lo, hbit_out, ⟨by simp [hctr.hlen], ?_, ?_⟩⟩
  · intro l' hl' b hb
    unfold SigHiBitAt
    by_cases hll : l' = l
    · subst hll
      have hget : (BitVec.ofNat 23 ctrL :: ctrs).reverse[l']'(by simp [hctr.hlen]) = BitVec.ofNat 23 ctrL := by
        simp only [List.reverse_cons]
        rw [List.getElem_append_right (by simp [hctr.hlen])]; simp [hctr.hlen]
      rw [hget, ht_bit (HI_BITS + 23 * l' + b) (by simp [HI_BITS, D_LAYERS] at hl ⊢; omega)]
      have hin : bitStart ≤ HI_BITS + 23 * l' + b ∧ HI_BITS + 23 * l' + b < bitStart + 23 := by
        simp [HI_BITS, bitStart]; omega
      rw [if_pos hin]
      have hz := hctr.hzero (HI_BITS + 23 * l' + b) (by omega) (by simp [HI_BITS, D_LAYERS] at hl ⊢; omega)
      unfold SigHiBitAt at hz
      rw [hz, Bool.false_or, show HI_BITS + 23 * l' + b - bitStart = b by simp [HI_BITS, bitStart]]
    · have hl'lt : l' < l := by omega
      have hget : (BitVec.ofNat 23 ctrL :: ctrs).reverse[l']'(by simp [hctr.hlen]; omega) =
          ctrs.reverse[l']'(by simp [hctr.hlen, hl'lt]) := by
        simp only [List.reverse_cons]
        exact List.getElem_append_left (by simp [hctr.hlen, hl'lt])
      rw [hget, hbit_out _ (by simp [HI_BITS, D_LAYERS] at hl ⊢; omega) (Or.inl (by omega))]
      exact hctr.hbits l' hl'lt b hb
  · intro idx h1 h2
    unfold SigHiBitAt
    rw [hbit_out idx (by omega) (Or.inr h1)]
    exact hctr.hzero idx (by omega) h2

private def HT_ITER_STEPS  : Nat := 1700000000
private def HT_ITER_CYCLES : Nat := 3800000000

private theorem ht_bt_step_bound {hl rem' : Nat} (hhl : hl = 8 ∨ hl = 9) :
    29 + (52 + subtreeMaxSteps false hl) + (11 + HT_ITER_STEPS * rem') ≤
      29 + 15600000 + HT_ITER_STEPS * rem' := by
  rcases hhl with rfl | rfl
  · have hsub : subtreeMaxSteps false 8 = 7766900 := rfl
    rw [hsub]; omega
  · have hsub : subtreeMaxSteps false 9 = 15533940 := rfl
    rw [hsub]; omega

private theorem ht_bt_cost_steps {hl rem' cBs cTs : Nat} (hhl : hl = 8 ∨ hl = 9)
    (hB : cBs ≤ 52 + subtreeMaxSteps false hl) (hT : cTs ≤ 11 + HT_ITER_STEPS * rem') :
    29 + cBs + cTs ≤ 29 + 15600000 + HT_ITER_STEPS * rem' := by
  rcases hhl with rfl | rfl
  · have hsub : subtreeMaxSteps false 8 = 7766900 := rfl
    rw [hsub] at hB; omega
  · have hsub : subtreeMaxSteps false 9 = 15533940 := rfl
    rw [hsub] at hB; omega

private theorem ht_bt_cost_cycles {hl rem' cBc cTc : Nat} (hhl : hl = 8 ∨ hl = 9)
    (hB : cBc ≤ 52 + subtreeMaxCycles false hl) (hT : cTc ≤ 11 + HT_ITER_CYCLES * rem') :
    32 + cBc + cTc ≤ 32 + 111000000 + HT_ITER_CYCLES * rem' := by
  rcases hhl with rfl | rfl
  · have hsub : subtreeMaxCycles false 8 = 55367400 := rfl
    rw [hsub] at hB; omega
  · have hsub : subtreeMaxCycles false 9 = 110735080 := rfl
    rw [hsub] at hB; omega

private theorem ht_iter_step_bound {kH kV rem' : Nat} (hkH : kH ≤ 1) (hkV : kV ≤ 3) :
    3 + kH + 3 + kV + 27 + 210 * M_WOTS + (29 + 15600000 + HT_ITER_STEPS * rem') ≤
      HT_ITER_STEPS * (rem' + 1) := by
  simp only [HT_ITER_STEPS, M_WOTS]; omega

private theorem ht_iter_cost_steps {kH kV rem' cWs c2s : Nat} (hkH : kH ≤ 1) (hkV : kV ≤ 3)
    (hW : cWs ≤ 210 * M_WOTS) (h2 : c2s ≤ 29 + 15600000 + HT_ITER_STEPS * rem') :
    3 + kH + 3 + kV + 27 + cWs + c2s ≤ HT_ITER_STEPS * (rem' + 1) := by
  simp only [HT_ITER_STEPS, M_WOTS] at hW h2 ⊢; omega

private theorem ht_iter_cost_cycles {kH kV rem' cWc c2c : Nat} (hkH : kH ≤ 1) (hkV : kV ≤ 3)
    (hW : cWc ≤ 460 * M_WOTS) (h2 : c2c ≤ 32 + 111000000 + HT_ITER_CYCLES * rem') :
    3 + kH + 3 + kV + 27 + cWc + c2c ≤ HT_ITER_CYCLES * (rem' + 1) := by
  simp only [HT_ITER_CYCLES, M_WOTS] at hW h2 ⊢; omega

private theorem signHt_loop (skSeed r : BitVec 128) (ctrFts : Nat)
    (wctAuthHi wctChainHi : List Bool) :
    ∀ (rem l remPos : Nat) (curRoot : BitVec 256) (sigNodes : List Node)
      (htAuthHi htChainHi : List Bool) (ctrs : List (BitVec 23)) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 43 →
      s.pc = SG_PC_sign_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x22 = BitVec.ofNat 64 l →
      s.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) →
      s.getReg .x26 = BitVec.ofNat 64 remPos →
      s.getReg .x27 = BitVec.ofNat 64 (htSigBase l) →
      HoutEq s curRoot →
      SigPrefixInv skSeed r ctrFts (htSigBase l) WCT_K l sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s →
      CtrHtTailInv l ctrs s →
      SimRun signImage s
        (signHtLoop skSeed rem remPos curRoot sigNodes htAuthHi htChainHi ctrs)
        (HT_ITER_STEPS * rem)
        (fun t res cost =>
          cost.steps ≤ HT_ITER_STEPS * rem ∧
          cost.cycles ≤ HT_ITER_CYCLES * rem ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (allNodes, htAuthHiF, htChainHiF, ctrsHt) =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
              SigPrefixInv skSeed r ctrFts TOTAL_NODES WCT_K D_LAYERS
                allNodes wctAuthHi htAuthHiF wctChainHi htChainHiF t ∧
              ctrsHt.length = D_LAYERS ∧
              (∀ l : Fin D_LAYERS, ∀ b < 23,
                SigHiBitAt t (HI_BITS + 23 * l.val + b) ((ctrsHt.getD l.val 0).getLsbD b))) := by
  have hsubH0 : CodeAt signImage SG_PC_sign_ht_loop sgBlkHtH0 := by
    simpa [sgBlkHtH0, SG_PC_sign_ht_loop] using
      CodeAt.sub codeAt_signTop 161 3 (by rw [signTopCode_len]; decide)
  have hsubH1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 164)) sgBlkHtH1 :=
    CodeAt.sub codeAt_signTop 164 1 (by rw [signTopCode_len]; decide)
  have hsubV0 : CodeAt signImage SG_PC_sht_h_ok sgBlkHtV0 := by
    simpa [sgBlkHtV0, SG_PC_sht_h_ok] using
      CodeAt.sub codeAt_signTop 165 3 (by rw [signTopCode_len]; decide)
  have hsubV1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 168)) sgBlkHtV1 :=
    CodeAt.sub codeAt_signTop 168 2 (by rw [signTopCode_len]; decide)
  have hsubV2 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 170)) sgBlkHtV2 :=
    CodeAt.sub codeAt_signTop 170 1 (by rw [signTopCode_len]; decide)
  have hsubSetup : CodeAt signImage SG_PC_sht_v_ok sgBlkHtSetup := by
    simpa [sgBlkHtSetup, SG_PC_sht_v_ok] using
      CodeAt.sub codeAt_signTop 171 27 (by rw [signTopCode_len]; decide)
  have hsubCP : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 238)) sgBlkHtCallP :=
    CodeAt.sub codeAt_signTop 238 4 (by rw [signTopCode_len]; decide)
  have hsubPost0 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 243)) sgBlkHtPost0 :=
    CodeAt.sub codeAt_signTop 243 5 (by rw [signTopCode_len]; decide)
  have hsubPost1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 248)) sgBlkHtPost1 :=
    CodeAt.sub codeAt_signTop 248 1 (by rw [signTopCode_len]; decide)
  have hsubPost2 : CodeAt signImage SG_PC_sht_hc_ok sgBlkHtPost2 := by
    simpa [sgBlkHtPost2, SG_PC_sht_hc_ok] using
      CodeAt.sub codeAt_signTop 249 5 (by rw [signTopCode_len]; decide)
  have hjal_bt_code : signTopCode[242]? = some 0x368000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot sigNodes htAuthHi htChainHi ctrs s _ hlrem hremPos hpc hsp hs22 hs23 hs26 hs27
      hhout hsig hctr
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    set hl := htHeight l
    have hhl_rng : hl = 8 ∨ hl = 9 := by unfold hl htHeight; split_ifs <;> simp
    have hhl_mod64 : (BitVec.ofNat 64 hl).toNat % 64 = hl := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    have hslt3 : BitVec.slt (BitVec.ofNat 64 l) 3#64 = decide (l < 3) := by
      rw [show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
      exact bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
    -- 1a. Set x19 = hl (3 or 4 steps -> SG_PC_sht_h_ok)
    have hstH0 : Steps signImage s 3 3 _ := symRun_reloc sgSymHtH0 sgIndepHtH0 hsubH0 s hpc trivial
    set s1 := sgSymHtH0.res.st.toState s (sgSymHtH0.res.pc.eval s + (SG_PC_sign_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x19] s s1 := SymState.regsPreserved sgPresHtH0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilHtH0 s _
    have hStepH : ∃ (kH : Nat) (s2 : MachineState),
        kH ≤ 1 ∧ Steps signImage s1 kH kH s2 ∧
        s2.pc = SG_PC_sht_h_ok ∧
        s2.getReg .x19 = BitVec.ofNat 64 hl ∧
        RegsPreserved [.x5, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hl3 : l < 3
      · have hhl9 : hl = 9 := by simp [hl, htHeight, hl3]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 164) := by
          simp only [s1, SymState.toState_pc, sgSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt3, hl3,
            decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_ht_loop 0xc#64
        have hstH1 : Steps signImage s1 1 1 _ := symRun_reloc sgSymHtH1 sgIndepHtH1 hsubH1 s1 hpc1 trivial
        set s2 := sgSymHtH1.res.st.toState s1
          (sgSymHtH1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 164) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstH1, ?_, ?_,
          hregs1.trans (SymState.regsPreserved sgPresHtH1 s1 _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil sgMemNilHtH1 s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, sgSymHtH1.res, E.eval]; decide
        · simp [s2, sgSymHtH1.res, RegFile.get, E.eval, hhl9]
      · have hhl8 : hl = 8 := by simp [hl, htHeight, hl3]
        have hpc1 : s1.pc = SG_PC_sht_h_ok := by
          simp only [s1, SymState.toState_pc, sgSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt3, hl3,
            decide_false, Bool.not_false, ↓reduceIte]
          decide
        exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [s1, sgSymHtH0.res, RegFile.get, E.eval, hhl8],
          hregs1, hmem1⟩
    obtain ⟨kH, s2, hkH, hstH1, hpc2, hs2_19, hregs2, hmem2⟩ := hStepH
    have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs2 .x22 (by decide), hs22]
    -- 1b. Set x24 = htV l (3..6 steps -> SG_PC_sht_v_ok)
    have hstV0 : Steps signImage s2 3 3 _ := symRun_reloc sgSymHtV0 sgIndepHtV0 hsubV0 s2 hpc2 trivial
    set s2a := sgSymHtV0.res.st.toState s2 (sgSymHtV0.res.pc.eval s2 + (SG_PC_sht_h_ok - 0x1000#64))
    have hregs2a : RegsPreserved [.x5, .x24] s2 s2a := SymState.regsPreserved sgPresHtV0 s2 _
    have hmem2a : ∀ a, s2a.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil sgMemNilHtV0 s2 _ a).trans (hmem2 a)
    have hStepV : ∃ (kV : Nat) (s2b : MachineState),
        kV ≤ 3 ∧ Steps signImage s2a kV kV s2b ∧
        s2b.pc = SG_PC_sht_v_ok ∧
        s2b.getReg .x24 = BitVec.ofNat 64 (htV l) ∧
        RegsPreserved [.x5, .x24] s2 s2b ∧
        (∀ a, s2b.getMem a = s.getMem a) := by
      by_cases hl3 : l < 3
      · have hv496 : htV l = 496 := by interval_cases l <;> rfl
        have hpc2a : s2a.pc = SG_PC_sht_v_ok := by
          simp only [s2a, SymState.toState_pc, sgSymHtV0.res, E.eval, CmpOp.eval, hs2_22, hslt3, hl3,
            decide_true, ↓reduceIte]
          decide
        exact ⟨0, s2a, by omega, Steps.refl _, hpc2a,
          by simp [s2a, sgSymHtV0.res, RegFile.get, E.eval, hv496], hregs2a, hmem2a⟩
      · have hpc2a : s2a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 168) := by
          simp only [s2a, SymState.toState_pc, sgSymHtV0.res, E.eval, CmpOp.eval, hs2_22, hslt3, hl3,
            decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sht_h_ok 0xc#64
        have hstV1 : Steps signImage s2a 2 2 _ := symRun_reloc sgSymHtV1 sgIndepHtV1 hsubV1 s2a hpc2a trivial
        set s2b := sgSymHtV1.res.st.toState s2a
          (sgSymHtV1.res.pc.eval s2a + (0x1000#64 + BitVec.ofNat 64 (4 * 168) - 0x1000#64))
        have hregs2b : RegsPreserved [.x24] s2a s2b := SymState.regsPreserved sgPresHtV1 s2a _
        have hmem2b : ∀ a, s2b.getMem a = s.getMem a := fun a =>
          (SymState.memEq_of_nil sgMemNilHtV1 s2a _ a).trans (hmem2a a)
        have hs2a_5 : s2a.getReg .x5 = 3#64 := by simp [s2a, sgSymHtV0.res, RegFile.get, E.eval]
        have hs2a_22 : s2a.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs2a .x22 (by decide), hs2_22]
        by_cases hleq3 : l = 3
        · have hv497 : htV l = 497 := by subst hleq3; rfl
          have hpc2b : s2b.pc = SG_PC_sht_v_ok := by
            simp only [s2b, SymState.toState_pc, sgSymHtV1.res, E.eval, CmpOp.eval, hs2a_5, hs2a_22, hleq3,
              show (BitVec.ofNat 64 3 == 3#64) = true by decide, ↓reduceIte]
            decide
          exact ⟨2, s2b, by omega, hstV1, hpc2b,
            by simp [s2b, sgSymHtV1.res, RegFile.get, E.eval, hv497],
            hregs2a.trans hregs2b (fun _ h => h) (by decide), hmem2b⟩
        · have hleq4 : l = 4 := by unfold D_LAYERS at hllt; omega
          have hv495 : htV l = 495 := by subst hleq4; rfl
          have hpc2b : s2b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 170) := by
            simp only [s2b, SymState.toState_pc, sgSymHtV1.res, E.eval, CmpOp.eval, hs2a_5, hs2a_22, hleq4,
              show (BitVec.ofNat 64 4 == 3#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 168)) 8#64
          have hstV2 : Steps signImage s2b 1 1 _ := symRun_reloc sgSymHtV2 sgIndepHtV2 hsubV2 s2b hpc2b trivial
          set s2c := sgSymHtV2.res.st.toState s2b
            (sgSymHtV2.res.pc.eval s2b + (0x1000#64 + BitVec.ofNat 64 (4 * 170) - 0x1000#64))
          refine ⟨3, s2c, le_rfl, Steps.of_eq (hstV1.trans hstV2) rfl rfl, ?_, ?_,
            (hregs2a.trans hregs2b (fun _ h => h) (by decide)).trans (SymState.regsPreserved sgPresHtV2 s2b _)
              (fun _ h => h) (by decide),
            fun a => (SymState.memEq_of_nil sgMemNilHtV2 s2b _ a).trans (hmem2b a)⟩
          · simp only [s2c, SymState.toState_pc, sgSymHtV2.res, E.eval]; decide
          · simp [s2c, sgSymHtV2.res, RegFile.get, E.eval, hv495]
    obtain ⟨kV, s2b, hkV, hstV1, hpc2b, hs2b_24, hregs2b, hmem2b⟩ := hStepV
    have hregs_s_s2b : RegsPreserved [.x5, .x19, .x24] s s2b := hregs2.trans hregs2b (by decide) (by decide)
    -- 2. sgBlkHtSetup (27 steps): leaf, tree, HBUF[8..64), x9=packHWotsBase, x8=0, x25=M_WOTS
    have hstSetup : Steps signImage s2b 27 27 _ :=
      symRun_reloc sgSymHtSetup sgIndepHtSetup hsubSetup s2b hpc2b trivial
    set s3 := sgSymHtSetup.res.st.toState s2b (sgSymHtSetup.res.pc.eval s2b + (SG_PC_sht_v_ok - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x20, .x25, .x28] s2b s3 :=
      SymState.regsPreserved sgPresHtSetup s2b _
    have hpc3 : s3.pc = SG_PC_sign_hwots_loop := by
      simp only [s3, SymState.toState_pc, sgSymHtSetup.res, E.eval]; decide
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hleaf_lt : leaf < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
    have hleaf_4096 : leaf < 4096 := by rcases hhl_rng with h | h <;> (rw [h] at hleaf_lt; omega)
    have hs2b_19 : s2b.getReg .x19 = BitVec.ofNat 64 hl := by rw [hregs2b .x19 (by decide), hs2_19]
    have hs2b_22 : s2b.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs_s_s2b .x22 (by decide), hs22]
    have hs2b_26 : s2b.getReg .x26 = BitVec.ofNat 64 remPos := by rw [hregs_s_s2b .x26 (by decide), hs26]
    have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s3, SymState.toState_getReg, sgSymHtSetup.res, RegFile.get, E.eval, BinOp.eval,
        hs2b_19, hs2b_26, hhl_mod64]
      exact bv_and_two_pow_sub_one hremPos (by omega)
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s3, SymState.toState_getReg, sgSymHtSetup.res, RegFile.get, E.eval, BinOp.eval,
        hs2b_19, hs2b_26, hhl_mod64]
      exact bv_ofNat_shr (lt_trans hremPos (by decide))
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 0 := by simp [s3, sgSymHtSetup.res, RegFile.get, E.eval]
    have hs3_9 : s3.getReg .x9 = packHWotsBase l leaf := by
      have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hmask := bv_and_two_pow_sub_one hremPos (by omega : hl ≤ 16)
      simp only [s3, SymState.toState_getReg, sgSymHtSetup.res, RegFile.get, E.eval, BinOp.eval,
        hs2b_19, hs2b_22, hs2b_26, hhl_mod64, hsh8, hsh12, hmask]
      rfl
    have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 (htV l) := by rw [hregs3 .x24 (by decide), hs2b_24]
    have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 M_WOTS := by
      simp [s3, sgSymHtSetup.res, RegFile.get, E.eval, M_WOTS]
    have htail3 : HbufHWotsTail tree curRoot s3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, hs2b_19, hs2b_26, hhl_mod64, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
        exact bv_ofNat_shr (lt_trans hremPos (by decide))
      · simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval,
          ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hmem2b]
        exact hhout.1
      · simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval,
          ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hmem2b]
        exact hhout.2.1
      · simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval,
          ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hmem2b]
        exact hhout.2.2.1
      · simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval,
          ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte, hmem2b]
        exact hhout.2.2.2
      · simp [s3, sgSymHtSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s3, sgSymHtSetup.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    have hlow3 : LowMemEq s s3 := by
      intro a ha
      have hne : ∀ k ∈ ([0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64, 0x1030#64, 0x1038#64] : List Word),
          a ≠ k := by
        intro k hk heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
      simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval]
      simp [hne 0x1008#64 (by simp), hne 0x1010#64 (by simp), hne 0x1018#64 (by simp),
            hne 0x1020#64 (by simp), hne 0x1028#64 (by simp), hne 0x1030#64 (by simp),
            hne 0x1038#64 (by simp), hmem2b a]
    have hregs_s_s3 : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x24, .x25, .x28] s s3 :=
      hregs_s_s2b.trans hregs3 (by decide) (by decide)
    have hSetupSteps : Steps signImage s (3 + kH + 3 + kV + 27) (3 + kH + 3 + kV + 27) s3 :=
      Steps.of_eq ((((hstH0.trans hstH1).trans hstV0).trans hstV1).trans hstSetup) (by omega) (by omega)
    -- 3. Run inner searchLoop (signHWots_loop)
    have hHwRun := SimRun.steps_then hSetupSteps
      (signHWots_loop l tree leaf curRoot hllt hleaf_4096 M_WOTS 0 s3
        (by unfold M_WOTS; omega) (Nat.zero_add M_WOTS) hpc3 hs3_8 hs3_9 hs3_24 hs3_25 htail3)
    rw [signHtLoop_succ skSeed rem' remPos curRoot sigNodes htAuthHi htChainHi ctrs l hl leaf tree hl_eq rfl rfl rfl]
    refine (SimRun.bind hHwRun
      (m₂ := 29 + 15600000 + HT_ITER_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List Bool × List Bool × List (BitVec 23))) (c : ExecCost) =>
        c.steps ≤ 29 + 15600000 + HT_ITER_STEPS * rem' ∧
        c.cycles ≤ 32 + 111000000 + HT_ITER_CYCLES * rem' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (allNodes, htAuthHiF, htChainHiF, ctrsHt) =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
            SigPrefixInv skSeed r ctrFts TOTAL_NODES WCT_K D_LAYERS
              allNodes wctAuthHi htAuthHiF wctChainHi htChainHiF t ∧
            ctrsHt.length = D_LAYERS ∧
            (∀ l : Fin D_LAYERS, ∀ b < 23,
              SigHiBitAt t (HI_BITS + 23 * l.val + b) ((ctrsHt.getD l.val 0).getLsbD b)))
      (fun s4 found cHw ⟨cW, ⟨hstW, hcyW, hmatch4⟩, _, _⟩ _ => by
      cases found with
      | none =>
        refine (SimRun.of_steps_val none (Steps.refl s4)).conseq (m₂ := 29 + 15600000 + HT_ITER_STEPS * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by dsimp; omega, by dsimp; omega, hmatch4⟩
      | some fp =>
        rcases fp with ⟨ctrL, vHt⟩
        rcases hmatch4 with ⟨hctrL_lt, hodd_cap, hpc4, hs4_8, hregs4, hlow4, hdig4⟩
        have hctrL_23 : ctrL < 2 ^ 23 := lt_trans hctrL_lt (by unfold M_WOTS; omega)
        have hs4_sp : s4.getReg .x2 = SP_INIT := by
          rw [hregs4 .x2 (by decide), hregs_s_s3 .x2 (by decide), hsp]
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 tree := by
          rw [hregs4 .x18 (by decide), hs3_18]
        have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 hl := by
          rw [hregs4 .x19 (by decide), hregs3 .x19 (by decide), hs2b_19]
        have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 leaf := by
          rw [hregs4 .x20 (by decide), hs3_20]
        have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 l := by
          rw [hregs4 .x22 (by decide), hregs_s_s3 .x22 (by decide), hs22]
        have hs4_23 : s4.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) := by
          rw [hregs4 .x23 (by decide), hregs_s_s3 .x23 (by decide), hs23]
        have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 (htSigBase l) := by
          rw [hregs4 .x27 (by decide), hregs_s_s3 .x27 (by decide), hs27]
        have hlow_s_s4 : LowMemEq s s4 := hlow3.trans hlow4
        have hsig4 : SigPrefixInv skSeed r ctrFts (htSigBase l) WCT_K l sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s4 :=
          hsig.of_lowMemEq hlow_s_s4 (by have := htSigBase_bound l hllt; omega) le_rfl (by omega)
        have hctr4 : CtrHtTailInv l ctrs s4 := hctr.of_lowMemEq hlow_s_s4 (by omega)
        -- 4. Pack 23-bit ctrL (24 steps, 27 cycles)
        obtain ⟨s5, hstCtr, hpc5, hregs5, hmem5, hbytes5, hbits5, hctr5⟩ :=
          writeCtrHt_steps l ctrL ctrs hllt hctrL_23 s4 hpc4 hs4_8 hs4_22 hctr4
        -- 5. sgBlkHtCallP (4 steps) + jal ra, build_tree (1 step)
        have hstCP : Steps signImage s5 4 4 _ :=
          symRun_reloc sgSymHtCallP sgIndepHtCallP hsubCP s5 hpc5 trivial
        set s6 := sgSymHtCallP.res.st.toState s5
          (sgSymHtCallP.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 238) - 0x1000#64))
        have hregs6 : RegsPreserved [.x8, .x9, .x17, .x21] s5 s6 := SymState.regsPreserved sgPresHtCallP s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilHtCallP s5 _
        have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by
          simp only [s6, SymState.toState_pc, sgSymHtCallP.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 238)) 0x10#64
        have hfJalBt : fetch signImage s6 = some (.base (.JAL .x1 0x368#21)) := by
          rw [top_fetch_eq 242 _ hjal_bt_code s6 hpc6, decode_jal_bt2]
        have hstJalBt := Steps.of_jal_ra hfJalBt
        set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x368#21)
        have hpc7 : s7.pc = SG_PC_build_tree := by
          change s6.pc + signExtend21 0x368#21 = _; rw [hpc6]; decide
        have hs7_ra : s7.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 243) := by
          dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
        have hregs_s4_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x17, .x21, .x28, .x29, .x30] s4 s7 := by
          have h46 : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x17, .x21, .x28, .x29, .x30] s4 s6 :=
            hregs5.trans hregs6 (by decide) (by decide)
          have h67 : RegsPreserved [.x1] s6 s7 :=
            (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact h46.trans h67 (by decide) (by decide)
        have hmem_s4_s7 : MemEqOutside [(0x0D90, 0x0DB0)] s4 s7 := fun a ha => by
          dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a, hmem5 a ha]
        have hsig7 : SigPrefixInv skSeed r ctrFts (htSigBase l) WCT_K l sigNodes wctAuthHi htAuthHi wctChainHi htChainHi s7 :=
          hsig4.of_tailBitPreserved
            (fun a ha => by
              unfold MachineState.getByte; dsimp only [s7]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
              exact hbytes5 a ha)
            (fun idx hidx hor => by
              unfold MachineState.getByte; dsimp only [s7]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
              exact hbits5 idx hidx (by
                rcases hor with h1 | h2
                · left; simp [HI_BITS]; omega
                · right; simp [HI_BITS, D_LAYERS] at hllt ⊢; omega))
            (by have := htSigBase_bound l hllt; omega) le_rfl (by omega)
        have hctr7 : CtrHtTailInv (l + 1) (BitVec.ofNat 23 ctrL :: ctrs) s7 :=
          hctr5.of_lowMemEq (fun a _ => by dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6])
            (by unfold D_LAYERS at hllt ⊢; omega)
        have hPrepSteps : Steps signImage s4 29 32 s7 :=
          Steps.of_eq ((hstCtr.trans hstCP).trans hstJalBt) rfl rfl
        -- 6. Call buildTree_spec!
        let vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
        have hodd_vf : oddPrefix vf HT_L ≤ htHiCap l := by
          have heq : oddPrefix vf HT_L = wotsOddCount vHt := (wotsOddCount_eq_oddPrefix vHt).symm
          rw [heq]; exact hodd_cap
        have hhi_le : htChainHiBase l + oddPrefix vf (treeL false l) ≤ HI_BITS := by
          have hcb_le : htChainHiBase l + htHiCap l ≤ HI_BITS := by
            rw [htChainHiBase_step l hllt]; exact htChainHiBase_le116 (l + 1) (by unfold D_LAYERS at hllt ⊢; omega)
          simp only [treeL, Bool.false_eq_true, ↓reduceIte]; omega
        have hbt := buildTree_spec buildTreeLayout_sign false skSeed l tree hl (htSigBase l) (htChainHiBase l)
          (some leaf) (some vf) (by unfold D_LAYERS at hllt; omega) (by omega) s7 hpc7
          (by rw [hregs_s4_s7 .x2 (by decide), hs4_sp]; exact sp_init_lo)
          (by rw [hregs_s4_s7 .x2 (by decide), hs4_sp]; exact sp_init_hi)
          (by rw [hregs_s4_s7 .x2 (by decide), hs4_sp]; exact sp_init_al)
          (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s6, sgSymHtCallP.res, RegFile.get, E.eval])
          (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s6, sgSymHtCallP.res, RegFile.get, E.eval, hregs5 .x22 (by decide), hs4_22])
          (by rw [hregs_s4_s7 .x18 (by decide), hs4_18])
          (by rw [hregs_s4_s7 .x19 (by decide), hs4_19])
          (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s6, sgSymHtCallP.res, RegFile.get, E.eval, hregs5 .x27 (by decide), hs4_27])
          hsig7.hsk0 hsig7.hsk1
          ⟨hleaf_lt,
           by rw [hregs_s4_s7 .x20 (by decide), hs4_20],
           fun ci hci => by
             simp only [treeL, treeMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
             simp only [vf, hci, ↓reduceDIte]
             have := (vHt ⟨ci, hci⟩).isLt
             unfold HT_W at *; omega,
           fun ci hci => by
             simp only [treeL, Bool.false_eq_true, ↓reduceIte] at hci
             have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
               refine hmem_s4_s7.getByte (fun rng hrng => by simp at hrng; subst hrng; decide) _ ?_
               intro rng hrng; simp at hrng; subst hrng; right
               rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                   bv_ofNat_toNat_small (by unfold HT_L at hci; omega)]
               omega
             rw [hgb, hdig4 ⟨ci, hci⟩]; simp [vf, hci],
           by simp only [treeL, Bool.false_eq_true, ↓reduceIte]; exact htSigBase_bound l hllt,
           by have := htChainHiBase_ge58 l; omega,
           hhi_le,
           by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s6, sgSymHtCallP.res, RegFile.get, E.eval, hregs5 .x23 (by decide), hs4_23],
           hsig7.ht_subtreeHiZero hllt hodd_vf⟩
        have hBtRun := SimRun.steps_then hPrepSteps hbt
        refine (SimRun.bind hBtRun
          (m₂ := 11 + HT_ITER_STEPS * rem')
          (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List Bool × List Bool × List (BitVec 23))) (c : ExecCost) =>
            c.steps ≤ 11 + HT_ITER_STEPS * rem' ∧
            c.cycles ≤ 11 + HT_ITER_CYCLES * rem' ∧
            match res with
            | none => t.pc = SG_PC_sign_fail
            | some (allNodes, htAuthHiF, htChainHiF, ctrsHt) =>
                t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) ∧
                SigPrefixInv skSeed r ctrFts TOTAL_NODES WCT_K D_LAYERS
                  allNodes wctAuthHi htAuthHiF wctChainHi htChainHiF t ∧
                ctrsHt.length = D_LAYERS ∧
                (∀ l : Fin D_LAYERS, ∀ b < 23,
                  SigHiBitAt t (HI_BITS + 23 * l.val + b) ((ctrsHt.getD l.val 0).getLsbD b)))
          (fun s8 resBt cBt ⟨cB,
            ⟨hpc8, hhout8, _, _, _, hregs8, ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, _⟩, hcyB⟩, _, _⟩ _ => by
          rcases resBt with ⟨nextRoot, authL, chainsL⟩
          dsimp only at hhout8 hlenA hauth8 hlenS hsaved8 hsr8
          have hpc8' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 243) := by
            rw [hpc8, hs7_ra]; decide
          have hs8_sp : s8.getReg .x2 = SP_INIT := by
            rw [hregs8 .x2 (by decide), hregs_s4_s7 .x2 (by decide), hs4_sp]
          have hs8_18 : s8.getReg .x18 = BitVec.ofNat 64 tree := by
            rw [hregs8 .x18 (by decide), hregs_s4_s7 .x18 (by decide), hs4_18]
          have hs8_19 : s8.getReg .x19 = BitVec.ofNat 64 hl := by
            rw [hregs8 .x19 (by decide), hregs_s4_s7 .x19 (by decide), hs4_19]
          have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 l := by
            rw [hregs8 .x22 (by decide), hregs_s4_s7 .x22 (by decide), hs4_22]
          have hs8_23 : s8.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) := by
            rw [hregs8 .x23 (by decide), hregs_s4_s7 .x23 (by decide), hs4_23]
          have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (htSigBase l) := by
            rw [hregs8 .x27 (by decide), hregs_s4_s7 .x27 (by decide), hs4_27]
          have hsig8 : SigPrefixInv skSeed r ctrFts (htSigBase (l + 1)) WCT_K (l + 1)
              (sigNodes ++ chainsL ++ authL) wctAuthHi (htAuthHi ++ packAuthHi authL)
              wctChainHi (htChainHi ++ packChainHi vf chainsL (htHiCap l)) s8 := by
            simp only [treeL, treeAuthHiBase, Bool.false_eq_true, ↓reduceIte] at hlenS hauth8 hsr8
            exact hsig7.after_htBuildTree hllt hodd_vf hlenS hlenA hsaved8 hauth8 hsr8
          have hctr8 : CtrHtTailInv (l + 1) (BitVec.ofNat 23 ctrL :: ctrs) s8 :=
            hctr7.of_sigRegionPreserved hsr8
              (by simp only [treeL, Bool.false_eq_true, ↓reduceIte]; exact htSigBase_bound l hllt)
              (by unfold D_LAYERS at hllt ⊢; omega)
          -- 7. sgBlkHtPost0 (5) + optional sgBlkHtPost1 (1) + sgBlkHtPost2 (5) -> 10 or 11 steps
          have hstP0 : Steps signImage s8 5 5 _ :=
            symRun_reloc sgSymHtPost0 sgIndepHtPost0 hsubPost0 s8 hpc8' trivial
          set s8a := sgSymHtPost0.res.st.toState s8
            (sgSymHtPost0.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 243) - 0x1000#64))
          have hregs8a : RegsPreserved [.x5, .x6, .x27] s8 s8a := SymState.regsPreserved sgPresHtPost0 s8 _
          have hmem8a : ∀ a, s8a.getMem a = s8.getMem a := SymState.memEq_of_nil sgMemNilHtPost0 s8 _
          have hStepHC : ∃ (kHC : Nat) (s8b : MachineState),
              kHC ≤ 1 ∧ Steps signImage s8a kHC kHC s8b ∧
              s8b.pc = SG_PC_sht_hc_ok ∧
              s8b.getReg .x6 = BitVec.ofNat 64 (htHiCap l) ∧
              RegsPreserved [.x6] s8a s8b ∧
              RegsPreserved [.x5, .x6, .x27] s8 s8b ∧
              (∀ a, s8b.getMem a = s8.getMem a) := by
            by_cases hl3 : l < 3
            · have hpc8a : s8a.pc = SG_PC_sht_hc_ok := by
                simp only [s8a, SymState.toState_pc, sgSymHtPost0.res, E.eval, CmpOp.eval, hs8_22, hslt3, hl3,
                  decide_true, ↓reduceIte]
                decide
              exact ⟨0, s8a, by omega, Steps.refl _, hpc8a,
                by simp [s8a, sgSymHtPost0.res, RegFile.get, E.eval, htHiCap, hl3],
                RegsPreserved.refl _ _, hregs8a, hmem8a⟩
            · have hpc8a : s8a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 248) := by
                simp only [s8a, SymState.toState_pc, sgSymHtPost0.res, E.eval, CmpOp.eval, hs8_22, hslt3, hl3,
                  decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 243)) 0x14#64
              have hstP1 : Steps signImage s8a 1 1 _ :=
                symRun_reloc sgSymHtPost1 sgIndepHtPost1 hsubPost1 s8a hpc8a trivial
              set s8b := sgSymHtPost1.res.st.toState s8a
                (sgSymHtPost1.res.pc.eval s8a + (0x1000#64 + BitVec.ofNat 64 (4 * 248) - 0x1000#64))
              have hrP1 : RegsPreserved [.x6] s8a s8b := SymState.regsPreserved sgPresHtPost1 s8a _
              refine ⟨1, s8b, le_rfl, hstP1, ?_, ?_, hrP1,
                hregs8a.trans hrP1 (fun _ h => h) (by decide),
                fun a => (SymState.memEq_of_nil sgMemNilHtPost1 s8a _ a).trans (hmem8a a)⟩
              · simp only [s8b, SymState.toState_pc, sgSymHtPost1.res, E.eval]; decide
              · simp [s8b, sgSymHtPost1.res, RegFile.get, E.eval, htHiCap, hl3]
          obtain ⟨kHC, s8b, hkHC, hstP1, hpc8b, hs8b_6, hregs8ab, hregs8b, hmem8b⟩ := hStepHC
          have hstP2 : Steps signImage s8b 5 5 _ :=
            symRun_reloc sgSymHtPost2 sgIndepHtPost2 hsubPost2 s8b hpc8b trivial
          set s9 := sgSymHtPost2.res.st.toState s8b
            (sgSymHtPost2.res.pc.eval s8b + (SG_PC_sht_hc_ok - 0x1000#64))
          have hregs9 : RegsPreserved [.x5, .x22, .x23, .x26] s8b s9 := SymState.regsPreserved sgPresHtPost2 s8b _
          have hmem9 : ∀ a, s9.getMem a = s8.getMem a := fun a =>
            (SymState.memEq_of_nil sgMemNilHtPost2 s8b _ a).trans (hmem8b a)
          have hStepPost : Steps signImage s8 (5 + kHC + 5) (5 + kHC + 5) s9 :=
            Steps.of_eq ((hstP0.trans hstP1).trans hstP2) (by omega) (by omega)
          have hlow9 : LowMemEq s8 s9 := fun a _ => hmem9 a
          have hsig9 : SigPrefixInv skSeed r ctrFts (htSigBase (l + 1)) WCT_K (l + 1)
              (sigNodes ++ chainsL ++ authL) wctAuthHi (htAuthHi ++ packAuthHi authL)
              wctChainHi (htChainHi ++ packChainHi vf chainsL (htHiCap l)) s9 :=
            hsig8.of_lowMemEq hlow9 (by rw [← htSigBase_step l hllt]; exact htSigBase_bound l hllt)
              le_rfl (by unfold D_LAYERS at hllt ⊢; omega)
          have hctr9 : CtrHtTailInv (l + 1) (BitVec.ofNat 23 ctrL :: ctrs) s9 :=
            hctr8.of_lowMemEq hlow9 (by unfold D_LAYERS at hllt ⊢; omega)
          have hs8b_22 : s8b.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs8b .x22 (by decide), hs8_22]
          have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 5#64 = decide (l + 1 < 5) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
            exact bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
          cases rem' with
          | zero =>
            have hl5 : l + 1 = 5 := by unfold D_LAYERS at hlrem; omega
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 254) := by
              simp only [s9, SymState.toState_pc, sgSymHtPost2.res, E.eval, CmpOp.eval, BinOp.eval,
                hs8b_22, hslt, hl5, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc0 SG_PC_sht_hc_ok 0x14#64
            rw [signHtLoop_zero]
            refine (SimRun.of_steps_val
              (some (sigNodes ++ chainsL ++ authL, htAuthHi ++ packAuthHi authL,
                htChainHi ++ packChainHi vf chainsL (htHiCap l),
                (BitVec.ofNat 23 ctrL :: ctrs).reverse)) hStepPost).conseq
              (m₂ := 11 + HT_ITER_STEPS * 0) (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            have hsig_tot : SigPrefixInv skSeed r ctrFts TOTAL_NODES WCT_K D_LAYERS
                (sigNodes ++ chainsL ++ authL) wctAuthHi (htAuthHi ++ packAuthHi authL)
                wctChainHi (htChainHi ++ packChainHi vf chainsL (htHiCap l)) s9 := by
              simpa [hl5, htSigBase, TOTAL_NODES, D_LAYERS] using hsig9
            have hlen_rev : (BitVec.ofNat 23 ctrL :: ctrs).reverse.length = D_LAYERS := by
              rw [List.length_reverse, hctr9.hlen, hl5]; rfl
            refine ⟨by dsimp; omega, by dsimp; omega, hpc9, hsig_tot, hlen_rev, fun lFin b hb => ?_⟩
            have hlt_rev : lFin.val < (BitVec.ofNat 23 ctrL :: ctrs).reverse.length := by
              rw [hlen_rev]; exact lFin.isLt
            simp only [List.getD, List.getElem?_eq_getElem hlt_rev, Option.getD_some]
            exact hctr9.hbits lFin.val (by unfold D_LAYERS at hlrem; have := lFin.isLt; omega) b hb
          | succ rem'' =>
            have hlt5 : l + 1 < 5 := by unfold D_LAYERS at hlrem; omega
            have hpc9 : s9.pc = SG_PC_sign_ht_loop := by
              simp only [s9, SymState.toState_pc, sgSymHtPost2.res, E.eval, CmpOp.eval, BinOp.eval,
                hs8b_22, hslt, hlt5, decide_true, ↓reduceIte]
              decide
            have htree_lt : tree < 2 ^ 43 := lt_of_le_of_lt (Nat.div_le_self remPos _) hremPos
            have hs9_27 : s9.getReg .x27 = BitVec.ofNat 64 (htSigBase (l + 1)) := by
              rw [hregs9 .x27 (by decide), hregs8ab .x27 (by decide)]
              simp only [s8a, SymState.toState_getReg, sgSymHtPost0.res, RegFile.get, E.eval, BinOp.eval,
                hs8_27, hs8_19, show (20#64 : Word) = BitVec.ofNat 64 HT_L by rfl, bv_ofNat_add]
              rw [htSigBase_step l hllt]
            have hs9_23 : s9.getReg .x23 = BitVec.ofNat 64 (htChainHiBase (l + 1)) := by
              simp only [s9, SymState.toState_getReg, sgSymHtPost2.res, RegFile.get, E.eval, BinOp.eval,
                hregs8b .x23 (by decide), hs8_23, hs8b_6, bv_ofNat_add]
              rw [htChainHiBase_step l hllt]
            have hrec := ih (l + 1) tree nextRoot (sigNodes ++ chainsL ++ authL)
              (htAuthHi ++ packAuthHi authL) (htChainHi ++ packChainHi vf chainsL (htHiCap l))
              (BitVec.ofNat 23 ctrL :: ctrs) s9 (by omega) (by omega) htree_lt hpc9
              (by rw [hregs9 .x2 (by decide), hregs8b .x2 (by decide), hs8_sp])
              (by simp only [s9, SymState.toState_getReg, sgSymHtPost2.res, RegFile.get, E.eval, BinOp.eval,
                    hs8b_22, bv_ofNat_add])
              hs9_23
              (by simp [s9, sgSymHtPost2.res, RegFile.get, E.eval, hregs8b .x18 (by decide), hs8_18])
              hs9_27
              ⟨by rw [hmem9, hhout8.1], by rw [hmem9, hhout8.2.1],
               by rw [hmem9, hhout8.2.2.1], by rw [hmem9, hhout8.2.2.2]⟩
              hsig9 hctr9
            refine (SimRun.steps_then hStepPost hrec).conseq (m₂ := 11 + HT_ITER_STEPS * (rem'' + 1)) (by omega) ?_
            rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
            exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := 29 + 15600000 + HT_ITER_STEPS * rem') (ht_bt_step_bound hhl_rng) ?_
        rintro t res c ⟨s8, resBt, cBt, cTail, ⟨cB, ⟨_, _, _, _, _, _, _, hcyB⟩, hstB, rfl⟩, _,
          ⟨hstT, hcyT, hmatch⟩, _, rfl⟩ _
        exact ⟨ht_bt_cost_steps hhl_rng hstB hstT, ht_bt_cost_cycles hhl_rng hcyB hcyT, hmatch⟩)).conseq
      (m₂ := HT_ITER_STEPS * (rem' + 1)) (ht_iter_step_bound hkH hkV) ?_
    rintro t res cost ⟨s4, found, c1, c2, ⟨cW, ⟨hstW, hcyW, _⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    exact ⟨ht_iter_cost_steps hkH hkV hstW hst2, ht_iter_cost_cycles hkH hkV hcyW hcy2, hmatch⟩

/-! ============================================================================
    SECTION 9: Master Lockstep Simulation (`sign_execSim`) & Certificate Theorems
    ============================================================================ -/

private def SIGN_MAX_STEPS : Nat := 10500000000

/-- Free-initial-state `SimRun` for the complete `sign` program (keeps `initialState` out of the proof). -/
private theorem sign_simRun_aux (sk : SecretKey) (msg : Message) (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hskPrf₀ : s₀.getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧
               s₀.getMem 8#64 = (skPrfOf sk).extractLsb' 64 64)
    (hskSeed₀ : s₀.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
                s₀.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hzero₀ : ∀ a : Word, 80 ≤ a.toNat → s₀.getMem a = 0#64) :
    SimRun signImage s₀ (signIdeal (sk, msg)) SIGN_MAX_STEPS
      (fun t idealOut cost =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
        cost.cycles + 1 < CYCLE_LIMIT) := by
  have hsubPrfPre : CodeAt signImage 0x1000#64 sgBlkPrfPre := by
    simpa [sgBlkPrfPre] using CodeAt.sub codeAt_signTop 0 21 (by rw [signTopCode_len]; decide)
  have hsubPrfPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 22)) sgBlkPrfPost :=
    CodeAt.sub codeAt_signTop 22 12 (by rw [signTopCode_len]; decide)
  have hsubOkHMsg : CodeAt signImage SG_PC_sign_hmsg_ok sgBlkHMsgOk := by
    simpa [sgBlkHMsgOk, SG_PC_sign_hmsg_ok] using
      CodeAt.sub codeAt_signTop 50 12 (by rw [signTopCode_len]; decide)
  have hsubWctInit : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 63)) sgBlkWctInit :=
    CodeAt.sub codeAt_signTop 63 4 (by rw [signTopCode_len]; decide)
  have hsubOk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 254)) sgBlkOk :=
    CodeAt.sub codeAt_signTop 254 2 (by rw [signTopCode_len]; decide)
  have hecallPrf_code : signTopCode[21]? = some 0x00000073#32 := rfl
  have hjal_bwc1_code : signTopCode[62]? = some 0x390000ef#32 := rfl
  have hecallOk_code  : signTopCode[256]? = some 0x00000073#32 := rfl
  -- ===== Phase 1: PRF_msg(skPrf, msg) -> HOUT =====
  have hstPrfPre : Steps signImage s₀ 21 21 _ :=
    symRun_reloc sgSymPrfPre sgIndepPrfPre hsubPrfPre s₀ hpc₀ trivial
  set s3 := sgSymPrfPre.res.st.toState s₀ (sgSymPrfPre.res.pc.eval s₀ + (0x1000#64 - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s₀ s3 :=
    SymState.regsPreserved sgPresPrfPre s₀ _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 21) := by
    simp only [s3, SymState.toState_pc, sgSymPrfPre.res, E.eval]
    exact bv_reloc_pc0 0x1000#64 0x54#64
  have hmem3_out : MemEqOutside [(0x1000, 0x1040)] s₀ s3 := by
    intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64, 0x1030#64, 0x1038#64] : List Word),
        a ≠ k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at h1; simp at h1)
    simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval]
    simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
          hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
          hne 0x1030#64 (by simp), hne 0x1038#64 (by simp)]
  have hs3_5 : s3.getReg .x5 = 0#64 := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_6 : s3.getReg .x6 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcallPrf : fetch signImage s3 = some (.base .ECALL) := by
    rw [top_fetch_eq 21 _ hecallPrf_code s3 hpc3, decode_ecall]
  have hvalidPrf : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hs3_msg : ∀ k < 4, s3.getMem (ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * k)) = msg.extractLsb' (64 * k) 64 := by
    intro k hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 0) = 0x1018#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 1) = 0x1020#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 2) = 0x1028#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 3) = 0x1030#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
  have hs3_z56 : s3.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hqueryPrf : hashInput s3 = wirePrfMsg (skPrfOf sk) msg := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_10 hs3_11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG]
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ↓reduceIte]
      exact hskPrf₀.1
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ↓reduceIte]
      exact hskPrf₀.2
    · simpa using hs3_msg 0 (by decide)
    · simpa using hs3_msg 1 (by decide)
    · simpa using hs3_msg 2 (by decide)
    · simpa using hs3_msg 3 (by decide)
    · exact hs3_z56
  have hPrfRun := SimRun.steps_then hstPrfPre (SimRun.of_hash hfEcallPrf hs3_5 hvalidPrf hqueryPrf)
  rw [signIdeal_eq]
  refine (SimRun.bind hPrfRun
    (m₂ := 10400000000)
    (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
      c.cycles ≤ 26000000000)
    (fun sHash rAns cPrf ⟨cP, ⟨hsH, hcP⟩, _, _⟩ _ => by
    subst hsH
    generalize hr_def : rAns.extractLsb' 0 128 = r
    have hr_lo0 : rAns.extractLsb' 0 64 = r.extractLsb' 0 64 := by
      rw [← hr_def]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hr_lo1 : rAns.extractLsb' 64 64 = r.extractLsb' 64 64 := by
      rw [← hr_def]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hpcH : (writeHash s3 rAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 22) := by
      rw [writeHash_pc, hpc3, BitVec.add_assoc]; rfl
    have hwOut := writeHash_getMem_words s3 rAns
    rw [hs3_12] at hwOut
    have hsH_6 : (writeHash s3 rAns).getReg .x6 = ADDR_HBUF := by rw [writeHash_getReg, hs3_6]
    have hoblPost : sgSymPrfPost.res.obligs (writeHash s3 rAns) := by
      simp [Result.obligs, sgSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsH_6, ADDR_HBUF]
      decide
    -- sgBlkPrfPost (12 steps): store R to 0x50, 0x58 and HBUF+8, HBUF+16; init loop regs
    have hstPrfPost : Steps signImage (writeHash s3 rAns) 12 12 _ :=
      symRun_reloc sgSymPrfPost sgIndepPrfPost hsubPrfPost (writeHash s3 rAns) hpcH hoblPost
    set s4 := sgSymPrfPost.res.st.toState (writeHash s3 rAns)
      (sgSymPrfPost.res.pc.eval (writeHash s3 rAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
    have hregs4 : RegsPreserved [.x7, .x8, .x9, .x18, .x28, .x29] (writeHash s3 rAns) s4 :=
      SymState.regsPreserved sgPresPrfPost _ _
    have hpc4 : s4.pc = SG_PC_sign_hmsg_loop := by
      simp only [s4, SymState.toState_pc, sgSymPrfPost.res, E.eval]; decide
    have hmem4_out : MemEqOutside [(0x0050, 0x0060), (0x1008, 0x1018)] (writeHash s3 rAns) s4 := by
      intro a ha
      have h0 := ha (0x0050, 0x0060) (by simp)
      have h1 := ha (0x1008, 0x1018) (by simp)
      have hne50 : a ≠ 0x50#64 := by intro h; rw [h] at h0; simp at h0
      have hne58 : a ≠ 0x58#64 := by intro h; rw [h] at h0; simp at h0
      have hne1008 : a ≠ 0x1008#64 := by intro h; rw [h] at h1; simp at h1
      have hne1010 : a ≠ 0x1010#64 := by intro h; rw [h] at h1; simp at h1
      simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval, hsH_6, ADDR_HBUF]
      simp [hne50, hne58, hne1008, hne1010]
    have hmem_s0_s4 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220)] s₀ s4 := by
      intro a ha
      have h0 := ha (0x0050, 0x0060) (by simp)
      have h1 := ha (0x1000, 0x1040) (by simp)
      have h2 := ha (0x1200, 0x1220) (by simp)
      rw [hmem4_out a (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl; exact h0; omega),
          writeHash_getMem_ne s3 rAns a
            (by rw [hs3_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs3_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs3_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hs3_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmem3_out a (fun rng hrng => by simp at hrng; subst hrng; exact h1)]
    have htail4 : HbufHMsgTail r msg s4 := by
      have hkeep_hbuf : ∀ off : Word, off ∈ ([24#64, 32#64, 40#64, 48#64, 56#64] : List Word) →
          s4.getMem (ADDR_HBUF + off) = s3.getMem (ADDR_HBUF + off) := fun off hoff => by
        rw [hmem4_out, writeHash_getMem_ne s3 rAns]
        · rw [hs3_12]; simp at hoff; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [hs3_12]; simp at hoff; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [hs3_12]; simp at hoff; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
        · rw [hs3_12]; simp at hoff; rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
        · intro rng hrng; simp at hoff hrng
          rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
            (rcases hrng with rfl | rfl <;> simp [ADDR_HBUF])
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
          hsH_6, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
        rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hwOut.1, hr_lo0]
      · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
          hsH_6, ADDR_HBUF, BitVec.reduceAdd, ↓reduceIte]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hwOut.2.1, hr_lo1]
      · rw [hkeep_hbuf 24#64 (by simp)]; simpa using hs3_msg 0 (by decide)
      · rw [hkeep_hbuf 32#64 (by simp)]; simpa using hs3_msg 1 (by decide)
      · rw [hkeep_hbuf 40#64 (by simp)]; simpa using hs3_msg 2 (by decide)
      · rw [hkeep_hbuf 48#64 (by simp)]; simpa using hs3_msg 3 (by decide)
      · rw [hkeep_hbuf 56#64 (by simp)]; exact hs3_z56
    have hs4_r0 : s4.getMem (BitVec.ofNat 64 LAYOUT_SIG) = r.extractLsb' 0 64 := by
      rw [show BitVec.ofNat 64 LAYOUT_SIG = 0x50#64 by decide]
      simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
        hsH_6, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
      rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hwOut.1, hr_lo0]
    have hs4_r1 : s4.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = r.extractLsb' 64 64 := by
      rw [show BitVec.ofNat 64 (LAYOUT_SIG + 8) = 0x58#64 by decide]
      simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
        hsH_6, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
      rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hwOut.2.1, hr_lo1]
    have hs4_sk0 : s4.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 := by
      rw [hmem_s0_s4 16#64 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
          hskSeed₀.1]
    have hs4_sk1 : s4.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
      rw [hmem_s0_s4 24#64 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
          hskSeed₀.2]
    have hs4_tailZero : ∀ a : Word, 0x0D90 ≤ a.toNat → a.toNat < 0x0DB0 → s4.getByte a = 0#8 := by
      intro a hlo hhi
      unfold MachineState.getByte
      have hal_rng : 80 ≤ (alignToDword a).toNat ∧ (alignToDword a).toNat < 0x1000 := by
        rw [alignToDword_toNat]; omega
      rw [hmem_s0_s4 (alignToDword a) (fun rng hrng => by
            simp at hrng; rcases hrng with rfl | rfl | rfl <;> (rw [alignToDword_toNat]; omega)),
          hzero₀ (alignToDword a) hal_rng.1]
      simp [extractByte]
    -- ===== Phase 2: Search H_msg(ctr_fts, R, msg) =====
    have hHMsgRun := SimRun.steps_then hstPrfPost
      (signHMsg_loop s4 r msg M_FTS 0 s4
        (by unfold M_FTS; omega) (Nat.zero_add M_FTS) hpc4
        (by rw [hregs4 .x2 (by decide), writeHash_getReg, hregs3 .x2 (by decide), hsp₀])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, M_FTS])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, ADDR_HBUF])
        htail4 (LowMemEq.refl s4))
    refine (SimRun.bind hHMsgRun
      (m₂ := 8800000000)
      (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
        c.cycles ≤ 20000000000)
      (fun s5 found cHM ⟨cM, ⟨hstM, hcyM, hmatch5⟩, _, _⟩ _ => by
      cases found with
      | none =>
        refine (signFail_simRun s5 hmatch5).conseq (m₂ := 8800000000) (by omega) ?_
        rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by dsimp; omega⟩
      | some fpair =>
        rcases fpair with ⟨ctrFts, posBv, coords⟩
        rcases hmatch5 with ⟨mAns, hctrFts_lt, hposBv, hcoords, hpc5, hsp5, hs5_8, hlow5, hdig5⟩
        have hpos_lt : posBv.toNat < 2 ^ 43 := posBv.isLt
        have hctr_lt25 : ctrFts < 2 ^ 25 := lt_trans hctrFts_lt (by unfold M_FTS; omega)
        -- ===== Phase 2b: sgBlkHMsgOk (12) + jal build_wct_cnt Shape A + sgBlkWctInit (4) =====
        have hstOkHMsg : Steps signImage s5 12 12 _ :=
          symRun_reloc sgSymHMsgOk sgIndepHMsgOk hsubOkHMsg s5 hpc5 trivial
        set s6 := sgSymHMsgOk.res.st.toState s5 (sgSymHMsgOk.res.pc.eval s5 + (SG_PC_sign_hmsg_ok - 0x1000#64))
        have hregs6 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x26, .x28, .x29] s5 s6 :=
          SymState.regsPreserved sgPresHMsgOk s5 _
        have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 62) := by
          simp only [s6, SymState.toState_pc, sgSymHMsgOk.res, E.eval]
          exact bv_reloc_pc0 SG_PC_sign_hmsg_ok 0x30#64
        have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
          have hsh2 : (2#64 : Word).toNat % 64 = 2 := rfl
          have hsh21 : (21#64 : Word).toNat % 64 = 21 := rfl
          simp only [s6, SymState.toState_getReg, sgSymHMsgOk.res, RegFile.get, E.eval, BinOp.eval,
            hsh2, hsh21, hposBv, show (0x1240#64 : Word) = ADDR_DIG by rfl]
          have hd0 := hdig5 0 (by decide)
          simp only [Nat.mul_zero, BitVec.add_zero] at hd0
          rw [hd0]; exact hmsg_pos_extract mAns
        have hmem5_6_ne : ∀ a : Word, a ≠ 0xDA8#64 → s6.getMem a = s5.getMem a := fun a hne => by
          simp only [s6, SymState.toState_getMem, sgSymHMsgOk.res, memEval, Addr.eval, E.eval, hne, ↓reduceIte]
        have hmem6_da8 : s6.getMem 0xDA8#64 = BitVec.ofNat 64 ctrFts <<< 39 := by
          have hsh39 : (39#64 : Word).toNat % 64 = 39 := rfl
          simp only [s6, SymState.toState_getMem, sgSymHMsgOk.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hs5_8, hsh39, ↓reduceIte]
        -- jal ra, build_wct_cnt (Shape A: wc=32, lc=4, vc=43)
        have hfJalBwc1 : fetch signImage s6 = some (.base (.JAL .x1 0x390#21)) := by
          rw [top_fetch_eq 62 _ hjal_bwc1_code s6 hpc6, decode_jal_bwc1]
        have hstJalBwc1 := Steps.of_jal_ra hfJalBwc1
        set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x390#21)
        have hpc6a : s6a.pc = SG_PC_build_wct_cnt := by
          change s6.pc + signExtend21 0x390#21 = _; rw [hpc6]; decide
        have hs6a_ra : s6a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 63) := by
          dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
        obtain ⟨kBwc1, s7, hkBwc1, hstBwc1, hpc7, hcnt7, hregs7, hmem7⟩ :=
          buildWctCnt_spec codeAt_buildWctCnt_sign WCT_WC_A WCT_LC_A WCT_VC_A
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (fun m hm sum hs => dpBounded_wctA_lt hm hs) s6a hpc6a
            (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s6, sgSymHMsgOk.res, RegFile.get, E.eval, WCT_LC_A])
            (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s6, sgSymHMsgOk.res, RegFile.get, E.eval, WCT_VC_A])
            (by dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s6, sgSymHMsgOk.res, RegFile.get, E.eval, WCT_WC_A])
        have hpc7' : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 63) := by rw [hpc7, hs6a_ra]; decide
        -- sgBlkWctInit (4 steps -> SG_PC_sign_wct_loop)
        have hstWctInit : Steps signImage s7 4 4 _ :=
          symRun_reloc sgSymWctInit sgIndepWctInit hsubWctInit s7 hpc7' trivial
        set s8 := sgSymWctInit.res.st.toState s7
          (sgSymWctInit.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
        have hregs8 : RegsPreserved [.x21, .x22, .x23, .x27] s7 s8 := SymState.regsPreserved sgPresWctInit s7 _
        have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil sgMemNilWctInit s7 _
        have hpc8 : s8.pc = SG_PC_sign_wct_loop := by
          simp only [s8, SymState.toState_pc, sgSymWctInit.res, E.eval]; decide
        have hlow6_8 : LowMemEq s6 s8 := fun a ha => by
          rw [hmem8 a, hmem7 a (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; left; omega)]
          dsimp only [s6a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
        have hregs6_6a : RegsPreserved [.x1] s6 s6a :=
          (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hregs6_7 : RegsPreserved [.x1, .x5, .x6, .x7, .x28, .x29, .x30, .x31] s6 s7 :=
          hregs6_6a.trans hregs7 (by decide) (by decide)
        have hsp8 : s8.getReg .x2 = SP_INIT := by
          rw [hregs8 .x2 (by decide), hregs6_7 .x2 (by decide), hregs6 .x2 (by decide), hsp5]
        have hs8_26 : s8.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
          rw [hregs8 .x26 (by decide), hregs6_7 .x26 (by decide), hs6_26]
        have hdig8 : DigValid mAns s8 := fun k hk => by
          rw [hmem8, hmem7 _ (fun rng hrng => by
            simp [buildWctCntMem] at hrng; subst hrng; left
            rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]; omega)]
          dsimp only [s6a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
          rw [hmem5_6_ne _ (by
            rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add]
            intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_small (by omega)] at this; simp at this; omega)]
          exact hdig5 k hk
        have hcnt8 : WctCntTableValid (wctWc 0) (wctLc 0) (wctVc 0) s8 := fun m hm sum hs => by
          unfold MachineState.getHalfword; rw [hmem8]
          exact hcnt7 m hm sum hs
        have htailZero6 : ∀ idx < 231, SigHiBitAt s6 idx false := by
          intro idx hlt
          have htoNat : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat = LAYOUT_SIG + OFF_HI + idx / 8 :=
            bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)
          unfold SigHiBitAt MachineState.getByte
          by_cases hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) = 0xDA8#64
          · rw [hal, hmem6_da8, extractByte_getLsbD]
            have hlt39 : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) * 8 + idx % 8 < 39 := by
              have h1 := alignToDword_add_byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))
              rw [hal, htoNat] at h1
              have hda8 : (0xDA8#64 : Word).toNat = 0xDA8 := rfl
              rw [hda8] at h1
              simp [LAYOUT_SIG, OFF_HI] at h1 ⊢; omega
            have hmod8 : idx % 8 < 8 := Nat.mod_lt idx (by decide)
            simp [hmod8, BitVec.getLsbD_shiftLeft, hlt39]
          · rw [hmem5_6_ne _ hal]
            have hlow_al : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).toNat < 0x1000 := by
              rw [alignToDword_toNat, htoNat]; simp [LAYOUT_SIG, OFF_HI]; omega
            rw [hlow5 _ hlow_al]
            have hb4 : s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) = 0#8 :=
              hs4_tailZero _ (by rw [htoNat]; simp [LAYOUT_SIG, OFF_HI])
                (by rw [htoNat]; simp [LAYOUT_SIG, OFF_HI]; omega)
            unfold MachineState.getByte at hb4
            rw [hb4]; simp
        have hfts6 : ∀ b < 25, SigHiBitAt s6 (231 + b) ((BitVec.ofNat 25 ctrFts).getLsbD b) := by
          intro b hb
          have htoNat : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + b) / 8)).toNat =
              LAYOUT_SIG + OFF_HI + (231 + b) / 8 :=
            bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)
          have hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + b) / 8)) = 0xDA8#64 := by
            apply BitVec.eq_of_toNat_eq
            rw [alignToDword_toNat, htoNat]
            have hda8 : (0xDA8#64 : Word).toNat = 0xDA8 := rfl
            rw [hda8]; simp [LAYOUT_SIG, OFF_HI]; omega
          have hbo : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + b) / 8)) * 8 + (231 + b) % 8 = 39 + b := by
            have h1 := alignToDword_add_byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + b) / 8))
            rw [hal, htoNat] at h1
            have hda8 : (0xDA8#64 : Word).toNat = 0xDA8 := rfl
            rw [hda8] at h1
            simp [LAYOUT_SIG, OFF_HI] at h1 ⊢; omega
          unfold SigHiBitAt MachineState.getByte
          rw [hal, hmem6_da8, extractByte_getLsbD, hbo]
          have hmod8 : (231 + b) % 8 < 8 := Nat.mod_lt _ (by decide)
          simp only [hmod8, decide_true, Bool.true_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
            show 39 + b < 64 by omega, show ¬ (39 + b < 39) by omega, decide_false, Bool.not_false,
            show 39 + b - 39 = b by omega, hb, show b < 64 by omega]
        have hsig6 : SigPrefixInv (skSeedOf sk) r ctrFts 0 0 0 [] [] [] [] [] s6 := {
          hsk0 := by rw [hmem5_6_ne 16#64 (by decide), hlow5 16#64 (by decide), hs4_sk0]
          hsk1 := by rw [hmem5_6_ne 24#64 (by decide), hlow5 24#64 (by decide), hs4_sk1]
          hr0 := by rw [hmem5_6_ne _ (by decide), hlow5 _ (by decide), hs4_r0]
          hr1 := by rw [hmem5_6_ne _ (by decide), hlow5 _ (by decide), hs4_r1]
          hfts := hfts6
          hlenN := rfl
          hnodes := fun _ hi => by cases hi
          hlenWA := rfl
          hWA := fun _ hi => by omega
          hlenHA := rfl
          hHA := fun _ hi => by omega
          hlenWC := rfl
          hWC := fun _ hi => by simp [wctChainHiBase] at hi
          hlenHC := rfl
          hHC := fun _ hi => by simp [htChainHiBase] at hi
          hzeroWA := fun idx _ h2 => htailZero6 idx (by omega)
          hzeroHA := fun idx _ h2 => htailZero6 idx (by omega)
          hzeroWC := fun idx _ h2 => htailZero6 idx (by omega)
          hzeroHC := fun idx _ h2 => htailZero6 idx (by omega)
        }
        have hctr6 : CtrHtTailInv 0 [] s6 :=
          ⟨rfl, fun _ hl => by omega, fun idx _ h2 => htailZero6 idx h2⟩
        have hsig8 : SigPrefixInv (skSeedOf sk) r ctrFts (wctSigBase 0) 0 0 [] [] [] [] [] s8 :=
          hsig6.of_lowMemEq hlow6_8 (by decide) (by decide) (by decide)
        have hctr8 : CtrHtTailInv 0 [] s8 := hctr6.of_lowMemEq hlow6_8 (by decide)
        have hPrepWct : Steps signImage s5 (12 + 1 + kBwc1 + 4) (12 + 1 + kBwc1 + 4) s8 :=
          Steps.of_eq (((hstOkHMsg.trans hstJalBwc1).trans hstBwc1).trans hstWctInit) (by omega) (by omega)
        have hkBwc1_le : kBwc1 ≤ 50000 := by simp [WCT_WC_A, WCT_LC_A, WCT_VC_A] at hkBwc1; omega
        -- ===== Phase 3: WCT-Forest Loop =====
        have hWctRun := SimRun.steps_then hPrepWct
          (signWct_loop (skSeedOf sk) r ctrFts mAns posBv.toNat coords hcoords hpos_lt WCT_K 0 [] [] [] [] s8
            (by decide) (Nat.zero_add WCT_K) rfl hpc8 hsp8
            (by simp [s8, sgSymWctInit.res, RegFile.get, E.eval, wctSigBase])
            (by simp [s8, sgSymWctInit.res, RegFile.get, E.eval])
            (by simp [s8, sgSymWctInit.res, RegFile.get, E.eval, wctChainHiBase])
            hs8_26
            (by simp [s8, sgSymWctInit.res, RegFile.get, E.eval, hiMaskOf])
            hsig8 hctr8 hdig8 (fun _ => hcnt8) (fun k hk => by omega))
        -- ===== Compose Phase 3 >>= (Phase 4 >>= (Phase 5 >>= Phase 6)) =====
        refine (SimRun.bind hWctRun (fun s9 wctRes cWct ⟨cW,
            ⟨hpc9, hsp9, hs9_21, hs9_23, hs9_26, hs9_27, hlenTR, hsig9, hctr9, hfroot9, hstW, hcyW⟩, _, _⟩ _ =>
          let hFrRun := signForestRoot_spec (skSeedOf sk) r ctrFts posBv.toNat
            wctRes.1 wctRes.2.1 wctRes.2.2.1 wctRes.2.2.2
            hpos_lt hlenTR s9 hpc9 hsp9 hs9_21 hs9_23 hs9_26 hs9_27 hsig9 hctr9 hfroot9
          SimRun.bind hFrRun (fun s10 frAns cFr
              ⟨hpc10, hsp10, hs10_22, hs10_23, hs10_26, hs10_27, hhout10, hsig10, hctr10, hcFr⟩ _ =>
            let hHtRun := signHt_loop (skSeedOf sk) r ctrFts wctRes.2.2.1 wctRes.2.2.2
              D_LAYERS 0 posBv.toNat frAns wctRes.2.1 [] [] [] s10
              (by decide) (Nat.zero_add D_LAYERS) hpos_lt hpc10 hsp10 hs10_22 hs10_23 hs10_26 hs10_27
              hhout10 hsig10 hctr10
            SimRun.bind hHtRun
              (m₂ := 2)
              (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
                fetch signImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
                c.cycles ≤ 2)
              (fun s11 htRes cHt ⟨hstHt, hcyHt, hmatch11⟩ _ => by
              cases htRes with
              | none =>
                refine (signFail_simRun s11 hmatch11).conseq (m₂ := 2) le_rfl ?_
                rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
                exact ⟨hf, hx5, by simp [hx10], by dsimp; omega⟩
              | some htPair =>
                rcases htPair with ⟨allNodes, htAuthHi, htChainHi, ctrsHt⟩
                rcases hmatch11 with ⟨hpc11, hsig11, hlenCtrs, hctrBits11⟩
                -- ===== Phase 6: Halt with success (2 steps) =====
                have hstOk : Steps signImage s11 2 2 _ :=
                  symRun_reloc sgSymOk sgIndepOk hsubOk s11 hpc11 trivial
                set s12 := sgSymOk.res.st.toState s11
                  (sgSymOk.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 254) - 0x1000#64))
                have hmem12 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemNilOk s11 _
                have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 256) := by
                  simp only [s12, SymState.toState_pc, sgSymOk.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 254)) 8#64
                set allHi := wctRes.2.2.1 ++ htAuthHi ++ wctRes.2.2.2 ++ htChainHi
                set p : ParsedSig := {
                  r      := r
                  nodeLo := fun k => nodeLo (allNodes.getD k.val 0)
                  hiBits := bitVecOfFn HI_BITS (fun i => allHi.getD i false)
                  ctrsHt := fun l => ctrsHt.getD l.val 0
                  ctrFts := BitVec.ofNat 25 ctrFts
                }
                have hsig12 : SigPrefixInv (skSeedOf sk) r ctrFts TOTAL_NODES WCT_K D_LAYERS
                    allNodes wctRes.2.2.1 htAuthHi wctRes.2.2.2 htChainHi s12 :=
                  hsig11.of_lowMemEq (fun a _ => hmem12 a) le_rfl le_rfl le_rfl
                have hrb : readBuffer s12 LAYOUT_SIG S_BYTES = encodeSig p := by
                  have hfts12 : (s12.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 39 25 = p.ctrFts := by
                    apply BitVec.eq_of_getLsbD_eq; intro i hi
                    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, p]
                    have hgb := hsig12.hfts i hi
                    unfold SigHiBitAt MachineState.getByte at hgb
                    have htoNat : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + i) / 8)).toNat =
                        LAYOUT_SIG + OFF_HI + (231 + i) / 8 :=
                      bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)
                    have hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + i) / 8)) =
                        BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) := by
                      apply BitVec.eq_of_toNat_eq
                      rw [alignToDword_toNat, htoNat, bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_FTS_ALIGN])]
                      simp [LAYOUT_SIG, OFF_HI, OFF_CTR_FTS_ALIGN]; omega
                    have hbo : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + i) / 8)) * 8 + (231 + i) % 8 = 39 + i := by
                      have h1 := alignToDword_add_byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + (231 + i) / 8))
                      rw [hal, htoNat, bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_FTS_ALIGN])] at h1
                      simp [LAYOUT_SIG, OFF_HI, OFF_CTR_FTS_ALIGN] at h1 ⊢; omega
                    rw [hal, extractByte_getLsbD, hbo] at hgb
                    simpa [Nat.mod_lt (231 + i) (by decide : 0 < 8)] using hgb
                  refine readBuffer_eq_encodeSig s12 p hsig12.hr0 hsig12.hr1 ?_ ?_ ?_ hfts12
                  · intro k
                    have hk : k.val < allNodes.length := by rw [hsig12.hlenN]; exact k.isLt
                    have hgd : p.nodeLo k = nodeLo (allNodes[k.val]'hk) := by
                      dsimp only [p]; simp [List.getElem?_eq_getElem hk]
                    rw [hgd]; exact hsig12.hnodes k.val hk
                  · intro k hk
                    dsimp only [p]
                    rw [getLsbD_bitVecOfFn HI_BITS _ k hk]
                    have hlenWA : wctRes.2.2.1.length = 20 := by simpa [WCT_K] using hsig12.hlenWA
                    have hlenHA : htAuthHi.length = 20 := by simpa [D_LAYERS] using hsig12.hlenHA
                    have hlenWC : wctRes.2.2.2.length = 18 := by simpa [WCT_K, wctChainHiBase] using hsig12.hlenWC
                    have hlenHC : htChainHi.length = 58 := by simpa [D_LAYERS, htChainHiBase] using hsig12.hlenHC
                    dsimp only [allHi]
                    by_cases h20 : k < 20
                    · rw [list_getD_append_left _ _ _ _ (by simp [hlenWA, hlenHA, hlenWC]; omega),
                          list_getD_append_left _ _ _ _ (by simp [hlenWA, hlenHA]; omega),
                          list_getD_append_left _ _ _ _ (by omega)]
                      exact hsig12.hWA k (by unfold WCT_K; omega)
                    · by_cases h40 : k < 40
                      · rw [list_getD_append_left _ _ _ _ (by simp [hlenWA, hlenHA, hlenWC]; omega),
                            list_getD_append_left _ _ _ _ (by simp [hlenWA, hlenHA]; omega),
                            list_getD_append_right _ _ _ _ (by omega), hlenWA]
                        have h := hsig12.hHA (k - 20) (by unfold D_LAYERS; omega)
                        rwa [show 20 + (k - 20) = k by omega] at h
                      · by_cases h58 : k < 58
                        · rw [list_getD_append_left _ _ _ _ (by simp [hlenWA, hlenHA, hlenWC]; omega),
                              list_getD_append_right _ _ _ _ (by simp [hlenWA, hlenHA]; omega)]
                          simp only [List.length_append, hlenWA, hlenHA]
                          have h := hsig12.hWC (k - 40) (by simp [WCT_K, wctChainHiBase]; omega)
                          rwa [show 40 + (k - 40) = k by omega] at h
                        · rw [list_getD_append_right _ _ _ _ (by simp [hlenWA, hlenHA, hlenWC]; omega)]
                          simp only [List.length_append, hlenWA, hlenHA, hlenWC]
                          have h := hsig12.hHC (k - 58) (by simp [D_LAYERS, htChainHiBase, HI_BITS] at hk ⊢; omega)
                          rwa [show 58 + (k - 58) = k by omega] at h
                  · intro l b hb
                    dsimp only [p]
                    unfold SigHiBitAt MachineState.getByte; rw [hmem12]
                    exact hctrBits11 l b hb
                refine (SimRun.of_steps_val (some (encodeSig p)) hstOk).conseq le_rfl ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                refine ⟨by rw [top_fetch_eq 256 _ hecallOk_code s12 hpc12, decode_ecall],
                  by simp [s12, sgSymOk.res, RegFile.get, E.eval],
                  by rw [show s12.getReg .x10 = 0#64 by simp [s12, sgSymOk.res, RegFile.get, E.eval]]; simp [hrb],
                  by dsimp; omega⟩)))).conseq
          (m₂ := 8800000000)
          (by unfold WCT_K D_LAYERS WCT_ITER_STEPS HT_ITER_STEPS; omega) ?_
        rintro t idealOut c ⟨s9, wctRes, cWct, cRest,
          ⟨cW, ⟨_, _, _, _, _, _, _, _, _, _, _, hcyW⟩, _, rfl⟩, _,
          ⟨s10, frAns, cFr, cHtOk,
            ⟨_, _, _, _, _, _, _, _, _, hcFr⟩, _,
            ⟨s11, htRes, cHt, cOk,
              ⟨_, hcyHt, _⟩, _,
              ⟨hf, hx5, hout, hcyOk⟩, _, rfl⟩,
            _, rfl⟩,
          _, rfl⟩ _
        refine ⟨hf, hx5, hout, ?_⟩
        rw [hcFr] at *
        simp only [ExecCost.add, WCT_K, D_LAYERS, WCT_ITER_CYCLES, HT_ITER_CYCLES] at hcyW hcyHt ⊢
        omega)).conseq (m₂ := 10400000000) (by simp only [M_FTS]; omega) ?_
    rintro t idealOut c ⟨s5, found, cHM, cTail, ⟨cM, ⟨_, hcyM, _⟩, _, rfl⟩, _,
      ⟨hf, hx5, hout, hcyTail⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add, M_FTS] at hcyM ⊢
    omega)).conseq (m₂ := SIGN_MAX_STEPS) (by simp only [SIGN_MAX_STEPS]; omega) ?_
  rintro t idealOut cost ⟨sHash, rAns, c1, c2, ⟨cP, ⟨_, rfl⟩, _, rfl⟩, _,
    ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩ _
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add, blocks_wirePrfMsg, ORACLE_QUERY_RISCV_CYCLES, CYCLE_LIMIT] at hcy2 ⊢
  omega

/-- Master `SimRun` for the complete `sign` program from `initialState` to the HALT `ecall`. -/
private theorem sign_simRun (input : Input submission.sizes .sign) :
    SimRun signImage (initialState submission .sign input) (signIdeal input) SIGN_MAX_STEPS
      (fun t idealOut cost =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
        cost.cycles + 1 < CYCLE_LIMIT) := by
  rcases input with ⟨sk, msg⟩
  exact sign_simRun_aux sk msg (initialState submission .sign (sk, msg))
    (initialState_sign_pc sk msg) (initialState_sign_sp sk msg)
    (initialState_sign_skPrf sk msg) (initialState_sign_skSeed sk msg)
    (initialState_sign_msg sk msg) (initialState_sign_zero sk msg)

/-- Master exact lockstep simulation theorem for `signImage` under `CYCLE_LIMIT` fuel. -/
theorem sign_execSim (input : Input submission.sizes .sign) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some (readBuffer e.state LAYOUT_SIG S_BYTES) else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles < CYCLE_LIMIT)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input))
      (signIdeal input) := by
  refine (sign_simRun input).halt (by unfold SIGN_MAX_STEPS CYCLE_LIMIT; omega) ?_
  intro t idealOut c ⟨hf, hx5, hout, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-! ### Free-Submission `Submission.run` Bridges (Avoids Kernel Unfolding of `CYCLE_LIMIT`) -/

private theorem evalWithAnswerFn_run_sign_output (h : Hash) (sub : Submission)
    (input : Input sub.sizes .sign) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))
    (evalWithAnswerFn h (sub.run .sign input)).output =
      if e.exit = .success then some (readOutput sub.sizes sub.layout .sign e.state) else none := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_sign_compressions (h : Hash) (sub : Submission)
    (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_sign_cycles (h : Hash) (sub : Submission)
    (input : Input sub.sizes .sign) :
    (evalWithAnswerFn h (sub.run .sign input)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_sign (h : Hash) (sub : Submission) (input : Input sub.sizes .sign) :
    calls h (sub.run .sign input) =
      calls h (Riscv.execute (sub.image .sign) CYCLE_LIMIT (initialState sub .sign input)) := by
  unfold Submission.run
  rw [calls_bind, calls_pure, Nat.add_zero]

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = hashCalls h p := rfl

private theorem readOutput_sign_eq (s : MachineState) :
    readOutput submission.sizes submission.layout .sign s = readBuffer s LAYOUT_SIG S_BYTES := rfl

private theorem calls_ideal_sign (h : Hash) (input : Input submission.sizes .sign) :
    calls h (idealProgram .sign input) = hashCalls h (signIdeal input) :=
  calls_eq_hashCalls h (signIdeal input)

/-! ### Exported `Certificate` Signing Requirements -/

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (signIdeal input) := by
  obtain ⟨hout, _, _⟩ := (sign_execSim input).eval h
  have himg : submission.image .sign = signImage := rfl
  rw [evalWithAnswerFn_run_sign_output h submission input, himg, readOutput_sign_eq]
  exact hout

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (signIdeal input) := by
  obtain ⟨_, hcomp, _⟩ := (sign_execSim input).eval h
  have himg : submission.image .sign = signImage := rfl
  rw [evalWithAnswerFn_run_sign_compressions h submission input, himg]
  exact hcomp

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    calls h (idealProgram .sign input) ≤ calls h (submission.run .sign input) := by
  rw [calls_ideal_sign, calls_run_sign h submission input]
  have himg : submission.image .sign = signImage := rfl
  rw [himg, calls_eq_hashCalls]
  exact le_of_eq ((sign_execSim input).hashCalls_eq h).symm

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  obtain ⟨_, _, hcyc⟩ := (sign_execSim input).eval h
  have himg : submission.image .sign = signImage := rfl
  rw [evalWithAnswerFn_run_sign_cycles h submission input, himg]
  exact hcyc

end ShrincsGolfCandidate.Wct5.Machine.SignProof
