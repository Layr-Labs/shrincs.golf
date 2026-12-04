import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
import ShrincsGolfCandidate.Wct5.Machine.BuildTree
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-!
# RV64IM Verification Proof for `submission.run .sign`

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
    (coords : Fin 5 → Fin 2048 × Fin 8192) (roots sigNodes : List Node) :
    signWctLoop skSeed pos coords 0 roots sigNodes = pure (roots.reverse, sigNodes) := rfl

private theorem signWctLoop_succ (skSeed : BitVec 128) (pos : Nat)
    (coords : Fin 5 → Fin 2048 × Fin 8192) (rem : Nat) (roots sigNodes : List Node)
    (j : Nat) (hj : WCT_K - (rem + 1) = j) (hjlt : j < WCT_K) :
    signWctLoop skSeed pos coords (rem + 1) roots sigNodes =
      (treehashM true skSeed j pos (some (coords ⟨j, hjlt⟩).1.val)
          (some (fun ci => if h : ci < WCT_LC then (wctUnrank (coords ⟨j, hjlt⟩).2 ⟨ci, h⟩).val else 0))
          WCT_HC 0 >>= fun res =>
        signWctLoop skSeed pos coords rem (res.1 :: roots) (sigNodes ++ res.2.2 ++ res.2.1)) := by
  subst hj; rfl

private theorem signHtLoop_zero (skSeed : BitVec 128) (remPos : Nat)
    (curRoot : Node) (sigNodes : List Node) (ctrs : List (BitVec 24)) :
    signHtLoop skSeed 0 remPos curRoot sigNodes ctrs = pure (some (sigNodes, ctrs.reverse)) := rfl

private theorem signHtLoop_succ (skSeed : BitVec 128)
    (rem remPos : Nat) (curRoot : Node) (sigNodes : List Node) (ctrs : List (BitVec 24))
    (l hl leaf tree : Nat)
    (h1 : D_LAYERS - (rem + 1) = l) (h2 : htHeight l = hl)
    (h3 : remPos % 2 ^ hl = leaf) (h4 : remPos / 2 ^ hl = tree) :
    signHtLoop skSeed (rem + 1) remPos curRoot sigNodes ctrs =
      (searchLoop (fun c => wireHWots l tree leaf c curRoot) decodeWots M_WOTS 0 >>= fun found =>
        match found with
        | none => pure none
        | some (ctrL, vHt) =>
            treehashM false skSeed l tree (some leaf)
              (some (fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0)) hl 0 >>= fun res =>
            signHtLoop skSeed rem tree res.1 (sigNodes ++ res.2.2 ++ res.2.1)
              (BitVec.ofNat 24 ctrL :: ctrs)) := by
  subst h4 h3 h2 h1; rfl

private theorem signIdeal_eq (sk : SecretKey) (msg : Message) :
    signIdeal (sk, msg) =
      (hQuery (wirePrfMsg (skPrfOf sk) msg) >>= fun rAns =>
        searchLoop (fun c => wireHMsg c (rAns.extractLsb' 0 128) msg) decodeHMsg M_FTS 0 >>= fun found =>
          match found with
          | none => pure none
          | some (ctrFts, posBv, coords) =>
              signWctLoop (skSeedOf sk) posBv.toNat coords WCT_K [] [] >>= fun wctRes =>
                hQuery (wireForestRoot posBv.toNat wctRes.1) >>= fun frAns =>
                  signHtLoop (skSeedOf sk) D_LAYERS posBv.toNat (ansNode frAns) wctRes.2 [] >>= fun htRes =>
                    match htRes with
                    | none => pure none
                    | some (allNodes, ctrsHt) =>
                        pure (some (encodeSig {
                          r := rAns.extractLsb' 0 128
                          nodes := fun k => allNodes.getD k.val 0
                          ctrFts := BitVec.ofNat 28 ctrFts
                          ctrsHt := fun l => ctrsHt.getD l.val 0 }))) := rfl

attribute [local irreducible] treehashM searchLoop signWctLoop signHtLoop signIdeal

/-! ============================================================================
    SECTION 1: Top-Level Code Slice, `CodeAt`, and Bitvector / Wire Helpers
    ============================================================================ -/

/-- The 207 top-level RV64IM instructions of `signImage` (`0x1000..0x1338`). -/
def signTopCode : List (BitVec 32) := [
  0x3bc000ef#32, 0x00001337#32, 0x00200293#32, 0x00533023#32, 0x00003383#32, 0x00803e03#32,
  0x00733423#32, 0x01c33823#32, 0x03003383#32, 0x00733c23#32, 0x03803383#32, 0x02733023#32,
  0x04003383#32, 0x02733423#32, 0x04803383#32, 0x02733823#32, 0x02033c23#32, 0x00000293#32,
  0x00030513#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x000013b7#32,
  0x20038393#32, 0x0003be03#32, 0x0083be83#32, 0x05c03823#32, 0x05d03c23#32, 0x01c33423#32,
  0x01d33823#32, 0x00000413#32, 0x04c4b4b7#32, 0x40048493#32, 0x00040937#32, 0xfff90913#32,
  0x02041293#32, 0x0032e293#32, 0x00533023#32, 0x00000293#32, 0x00030513#32, 0x04000593#32,
  0x00001637#32, 0x24060613#32, 0x00000073#32, 0x00001e37#32, 0x240e0e13#32, 0x000e3e83#32,
  0x012eff33#32, 0x000f0c63#32, 0x00140413#32, 0xfc9442e3#32, 0x00100293#32, 0x00100513#32,
  0x00000073#32, 0x000012b7#32, 0x01c41313#32, 0xe262bc23#32, 0x006e9d13#32, 0x018d5d13#32,
  0x00000d93#32, 0x00000b13#32, 0x000012b7#32, 0x24828293#32, 0x001b5313#32, 0x00331313#32,
  0x006282b3#32, 0x0002b383#32, 0x001b7313#32, 0x00030463#32, 0x0183d393#32, 0x7ff3fa13#32,
  0x00b3d513#32, 0x00002e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x320000ef#32, 0x00100413#32,
  0x000b0493#32, 0x000d0913#32, 0x00b00993#32, 0x004b1a93#32, 0x42c000ef#32, 0x000012b7#32,
  0x60028293#32, 0x004b1313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x01681333#32,
  0x006dedb3#32, 0x001b0b13#32, 0x00500293#32, 0xf85b42e3#32, 0x00001337#32, 0x60000293#32,
  0x02ad9393#32, 0x0072e2b3#32, 0x00533023#32, 0x01a33423#32, 0x000013b7#32, 0x60038393#32,
  0x0003be03#32, 0x01c33823#32, 0x0083be03#32, 0x01c33c23#32, 0x0103be03#32, 0x03c33023#32,
  0x0183be03#32, 0x03c33423#32, 0x0203be03#32, 0x03c33823#32, 0x0283be03#32, 0x03c33c23#32,
  0x0303be03#32, 0x05c33023#32, 0x0383be03#32, 0x05c33423#32, 0x0403be03#32, 0x05c33823#32,
  0x0483be03#32, 0x05c33c23#32, 0x06033023#32, 0x06033423#32, 0x06033823#32, 0x06033c23#32,
  0x00000293#32, 0x00030513#32, 0x08000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32,
  0x000013b7#32, 0x20038393#32, 0x0003bb83#32, 0x0083bc03#32, 0x0103bc83#32, 0x001cfc93#32,
  0x00000b13#32, 0x05000d93#32, 0x00800993#32, 0x000b1463#32, 0x00800993#32, 0x00100293#32,
  0x013292b3#32, 0xfff28293#32, 0x005d7a33#32, 0x013d5933#32, 0x00001337#32, 0x01233423#32,
  0x01733823#32, 0x01833c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32,
  0x00400493#32, 0x008b1293#32, 0x0054e4b3#32, 0x00ca1293#32, 0x0054e4b3#32, 0x030c9293#32,
  0x0054e4b3#32, 0x00000413#32, 0x00f42ab7#32, 0x400a8a93#32, 0x01841293#32, 0x0054e2b3#32,
  0x00001337#32, 0x00533023#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32,
  0x20060613#32, 0x00000073#32, 0x1f8000ef#32, 0x00051863#32, 0x00140413#32, 0xfd5446e3#32,
  0xe01ff06f#32, 0x000012b7#32, 0xe3f28293#32, 0x001b1313#32, 0x01630333#32, 0x006282b3#32,
  0x00828023#32, 0x00845313#32, 0x006280a3#32, 0x01045313#32, 0x00628123#32, 0x00000413#32,
  0x000b0493#32, 0x000d8a93#32, 0x26c000ef#32, 0x00070b93#32, 0x00078c13#32, 0x00080c93#32,
  0x014d8d93#32, 0x013d8db3#32, 0x00090d13#32, 0x001b0b13#32, 0x00500293#32, 0xf05b42e3#32,
  0x00100293#32, 0x00000513#32, 0x00000073#32
]

set_option maxRecDepth 2000 in
private theorem signTopCode_len : signTopCode.length = 207 := rfl

set_option maxRecDepth 8000 in
private theorem signTopCode_take_eq :
    (signImage.code.drop (((0x1000#64 : Word).toNat - 0x1000) / 4)).take signTopCode.length =
      signTopCode := by
  change (signCode.drop 0).take 207 = signTopCode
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

private theorem nodeHiBit_eq_and1 (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode a)) := by
  rw [nodeHiBit, nodeHi_ansNode]
  have h1 : (a.extractLsb' 128 64 &&& 1#64) = 0#64 ∨ (a.extractLsb' 128 64 &&& 1#64) = 1#64 := by
    cases hb : a.getLsbD 128
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
  have h1eq : (1 : Word) = 1#64 := rfl
  rcases h1 with h0 | h1
  · rw [h1eq, h0]; rfl
  · rw [h1eq, h1]; rfl

private theorem pack_wireHMsg_w0_nat (ctr : Nat) (hctr : ctr < 2 ^ 32) :
    ((BitVec.ofNat 64 ctr <<< 32) ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctr % 2 ^ 32) * 2 ^ 32) := by
  rw [BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
  have hmul : ctr * 2 ^ 32 < 2 ^ 64 := by
    calc ctr * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hctr)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add (by decide : 3 < 2 ^ 32) (by decide) hmul, Nat.mod_eq_of_lt hctr]
  rfl

private theorem hmsg_gate_eq_zero (ans : BitVec 256) :
    ((ans.extractLsb' 0 64) &&& 0x3FFFF#64 = 0#64) ↔ ans.extractLsb' 0 18 = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := congrArg (fun w : Word => w.getLsbD i) h
    have hm : (0x3FFFF#64 : Word).getLsbD i = true := by
      rw [show (0x3FFFF#64 : Word) = BitVec.ofNat 64 (2 ^ 18 - 1) by rfl,
          getLsbD_mask64 18 i (by omega)]
      simp [hi]
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
      Nat.zero_add, show i < 64 by omega, decide_true, Bool.true_and, hm, Bool.and_true] at hb
    simp [hi, hb]
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
      Nat.zero_add, hi, decide_true, Bool.true_and]
    by_cases h16 : i < 18
    · have hb := congrArg (fun v : BitVec 18 => v.getLsbD i) h
      simp only [BitVec.getLsbD_extractLsb', Nat.zero_add, h16, decide_true, Bool.true_and] at hb
      simp [hb]
    · have hm : (0x3FFFF#64 : Word).getLsbD i = false := by
        rw [show (0x3FFFF#64 : Word) = BitVec.ofNat 64 (2 ^ 18 - 1) by rfl,
            getLsbD_mask64 18 i hi]
        simp [h16]
      simp [hm]

private theorem hmsg_pos_extract (ans : BitVec 256) :
    (((ans.extractLsb' 0 64) <<< 6) >>> 24) = BitVec.ofNat 64 (ans.extractLsb' 18 40).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h41 : i < 40
  · have hlt64 : 24 + i < 64 := by omega
    have hnot7 : ¬ (24 + i < 6) := by omega
    have heq : 24 + i - 6 = 18 + i := by omega
    simp only [hlt64, hnot7, heq, show 18 + i < 64 by omega, decide_true, Bool.true_and]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [h41]
  · have hge : ¬ (24 + i < 64) := by omega
    have h0 : Nat.testBit (ans.extractLsb' 18 40).toNat i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (ans.extractLsb' 18 40).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [hge]

private theorem wct_coord_extract (ans : BitVec 256) (j : Fin 5) :
    let word := ans.extractLsb' (64 * (1 + j.val / 2)) 64
    let w := if j.val % 2 = 0 then word else word >>> 24
    (w &&& 0x7FF#64) = BitVec.ofNat 64 (extractWctCoord ans j).1.val ∧
    ((w >>> 11) &&& 0x1FFF#64) = BitVec.ofNat 64 (extractWctCoord ans j).2.val := by
  dsimp only [extractWctCoord]
  have hw_bit : ∀ k, k < 24 →
      (if j.val % 2 = 0 then ans.extractLsb' (64 * (1 + j.val / 2)) 64
       else ans.extractLsb' (64 * (1 + j.val / 2)) 64 >>> 24).getLsbD k =
        ans.getLsbD (64 * (1 + j.val / 2) + 24 * (j.val % 2) + k) := by
    intro k hk
    by_cases hmod : j.val % 2 = 0
    · simp [hmod, show k < 64 by omega]
    · have hmod1 : j.val % 2 = 1 := by omega
      simp [hmod1, show 24 + k < 64 by omega, Nat.add_assoc]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, show (0x7FF#64 : Word) = BitVec.ofNat 64 (2 ^ 11 - 1) by rfl,
        getLsbD_mask64 11 i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h11 : i < 11
    · simp only [h11, decide_true, Bool.and_true]
      rw [hw_bit i (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [h11]
    · simp only [h11, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        show (0x1FFF#64 : Word) = BitVec.ofNat 64 (2 ^ 13 - 1) by rfl,
        getLsbD_mask64 13 i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h13 : i < 13
    · simp only [h13, decide_true, Bool.and_true]
      rw [hw_bit (11 + i) (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [h13, Nat.add_assoc]
    · simp only [h13, decide_false, Bool.and_false]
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

private def packHWotsBase (l leaf : Nat) (curRoot : Node) : Word :=
  (((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
    (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48))

private theorem pack_wireHWots_w0_sign (l leaf ctrL : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    (packHWotsBase l leaf curRoot ||| (BitVec.ofNat 64 ctrL <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctrL % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
  have hb : nodeHiBit curRoot < 2 := by unfold nodeHiBit; split <;> decide
  unfold packHWotsBase
  rw [show ((((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
            (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) ||| (BitVec.ofNat 64 ctrL <<< 24)) =
          ((((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
            (BitVec.ofNat 64 ctrL <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) by
        rw [BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48), ← BitVec.or_assoc]]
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
  have ha4 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctrL * 2 ^ 24 < 2 ^ 48 := by
    calc 4 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctrL * 2 ^ 24
        ≤ 4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 := by gcongr <;> omega
      _ < 2 ^ 48 := by norm_num
  have hb4 : nodeHiBit curRoot * 2 ^ 48 < 2 ^ 64 := by
    calc nodeHiBit curRoot * 2 ^ 48 ≤ 1 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

private theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 40) (hhl : hl ≤ 16) :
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

private theorem bv_truncate32_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate_eq_setWidth, hi]

private theorem bv_shr_truncate8_eq_extract24 (n b : Nat) (hb : b < 3) :
    ((BitVec.ofNat 64 n >>> (8 * b)).truncate 8) = (BitVec.ofNat 24 n).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    show 8 * b + i < 64 by omega, show 8 * b + i < 24 by omega]

private theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a = v := by
  simp only [MachineState.getWord32, MachineState.setWord32, MachineState.getMem_setMem_eq]
  exact extractWord32_replaceWord32_eq _ _ _ (by have := byteOffset_lt_8 a; omega)

private theorem getMem_setWord32_ne (s : MachineState) (a wa : Word) (v : BitVec 32)
    (hne : wa ≠ alignToDword a) :
    (s.setWord32 a v).getMem wa = s.getMem wa := by
  simp [MachineState.setWord32, MachineState.getMem_setMem_ne hne]

private theorem getByte_setWord32_lo4 (s : MachineState) (a : Word) (v : BitVec 32)
    (ha_al : alignToDword a = 0xe38#64) (ha_bo : byteOffset a / 4 = 1)
    (b : Word) (hb : b.toNat < 0xe3c) :
    (s.setWord32 a v).getByte b = s.getByte b := by
  simp only [MachineState.getByte, MachineState.setWord32]
  by_cases hal : alignToDword b = 0xe38#64
  · rw [ha_al, hal, MachineState.getMem_setMem_eq, ha_bo]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbo_lt4 : byteOffset b < 4 := by
      have h1 := alignToDword_add_byteOffset b
      rw [hal] at h1
      have : (0xe38#64 : Word).toNat = 0xe38 := rfl
      omega
    rw [extractByte_getLsbD, extractByte_getLsbD,
        replaceWord32_getLsbD _ 1 v (by decide) (byteOffset b * 8 + i) (by omega)]
    simp [hi, show ¬ (1 * 32 ≤ byteOffset b * 8 + i ∧ byteOffset b * 8 + i < 1 * 32 + 32) by omega]
  · rw [ha_al, MachineState.getMem_setMem_ne hal]

private theorem getMem_setByte_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr : Word) (v : BitVec 8) (a : Word) :
    (s1.setByte addr v).getMem a = (s2.setByte addr v).getMem a := by
  unfold MachineState.setByte
  by_cases he : a = alignToDword addr
  · subst he; simp [MachineState.getMem_setMem_eq, h]
  · simp [MachineState.getMem_setMem_ne he, h]

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl
  interval_cases l <;> rfl

private theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide

private theorem wctSigBase_step (j : Nat) :
    wctSigBase j + WCT_LC + WCT_HC = wctSigBase (j + 1) := by
  unfold wctSigBase WCT_LC WCT_HC; omega

private theorem wctSigBase_bound (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + WCT_HC ≤ TOTAL_NODES := by
  unfold wctSigBase WCT_LC WCT_HC WCT_K TOTAL_NODES at *; omega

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
    SECTION 3: Frame & Signature Memory Invariants
    ============================================================================ -/

private theorem Steps.of_sd {image : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps image s 1 1
      ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

/-- Byte `4 + b` (`b < 3`) of the packed counter dword `ctr << 28` holds `ctr[4 + 8b, 12 + 8b)`. -/
private theorem fts_byte_eq (c b : Nat) (hb : b < 3) :
    extractByte (BitVec.ofNat 64 c <<< 28) (4 + b) = (BitVec.ofNat 28 c).extractLsb' (4 + 8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD]
  have h1 : (4 + b) * 8 + i < 64 := by omega
  have h2 : ¬ ((4 + b) * 8 + i < 28) := by omega
  have h3 : (4 + b) * 8 + i - 28 = 4 + 8 * b + i := by omega
  have h4 : 4 + 8 * b + i < 28 := by omega
  simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, h1, h2, h3, h4]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [h4, show 4 + 8 * b + i < 64 by omega]

/-- Bits `4..7` of byte `3` of `ctr << 28` hold `ctr[0, 4)`. -/
private theorem fts_pad_eq (c j : Nat) (hj : j < 4) :
    (extractByte (BitVec.ofNat 64 c <<< 28) 3).getLsbD (4 + j) = (BitVec.ofNat 28 c).getLsbD j := by
  rw [extractByte_getLsbD]
  have h0 : 4 + j < 8 := by omega
  have h1 : 3 * 8 + (4 + j) < 64 := by omega
  have h2 : ¬ (3 * 8 + (4 + j) < 28) := by omega
  have h3 : 3 * 8 + (4 + j) - 28 = j := by omega
  have h4 : j < 28 := by omega
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, h0, h1, h2, h3, h4]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  simp [h4, show j < 64 by omega]

/-- The low `28` bits of `ctr << 28` are zero. -/
private theorem fts_lo_zero (c k r : Nat) (hr : r < 8) (hlt : k * 8 + r < 28) :
    (extractByte (BitVec.ofNat 64 c <<< 28) k).getLsbD r = false := by
  rw [extractByte_getLsbD]
  simp [BitVec.getLsbD_shiftLeft, hr, hlt]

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

private theorem LowMemEq.getWord32 {s t : MachineState} (h : LowMemEq s t)
    (a : Word) (ha : a.toNat < 0x1000) : t.getWord32 a = s.getWord32 a := by
  unfold MachineState.getWord32
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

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

private theorem wctCntValid_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h1 : WctCntTableValid s) (h2 : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1540 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid t := by
  intro m hm sum hs
  rw [h2.getHalfword hal]
  · exact h1 m hm sum hs
  · intro rng hrng
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by dsimp only [WCT_LC, WCT_VC] at hm hs; omega)]
    rcases hdisj rng hrng with h | h <;> (dsimp only [WCT_LC, WCT_VC] at hm hs; omega)

private theorem wctCntValid_of_memAlignedEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h1 : WctCntTableValid s) (h2 : MemAlignedEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1540 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid t := by
  intro m hm sum hs
  rw [h2.getHalfword hal]
  · exact h1 m hm sum hs
  · intro rng hrng
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by dsimp only [WCT_LC, WCT_VC] at hm hs; omega)]
    rcases hdisj rng hrng with h | h <;> (dsimp only [WCT_LC, WCT_VC] at hm hs; omega)

/-- `HBUF[8..64)` holds `(R, msg, 0)` during `sign_hmsg_loop`. -/
private def HbufHMsgTail (r : BitVec 128) (msg : Message) (s : MachineState) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = r.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 16#64) = r.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 24#64) = msg.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 32#64) = msg.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 40#64) = msg.extractLsb' 128 64 ∧
  s.getMem (ADDR_HBUF + 48#64) = msg.extractLsb' 192 64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

/-- `HBUF[8..64)` holds `(tree, curRoot.lo0, curRoot.lo1, 0, 0, 0, 0)` during `sign_hwots_loop`. -/
private def HbufHWotsTail (tree : Nat) (curRoot : Node) (s : MachineState) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree ∧
  s.getMem (ADDR_HBUF + 16#64) = nodeLo0 curRoot ∧
  s.getMem (ADDR_HBUF + 24#64) = nodeLo1 curRoot ∧
  s.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

/-- Cumulative signature-prefix invariant maintained across WCT and HT tree builds. -/
private structure SigPrefixInv (skSeed r : BitVec 128) (ctrFts nNodes : Nat)
    (sigNodes : List Node) (s : MachineState) : Prop where
  hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64
  hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64
  hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = r.extractLsb' 0 64
  hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = r.extractLsb' 64 64
  hfts : ∀ b < 3, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS + b)) =
    (BitVec.ofNat 28 ctrFts).extractLsb' (4 + 8 * b) 8
  hpad : ∀ j < 4, (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27))).getLsbD (4 + j) =
    (BitVec.ofNat 28 ctrFts).getLsbD j
  hzero : SigHiZero s nNodes TOTAL_NODES
  hlen : sigNodes.length = nNodes
  hnodes : ∀ i (hi : i < sigNodes.length), SigNodeAt s i sigNodes[i]

private theorem SigPrefixInv.of_lowMemEq {skSeed r : BitVec 128} {ctrFts nNodes : Nat}
    {sigNodes : List Node} {s t : MachineState}
    (h : SigPrefixInv skSeed r ctrFts nNodes sigNodes s) (hlm : LowMemEq s t)
    (hn : nNodes ≤ TOTAL_NODES) :
    SigPrefixInv skSeed r ctrFts nNodes sigNodes t where
  hsk0 := by rw [hlm 16#64 (by decide), h.hsk0]
  hsk1 := by rw [hlm 24#64 (by decide), h.hsk1]
  hr0 := by rw [hlm _ (by decide), h.hr0]
  hr1 := by rw [hlm _ (by decide), h.hr1]
  hfts := fun b hb => by
    rw [hlm.getByte _ (by
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)]
      simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)]
    exact h.hfts b hb
  hpad := fun j hj => by rw [hlm.getByte _ (by decide)]; exact h.hpad j hj
  hzero := fun idx hlo hhi => by
    rw [hlm.getByte _ (by
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
      simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
    exact h.hzero idx hlo hhi
  hlen := h.hlen
  hnodes := fun i hi => by
    have := h.hlen
    have hilt : i < TOTAL_NODES := by omega
    have hnd := h.hnodes i hi
    exact ⟨by rw [hlm _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega), hnd.1],
           by rw [hlm _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega), hnd.2.1],
           by rw [hlm.getByte _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega), hnd.2.2]⟩

private theorem SigPrefixInv.of_memEqBelowE50 {skSeed r : BitVec 128} {ctrFts nNodes : Nat}
    {sigNodes : List Node} {s t : MachineState}
    (h : SigPrefixInv skSeed r ctrFts nNodes sigNodes s)
    (hm : ∀ a : Word, a.toNat < 0xe38 → t.getMem a = s.getMem a)
    (hb : ∀ a : Word, a.toNat < 0xe3f → t.getByte a = s.getByte a)
    (hn : nNodes ≤ TOTAL_NODES) :
    SigPrefixInv skSeed r ctrFts nNodes sigNodes t where
  hsk0 := by rw [hm 16#64 (by decide), h.hsk0]
  hsk1 := by rw [hm 24#64 (by decide), h.hsk1]
  hr0 := by rw [hm _ (by decide), h.hr0]
  hr1 := by rw [hm _ (by decide), h.hr1]
  hfts := fun b hb' => by
    rw [hb _ (by
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)]
      simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)]
    exact h.hfts b hb'
  hpad := fun j hj => by rw [hb _ (by decide)]; exact h.hpad j hj
  hzero := fun idx hlo hhi => by
    rw [hb _ (by
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
      simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
    exact h.hzero idx hlo hhi
  hlen := h.hlen
  hnodes := fun i hi => by
    have := h.hlen
    have hilt : i < TOTAL_NODES := by omega
    have hnd := h.hnodes i hi
    exact ⟨by rw [hm _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega), hnd.1],
           by rw [hm _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega), hnd.2.1],
           by rw [hb _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]
              exact hnd.2.2⟩

private theorem SigPrefixInv.after_buildTree {skSeed r : BitVec 128} {ctrFts sigBase L h : Nat}
    {sigNodes chains auth : List Node} {s t : MachineState}
    (hpre : SigPrefixInv skSeed r ctrFts sigBase sigNodes s)
    (hbound : sigBase + L + h ≤ TOTAL_NODES)
    (hlenC : chains.length = L) (hlenA : auth.length = h)
    (hsaved : SavedHolds t sigBase chains) (hauth : AuthHolds t sigBase L auth)
    (hsr : SigRegionPreserved sigBase (sigBase + L + h) s t) :
    SigPrefixInv skSeed r ctrFts (sigBase + L + h) (sigNodes ++ chains ++ auth) t where
  hsk0 := by rw [hsr.preserves_getMem_below60 16#64 (by decide) (by decide), hpre.hsk0]
  hsk1 := by rw [hsr.preserves_getMem_below60 24#64 (by decide) (by decide), hpre.hsk1]
  hr0 := by rw [hsr.preserves_getMem_below60 _ (by decide) (by decide), hpre.hr0]
  hr1 := by rw [hsr.preserves_getMem_below60 _ (by decide) (by decide), hpre.hr1]
  hfts := fun b hb => by
    have htoNat : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS + b)).toNat = LAYOUT_SIG + OFF_CTR_FTS + b :=
      bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)
    rw [hsr.1 _ (by rw [htoNat]; simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)
      (by right; rw [htoNat]; simp [LAYOUT_SIG, OFF_NODES, OFF_CTR_FTS, TOTAL_NODES] at *; omega)
      (by right; rw [htoNat]; simp [LAYOUT_SIG, OFF_HI, HI_BYTES, OFF_CTR_FTS])]
    exact hpre.hfts b hb
  hpad := fun j hj => by
    rw [hsr.2 27 (by decide) (4 + j) (by omega) (by right; unfold TOTAL_NODES at hbound; omega)]
    exact hpre.hpad j hj
  hzero := hsr.preserves_sigHiZero le_rfl (fun _ ha _ => Or.inr ha)
    (fun idx ha hb => hpre.hzero idx (by omega) hb)
  hlen := by simp [hpre.hlen, hlenC, hlenA]; omega
  hnodes := fun i hi => by
    have hlenS := hpre.hlen
    have hlenAll : (sigNodes ++ chains ++ auth).length = sigBase + L + h := by
      simp [hlenS, hlenC, hlenA]; omega
    have hilt : i < sigBase + L + h := by omega
    by_cases h1 : i < sigBase
    · have hi1 : i < (sigNodes ++ chains).length := by simp [hlenS, hlenC]; omega
      have hi0 : i < sigNodes.length := by omega
      rw [List.getElem_append_left hi1, List.getElem_append_left hi0]
      exact hsr.preserves_sigNodeAt (by omega) (Or.inl h1) (hpre.hnodes i hi0)
    · by_cases h2 : i < sigBase + L
      · have hi1 : i < (sigNodes ++ chains).length := by simp [hlenS, hlenC]; omega
        rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
        have hc := hsaved (i - sigBase) (by omega)
        rw [show sigBase + (i - sigBase) = i by omega] at hc
        simpa [hlenS] using hc
      · rw [List.getElem_append_right (by simp [hlenS, hlenC]; omega)]
        have ha := hauth (i - (sigBase + L)) (by omega)
        rw [show sigBase + L + (i - (sigBase + L)) = i by omega] at ha
        simpa [hlenS, hlenC] using ha

/-- Cumulative HT counter-bytes invariant for layers `0 .. nLayers - 1`. -/
private structure CtrHtPrefixInv (nLayers : Nat) (ctrs : List (BitVec 24)) (s : MachineState) : Prop where
  hlen : ctrs.length = nLayers
  hbytes : ∀ l (hl : l < nLayers) (b : Nat), b < 3 →
    s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) =
      (ctrs.reverse[l]'(by simp [hlen, hl])).extractLsb' (8 * b) 8

private theorem CtrHtPrefixInv.of_lowMemEq {nLayers : Nat} {ctrs : List (BitVec 24)}
    {s t : MachineState} (h : CtrHtPrefixInv nLayers ctrs s) (hlm : LowMemEq s t)
    (hn : nLayers ≤ D_LAYERS) :
    CtrHtPrefixInv nLayers ctrs t where
  hlen := h.hlen
  hbytes := fun l hl b hb => by
    rw [hlm.getByte _ (by
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)]
      simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)]
    exact h.hbytes l hl b hb

private theorem CtrHtPrefixInv.of_sigRegionPreserved {lo hi nLayers : Nat}
    {ctrs : List (BitVec 24)} {s t : MachineState}
    (h : CtrHtPrefixInv nLayers ctrs s) (hsr : SigRegionPreserved lo hi s t)
    (hhi : hi ≤ TOTAL_NODES) (hn : nLayers ≤ D_LAYERS) :
    CtrHtPrefixInv nLayers ctrs t where
  hlen := h.hlen
  hbytes := fun l hl b hb => by
    have htoNat : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)).toNat =
        LAYOUT_SIG + OFF_CTR_HT + 3 * l + b :=
      bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)
    rw [hsr.1 _
      (by rw [htoNat]; simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)
      (by right; rw [htoNat]; simp [LAYOUT_SIG, OFF_NODES, OFF_CTR_HT, TOTAL_NODES] at *; omega)
      (by right; rw [htoNat]; simp [LAYOUT_SIG, OFF_HI, HI_BYTES, OFF_CTR_HT]; omega)]
    exact h.hbytes l hl b hb

/-! ============================================================================
    SECTION 4: Symbolic Basic Blocks of `signTopCode`
    ============================================================================ -/

private def sgBlkPrfPre     : List (BitVec 32) := (signTopCode.drop 1).take 21
private def sgBlkPrfPost    : List (BitVec 32) := (signTopCode.drop 23).take 13
private def sgBlkHMsgPre    : List (BitVec 32) := (signTopCode.drop 36).take 8
private def sgBlkHMsgPost   : List (BitVec 32) := (signTopCode.drop 45).take 5
private def sgBlkHMsgNext   : List (BitVec 32) := (signTopCode.drop 50).take 2
private def sgBlkFail       : List (BitVec 32) := (signTopCode.drop 52).take 2
private def sgBlkHMsgOk0    : List (BitVec 32) := (signTopCode.drop 55).take 2
private def sgBlkHMsgOk1    : List (BitVec 32) := (signTopCode.drop 58).take 4
private def sgBlkWctCoord0  : List (BitVec 32) := (signTopCode.drop 62).take 8
private def sgBlkWctCoordSh : List (BitVec 32) := (signTopCode.drop 70).take 1
private def sgBlkWctCoord1  : List (BitVec 32) := (signTopCode.drop 71).take 5
private def sgBlkWctCallP   : List (BitVec 32) := (signTopCode.drop 77).take 5
private def sgBlkWctPost    : List (BitVec 32) := (signTopCode.drop 83).take 11
private def sgBlkFrPre      : List (BitVec 32) := (signTopCode.drop 94).take 37
private def sgBlkFrPost     : List (BitVec 32) := (signTopCode.drop 132).take 8
private def sgBlkHtH0       : List (BitVec 32) := (signTopCode.drop 140).take 2
private def sgBlkHtH1       : List (BitVec 32) := (signTopCode.drop 142).take 1
private def sgBlkHtSetup    : List (BitVec 32) := (signTopCode.drop 143).take 23
private def sgBlkHWotsPre   : List (BitVec 32) := (signTopCode.drop 166).take 9
private def sgBlkHWotsChk   : List (BitVec 32) := (signTopCode.drop 177).take 1
private def sgBlkHWotsNext  : List (BitVec 32) := (signTopCode.drop 178).take 2
private def sgBlkHWotsFail  : List (BitVec 32) := (signTopCode.drop 180).take 1
private def sgBlkCtrAddr    : List (BitVec 32) := (signTopCode.drop 181).take 5
private def sgBlkCtrSh1     : List (BitVec 32) := (signTopCode.drop 187).take 1
private def sgBlkCtrSh2     : List (BitVec 32) := (signTopCode.drop 189).take 1
private def sgBlkHtCallP    : List (BitVec 32) := (signTopCode.drop 191).take 3
private def sgBlkHtPost     : List (BitVec 32) := (signTopCode.drop 195).take 9
private def sgBlkOk         : List (BitVec 32) := (signTopCode.drop 204).take 2

shrincs_block sgSymPrfPre     := symRun {} sgBlkPrfPre     0x1000#64 26
shrincs_block sgSymPrfPost    := symRun {} sgBlkPrfPost    0x1000#64 18
shrincs_block sgSymHMsgPre    := symRun {} sgBlkHMsgPre    0x1000#64 12
shrincs_block sgSymHMsgPost   := symRun {} sgBlkHMsgPost   0x1000#64 10
shrincs_block sgSymHMsgNext   := symRun {} sgBlkHMsgNext   0x1000#64 8
shrincs_block sgSymFail       := symRun {} sgBlkFail       0x1000#64 8
shrincs_block sgSymHMsgOk0    := symRun {} sgBlkHMsgOk0    0x1000#64 8
shrincs_block sgSymHMsgOk1    := symRun {} sgBlkHMsgOk1    0x1000#64 8
shrincs_block sgSymWctCoord0  := symRun {} sgBlkWctCoord0  0x1000#64 12
shrincs_block sgSymWctCoordSh := symRun {} sgBlkWctCoordSh 0x1000#64 8
shrincs_block sgSymWctCoord1  := symRun {} sgBlkWctCoord1  0x1000#64 10
shrincs_block sgSymWctCallP   := symRun {} sgBlkWctCallP   0x1000#64 10
shrincs_block sgSymWctPost    := symRun {} sgBlkWctPost    0x1000#64 16
shrincs_block sgSymFrPre      := symRun {} sgBlkFrPre      0x1000#64 42
shrincs_block sgSymFrPost     := symRun {} sgBlkFrPost     0x1000#64 12
shrincs_block sgSymHtH0       := symRun {} sgBlkHtH0       0x1000#64 8
shrincs_block sgSymHtH1       := symRun {} sgBlkHtH1       0x1000#64 8
shrincs_block sgSymHtSetup    := symRun {} sgBlkHtSetup    0x1000#64 28
shrincs_block sgSymHWotsPre   := symRun {} sgBlkHWotsPre   0x1000#64 14
shrincs_block sgSymHWotsChk   := symRun {} sgBlkHWotsChk   0x1000#64 8
shrincs_block sgSymHWotsNext  := symRun {} sgBlkHWotsNext  0x1000#64 8
shrincs_block sgSymHWotsFail  := symRun {} sgBlkHWotsFail  0x1000#64 8
shrincs_block sgSymCtrAddr    := symRun {} sgBlkCtrAddr    0x1000#64 10
shrincs_block sgSymCtrSh1     := symRun {} sgBlkCtrSh1     0x1000#64 8
shrincs_block sgSymCtrSh2     := symRun {} sgBlkCtrSh2     0x1000#64 8
shrincs_block sgSymHtCallP    := symRun {} sgBlkHtCallP    0x1000#64 8
shrincs_block sgSymHtPost     := symRun {} sgBlkHtPost     0x1000#64 14
shrincs_block sgSymOk         := symRun {} sgBlkOk         0x1000#64 8

private theorem sgIndepPrfPre     : allPcIndep sgBlkPrfPre     = true := rfl
private theorem sgIndepPrfPost    : allPcIndep sgBlkPrfPost    = true := rfl
private theorem sgIndepHMsgPre    : allPcIndep sgBlkHMsgPre    = true := rfl
private theorem sgIndepHMsgPost   : allPcIndep sgBlkHMsgPost   = true := rfl
private theorem sgIndepHMsgNext   : allPcIndep sgBlkHMsgNext   = true := rfl
private theorem sgIndepFail       : allPcIndep sgBlkFail       = true := rfl
private theorem sgIndepHMsgOk0    : allPcIndep sgBlkHMsgOk0    = true := rfl
private theorem sgIndepHMsgOk1    : allPcIndep sgBlkHMsgOk1    = true := rfl
private theorem sgIndepWctCoord0  : allPcIndep sgBlkWctCoord0  = true := rfl
private theorem sgIndepWctCoordSh : allPcIndep sgBlkWctCoordSh = true := rfl
private theorem sgIndepWctCoord1  : allPcIndep sgBlkWctCoord1  = true := rfl
private theorem sgIndepWctCallP   : allPcIndep sgBlkWctCallP   = true := rfl
private theorem sgIndepWctPost    : allPcIndep sgBlkWctPost    = true := rfl
private theorem sgIndepFrPre      : allPcIndep sgBlkFrPre      = true := rfl
private theorem sgIndepFrPost     : allPcIndep sgBlkFrPost     = true := rfl
private theorem sgIndepHtH0       : allPcIndep sgBlkHtH0       = true := rfl
private theorem sgIndepHtH1       : allPcIndep sgBlkHtH1       = true := rfl
private theorem sgIndepHtSetup    : allPcIndep sgBlkHtSetup    = true := rfl
private theorem sgIndepHWotsPre   : allPcIndep sgBlkHWotsPre   = true := rfl
private theorem sgIndepHWotsChk   : allPcIndep sgBlkHWotsChk   = true := rfl
private theorem sgIndepHWotsNext  : allPcIndep sgBlkHWotsNext  = true := rfl
private theorem sgIndepHWotsFail  : allPcIndep sgBlkHWotsFail  = true := rfl
private theorem sgIndepCtrAddr    : allPcIndep sgBlkCtrAddr    = true := rfl
private theorem sgIndepCtrSh1     : allPcIndep sgBlkCtrSh1     = true := rfl
private theorem sgIndepCtrSh2     : allPcIndep sgBlkCtrSh2     = true := rfl
private theorem sgIndepHtCallP    : allPcIndep sgBlkHtCallP    = true := rfl
private theorem sgIndepHtPost     : allPcIndep sgBlkHtPost     = true := rfl
private theorem sgIndepOk         : allPcIndep sgBlkOk         = true := rfl

private theorem sgPresPrfPre     : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymPrfPre.res.st.regs = true := rfl
private theorem sgPresPrfPost    : regFilePreserved [.x7, .x8, .x9, .x18, .x28, .x29] sgSymPrfPost.res.st.regs = true := rfl
private theorem sgPresHMsgPre    : regFilePreserved [.x5, .x10, .x11, .x12] sgSymHMsgPre.res.st.regs = true := rfl
private theorem sgPresHMsgPost   : regFilePreserved [.x28, .x29, .x30] sgSymHMsgPost.res.st.regs = true := rfl
private theorem sgPresHMsgNext   : regFilePreserved [.x8] sgSymHMsgNext.res.st.regs = true := rfl
private theorem sgPresFail       : regFilePreserved [.x5, .x10] sgSymFail.res.st.regs = true := rfl
private theorem sgPresHMsgOk0    : regFilePreserved [.x5, .x6] sgSymHMsgOk0.res.st.regs = true := rfl
private theorem sgPresHMsgOk1    : regFilePreserved [.x22, .x26, .x27] sgSymHMsgOk1.res.st.regs = true := rfl
private theorem sgPresWctCoord0  : regFilePreserved [.x5, .x6, .x7] sgSymWctCoord0.res.st.regs = true := rfl
private theorem sgPresWctCoordSh : regFilePreserved [.x7] sgSymWctCoordSh.res.st.regs = true := rfl
private theorem sgPresWctCoord1  : regFilePreserved [.x10, .x20, .x28] sgSymWctCoord1.res.st.regs = true := rfl
private theorem sgPresWctCallP   : regFilePreserved [.x8, .x9, .x18, .x19, .x21] sgSymWctCallP.res.st.regs = true := rfl
private theorem sgPresWctPost    : regFilePreserved [.x5, .x6, .x22, .x27] sgSymWctPost.res.st.regs = true := rfl
private theorem sgPresFrPre      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymFrPre.res.st.regs = true := rfl
private theorem sgPresFrPost     : regFilePreserved [.x7, .x22, .x23, .x24, .x25, .x27] sgSymFrPost.res.st.regs = true := rfl
private theorem sgPresHtH0       : regFilePreserved [.x19] sgSymHtH0.res.st.regs = true := rfl
private theorem sgPresHtH1       : regFilePreserved [.x19] sgSymHtH1.res.st.regs = true := rfl
private theorem sgPresHtSetup    : regFilePreserved [.x5, .x6, .x8, .x9, .x18, .x20, .x21] sgSymHtSetup.res.st.regs = true := rfl
private theorem sgPresHWotsPre   : regFilePreserved [.x5, .x6, .x10, .x11, .x12] sgSymHWotsPre.res.st.regs = true := rfl
private theorem sgPresHWotsChk   : regFilePreserved [] sgSymHWotsChk.res.st.regs = true := rfl
private theorem sgPresHWotsNext  : regFilePreserved [.x8] sgSymHWotsNext.res.st.regs = true := rfl
private theorem sgPresHWotsFail  : regFilePreserved [] sgSymHWotsFail.res.st.regs = true := rfl
private theorem sgPresCtrAddr    : regFilePreserved [.x5, .x6] sgSymCtrAddr.res.st.regs = true := rfl
private theorem sgPresCtrSh1     : regFilePreserved [.x6] sgSymCtrSh1.res.st.regs = true := rfl
private theorem sgPresCtrSh2     : regFilePreserved [.x6] sgSymCtrSh2.res.st.regs = true := rfl
private theorem sgPresHtCallP    : regFilePreserved [.x8, .x9, .x21] sgSymHtCallP.res.st.regs = true := rfl
private theorem sgPresHtPost     : regFilePreserved [.x5, .x22, .x23, .x24, .x25, .x26, .x27] sgSymHtPost.res.st.regs = true := rfl
private theorem sgPresOk         : regFilePreserved [.x5, .x10] sgSymOk.res.st.regs = true := rfl

private theorem sgMemNilHMsgPost   : sgSymHMsgPost.res.st.mem = [] := rfl
private theorem sgMemNilHMsgNext   : sgSymHMsgNext.res.st.mem = [] := rfl
private theorem sgMemNilFail       : sgSymFail.res.st.mem = [] := rfl
private theorem sgMemNilHMsgOk0    : sgSymHMsgOk0.res.st.mem = [] := rfl
private theorem sgMemNilHMsgOk1    : sgSymHMsgOk1.res.st.mem = [] := rfl
private theorem sgMemNilWctCoord0  : sgSymWctCoord0.res.st.mem = [] := rfl
private theorem sgMemNilWctCoordSh : sgSymWctCoordSh.res.st.mem = [] := rfl
private theorem sgMemNilWctCoord1  : sgSymWctCoord1.res.st.mem = [] := rfl
private theorem sgMemNilWctCallP   : sgSymWctCallP.res.st.mem = [] := rfl
private theorem sgMemNilFrPost     : sgSymFrPost.res.st.mem = [] := rfl
private theorem sgMemNilHtH0       : sgSymHtH0.res.st.mem = [] := rfl
private theorem sgMemNilHtH1       : sgSymHtH1.res.st.mem = [] := rfl
private theorem sgMemNilHWotsChk   : sgSymHWotsChk.res.st.mem = [] := rfl
private theorem sgMemNilHWotsNext  : sgSymHWotsNext.res.st.mem = [] := rfl
private theorem sgMemNilHWotsFail  : sgSymHWotsFail.res.st.mem = [] := rfl
private theorem sgMemNilCtrAddr    : sgSymCtrAddr.res.st.mem = [] := rfl
private theorem sgMemNilCtrSh1     : sgSymCtrSh1.res.st.mem = [] := rfl
private theorem sgMemNilCtrSh2     : sgSymCtrSh2.res.st.mem = [] := rfl
private theorem sgMemNilHtCallP    : sgSymHtCallP.res.st.mem = [] := rfl
private theorem sgMemNilHtPost     : sgSymHtPost.res.st.mem = [] := rfl
private theorem sgMemNilOk         : sgSymOk.res.st.mem = [] := rfl

private theorem decode_jal_bwc : decodeInstruction 0x3bc000ef#32 = some (.base (.JAL .x1 0x3bc#21)) := rfl
private theorem decode_sd_fts  : decodeInstruction 0xe262bc23#32 = some (.base (.SD .x5 .x6 0xe38#12)) := rfl
private theorem decode_jal_wu  : decodeInstruction 0x320000ef#32 = some (.base (.JAL .x1 0x320#21)) := rfl
private theorem decode_jal_bt1 : decodeInstruction 0x42c000ef#32 = some (.base (.JAL .x1 0x42c#21)) := rfl
private theorem decode_jal_dw  : decodeInstruction 0x1f8000ef#32 = some (.base (.JAL .x1 0x1f8#21)) := rfl
private theorem decode_sb_c0   : decodeInstruction 0x00828023#32 = some (.base (.SB .x5 .x8 0#12)) := rfl
private theorem decode_sb_c1   : decodeInstruction 0x006280a3#32 = some (.base (.SB .x5 .x6 1#12)) := rfl
private theorem decode_sb_c2   : decodeInstruction 0x00628123#32 = some (.base (.SB .x5 .x6 2#12)) := rfl
private theorem decode_jal_bt2 : decodeInstruction 0x26c000ef#32 = some (.base (.JAL .x1 0x26c#21)) := rfl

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
      CodeAt.sub codeAt_signTop 52 2 (by rw [signTopCode_len]; decide)
  have hst : Steps signImage s 2 2 _ := symRun_reloc sgSymFail sgIndepFail hsub s hpc trivial
  set t := sgSymFail.res.st.toState s (sgSymFail.res.pc.eval s + (SG_PC_sign_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 54) := by
    simp only [t, SymState.toState_pc, sgSymFail.res, E.eval]
    exact bv_reloc_pc0 SG_PC_sign_fail 8#64
  have hecall : signTopCode[54]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 54 _ hecall t htpc, decode_ecall]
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

/-- Symbolic-fuel lockstep simulation of `sign_hmsg_loop` (`idx 36..51`) against
    `searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr`. -/
private theorem signHMsg_loop (sStart : MachineState) (r : BitVec 128) (msg : Message) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = M_FTS →
      s.pc = SG_PC_sign_hmsg_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x6 = ADDR_HBUF →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = BitVec.ofNat 64 M_FTS →
      s.getReg .x18 = 0x3ffff#64 →
      HbufHMsgTail r msg s →
      LowMemEq sStart s →
      WctCntTableValid s →
      SimRun signImage s (searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr) (16 * fuel)
        (fun t res cost =>
          cost.steps ≤ 16 * fuel ∧
          cost.cycles ≤ 145 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrFts, (posBv, coords)) =>
              ∃ mAns : BitVec 256,
                ctrFts < M_FTS ∧
                posBv = mAns.extractLsb' 18 40 ∧
                coords = extractWctCoord mAns ∧
                t.pc = SG_PC_sign_hmsg_ok ∧
                t.getReg .x2 = SP_INIT ∧
                t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
                t.getReg .x29 = mAns.extractLsb' 0 64 ∧
                LowMemEq sStart t ∧
                DigValid mAns t ∧
                WctCntTableValid t) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hmsg_loop sgBlkHMsgPre := by
    simpa [sgBlkHMsgPre, SG_PC_sign_hmsg_loop] using
      CodeAt.sub codeAt_signTop 36 8 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 45)) sgBlkHMsgPost :=
    CodeAt.sub codeAt_signTop 45 5 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 50)) sgBlkHMsgNext :=
    CodeAt.sub codeAt_signTop 50 2 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[44]? = some 0x00000073#32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hsp hx6 hx8 hx9 hx18 htail hlow hcnt
    have hctr_lt : ctr < M_FTS := by omega
    have hctr_u32 : ctr < 2 ^ 32 := lt_trans hctr_lt (by unfold M_FTS; omega)
    -- 1. sgBlkHMsgPre (8 steps): write w0 to HBUF[0], setup hash args
    have hoblPre : sgSymHMsgPre.res.obligs s := by
      simp [Result.obligs, sgSymHMsgPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx6, ADDR_HBUF]; decide
    have hstPre : Steps signImage s 8 8 _ := symRun_reloc sgSymHMsgPre sgIndepHMsgPre hsubPre s hpc hoblPre
    set s1 := sgSymHMsgPre.res.st.toState s
      (sgSymHMsgPre.res.pc.eval s + (SG_PC_sign_hmsg_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHMsgPre s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
      simp only [s1, SymState.toState_pc, sgSymHMsgPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hmsg_loop 0x20#64
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval, hx6,
        BitVec.add_zero, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, hx6]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_DIG := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, ADDR_DIG]
    have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
      rw [top_fetch_eq 44 _ hecall_code s1 hpc1, decode_ecall]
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
          hx6, hx8, hsh32, show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = ADDR_HBUF by decide, ↓reduceIte]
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
      (m₂ := 7 + 16 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × GoodDigest)) (c : ExecCost) =>
        c.steps ≤ 7 + 16 * fuel' ∧
        c.cycles ≤ 7 + 145 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrFts, posBv, coords) =>
            ∃ mAns : BitVec 256,
              ctrFts < M_FTS ∧
              posBv = mAns.extractLsb' 18 40 ∧
              coords = extractWctCoord mAns ∧
              t.pc = SG_PC_sign_hmsg_ok ∧
              t.getReg .x2 = SP_INIT ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
              t.getReg .x29 = mAns.extractLsb' 0 64 ∧
              LowMemEq sStart t ∧
              DigValid mAns t ∧
              WctCntTableValid t)
      (fun sHash mAns c1 ⟨cH, ⟨hsH, hcH⟩, _, _⟩ _ => by
      subst hsH
      have hpcH : (writeHash s1 mAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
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
      have hcntH : WctCntTableValid (writeHash s1 mAns) :=
        wctCntValid_of_memEqOutside hcnt hmemH_out
          (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl <;> decide)
          (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl <;> omega)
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
      -- 2. sgBlkHMsgPost (5 steps)
      have hstPost : Steps signImage (writeHash s1 mAns) 5 5 _ :=
        symRun_reloc sgSymHMsgPost sgIndepHMsgPost hsubPost (writeHash s1 mAns) hpcH trivial
      set s2 := sgSymHMsgPost.res.st.toState (writeHash s1 mAns)
        (sgSymHMsgPost.res.pc.eval (writeHash s1 mAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
      have hregs2 : RegsPreserved [.x28, .x29, .x30] (writeHash s1 mAns) s2 :=
        SymState.regsPreserved sgPresHMsgPost _ _
      have hmem2 : ∀ a, s2.getMem a = (writeHash s1 mAns).getMem a :=
        SymState.memEq_of_nil sgMemNilHMsgPost _ _
      have hsH_18 : (writeHash s1 mAns).getReg .x18 = 0x3ffff#64 := by
        rw [writeHash_getReg, hregs1 .x18 (by decide), hx18]
      have hs2_29 : s2.getReg .x29 = mAns.extractLsb' 0 64 := by
        simp only [s2, SymState.toState_getReg, sgSymHMsgPost.res, RegFile.get, E.eval]
        rw [show (0x1240#64 : Word) = ADDR_DIG by rfl, hwDig.1]
      cases hdm : decodeHMsg mAns with
      | some d =>
        have hgate : mAns.extractLsb' 0 18 = 0 := by
          unfold decodeHMsg at hdm; split_ifs at hdm with h; exact h
        have hd_eq : d = (mAns.extractLsb' 18 40, extractWctCoord mAns) := by
          unfold decodeHMsg at hdm; simp [hgate] at hdm; exact hdm.symm
        have hand0 : (mAns.extractLsb' 0 64 &&& 0x3ffff#64) = 0#64 := (hmsg_gate_eq_zero mAns).mpr hgate
        have hpc2 : s2.pc = SG_PC_sign_hmsg_ok := by
          simp only [s2, SymState.toState_pc, sgSymHMsgPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hsH_18, show (0x1240#64 : Word) = ADDR_DIG by rfl, hwDig.1, hand0,
            beq_self_eq_true, ↓reduceIte]
          decide
        refine (SimRun.of_steps_val (some (ctr, d)) hstPost).conseq (m₂ := 7 + 16 * fuel') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        rw [hd_eq]
        refine ⟨by dsimp; omega, by dsimp; omega, mAns, hctr_lt, rfl, rfl, hpc2,
          by rw [hregs2 .x2 (by decide), writeHash_getReg, hregs1 .x2 (by decide), hsp],
          by rw [hregs2 .x8 (by decide), writeHash_getReg, hregs1 .x8 (by decide), hx8],
          hs2_29,
          fun a ha => (hmem2 a).trans (hlowH a ha),
          fun k hk => by rw [hmem2]; exact hdigH k hk,
          fun m hm sum hs => by unfold MachineState.getHalfword; rw [hmem2]; exact hcntH m hm sum hs⟩
      | none =>
        have hgate_ne : mAns.extractLsb' 0 18 ≠ 0 := by
          intro h0; unfold decodeHMsg at hdm; simp [h0] at hdm
        have hand_ne : (mAns.extractLsb' 0 64 &&& 0x3ffff#64) ≠ 0#64 :=
          fun h => hgate_ne ((hmsg_gate_eq_zero mAns).mp h)
        have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 50) := by
          simp only [s2, SymState.toState_pc, sgSymHMsgPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hsH_18, show (0x1240#64 : Word) = ADDR_DIG by rfl, hwDig.1,
            beq_false_of_ne hand_ne, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 0x14#64
        -- 3. sgBlkHMsgNext (2 steps)
        have hstNext : Steps signImage s2 2 2 _ := symRun_reloc sgSymHMsgNext sgIndepHMsgNext hsubNext s2 hpc2 trivial
        set s3 := sgSymHMsgNext.res.st.toState s2
          (sgSymHMsgNext.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
        have hregs3 : RegsPreserved [.x8] s2 s3 := SymState.regsPreserved sgPresHMsgNext s2 _
        have hmem3 : ∀ a, s3.getMem a = (writeHash s1 mAns).getMem a := fun a =>
          (SymState.memEq_of_nil sgMemNilHMsgNext s2 _ a).trans (hmem2 a)
        have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 ctr := by
          rw [hregs2 .x8 (by decide), writeHash_getReg, hregs1 .x8 (by decide), hx8]
        have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 M_FTS := by
          rw [hregs2 .x9 (by decide), writeHash_getReg, hregs1 .x9 (by decide), hx9]
        have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 M_FTS) = decide (ctr + 1 < M_FTS) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
          exact bv_ofNat_slt_small (by unfold M_FTS at hcf; omega) (by unfold M_FTS; omega)
        have hStep52 : Steps signImage (writeHash s1 mAns) 7 7 s3 := Steps.of_eq (hstPost.trans hstNext) rfl rfl
        cases fuel' with
        | zero =>
          have hge : ¬ (ctr + 1 < M_FTS) := by omega
          have hpc3 : s3.pc = SG_PC_sign_fail := by
            simp only [s3, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs2_8, hs2_9, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            decide
          rw [searchLoop_zero]
          refine (SimRun.of_steps_val none hStep52).conseq (m₂ := 7 + 16 * 0) (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨by dsimp; omega, by dsimp; omega, hpc3⟩
        | succ fuel'' =>
          have hlt : ctr + 1 < M_FTS := by omega
          have hpc3 : s3.pc = SG_PC_sign_hmsg_loop := by
            simp only [s3, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs2_8, hs2_9, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hrec := ih (ctr + 1) s3 (by omega) (by omega) hpc3
            (by rw [hregs3 .x2 (by decide), hregs2 .x2 (by decide), writeHash_getReg, hregs1 .x2 (by decide), hsp])
            (by rw [hregs3 .x6 (by decide), hregs2 .x6 (by decide), writeHash_getReg, hregs1 .x6 (by decide), hx6])
            (by simp only [s3, SymState.toState_getReg, sgSymHMsgNext.res, RegFile.get, E.eval, BinOp.eval,
                  hs2_8, bv_ofNat_add])
            (by rw [hregs3 .x9 (by decide), hs2_9])
            (by rw [hregs3 .x18 (by decide), hregs2 .x18 (by decide), hsH_18])
            ⟨by rw [hmem3]; exact htailH.1,
             by rw [hmem3]; exact htailH.2.1,
             by rw [hmem3]; exact htailH.2.2.1,
             by rw [hmem3]; exact htailH.2.2.2.1,
             by rw [hmem3]; exact htailH.2.2.2.2.1,
             by rw [hmem3]; exact htailH.2.2.2.2.2.1,
             by rw [hmem3]; exact htailH.2.2.2.2.2.2⟩
            (fun a ha => (hmem3 a).trans (hlowH a ha))
            (fun m hm sum hs => by unfold MachineState.getHalfword; rw [hmem3]; exact hcntH m hm sum hs)
          refine (SimRun.steps_then hStep52 hrec).conseq (m₂ := 7 + 16 * (fuel'' + 1)) le_rfl ?_
          rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
          exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
      (m₂ := 16 * (fuel' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ============================================================================
    SECTION 6: Phase 3 — WCT-Forest Loop (`sign_wct_loop`)
    ============================================================================ -/

private def WCT_ITER_STEPS  : Nat := 4547000
private def WCT_ITER_CYCLES : Nat := 25090000

private theorem btMem_aligned :
    ∀ rng ∈ ((0x0060, 0x0E40) :: (SP_INIT.toNat - 64, SP_INIT.toNat) :: btScratchMem),
      rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide)

private theorem wct_step_bound {kSh kWu rem' : Nat} (h1 : kSh ≤ 1) (h2 : kWu ≤ 240) :
    8 + kSh + 5 + 1 + kWu + 5 + 1 + (46 + subtreeMaxSteps true WCT_HC) + (11 + WCT_ITER_STEPS * rem') ≤
      WCT_ITER_STEPS * (rem' + 1) := by
  simp only [WCT_ITER_STEPS, WCT_HC, subtreeMaxSteps, leafMaxSteps, ite_true]; omega

private theorem wct_cost_steps_bound {kSh kWu rem' cBs c2s : Nat} (h1 : kSh ≤ 1) (h2 : kWu ≤ 240)
    (hB : cBs ≤ 46 + subtreeMaxSteps true WCT_HC) (h2s : c2s ≤ 11 + WCT_ITER_STEPS * rem') :
    8 + kSh + 5 + 1 + kWu + 5 + 1 + cBs + c2s ≤ WCT_ITER_STEPS * (rem' + 1) := by
  simp only [WCT_ITER_STEPS, WCT_HC, subtreeMaxSteps, leafMaxSteps, ite_true] at hB h2s ⊢; omega

private theorem wct_cost_cycles_bound {kSh kWu rem' cBc c2c : Nat} (h1 : kSh ≤ 1) (h2 : kWu ≤ 240)
    (hB : cBc ≤ 46 + subtreeMaxCycles true WCT_HC) (h2c : c2c ≤ 11 + WCT_ITER_CYCLES * rem') :
    8 + kSh + 5 + 1 + kWu + 5 + 1 + cBc + c2c ≤ WCT_ITER_CYCLES * (rem' + 1) := by
  have hsub : subtreeMaxCycles true WCT_HC = 25087750 := rfl
  rw [hsub] at hB
  simp only [WCT_ITER_CYCLES] at h2c ⊢; omega

private theorem signWct_loop (skSeed r : BitVec 128) (ctrFts : Nat) (mAns : BitVec 256) (pos : Nat)
    (_hpos : pos < 2 ^ 40) :
    ∀ (rem j : Nat) (roots sigNodes : List Node) (s : MachineState),
      1 ≤ rem → j + rem = WCT_K → (hlen_r : roots.length = j) →
      s.pc = SG_PC_sign_wct_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x22 = BitVec.ofNat 64 j →
      s.getReg .x26 = BitVec.ofNat 64 pos →
      s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) →
      SigPrefixInv skSeed r ctrFts (wctSigBase j) sigNodes s →
      DigValid mAns s →
      WctCntTableValid s →
      (∀ k (hk : k < j),
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) =
          nodeLo0 (roots.reverse[k]'(by rw [List.length_reverse, hlen_r]; exact hk)) ∧
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) =
          nodeLo1 (roots.reverse[k]'(by rw [List.length_reverse, hlen_r]; exact hk))) →
      SimRun signImage s (signWctLoop skSeed pos (extractWctCoord mAns) rem roots sigNodes)
        (WCT_ITER_STEPS * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 94) ∧
          t.getReg .x2 = SP_INIT ∧
          t.getReg .x26 = BitVec.ofNat 64 pos ∧
          t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          res.1.length = WCT_K ∧
          SigPrefixInv skSeed r ctrFts 80 res.2 t ∧
          (∀ k (hk : k < res.1.length),
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (res.1[k]'hk) ∧
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (res.1[k]'hk)) ∧
          cost.steps ≤ WCT_ITER_STEPS * rem ∧
          cost.cycles ≤ WCT_ITER_CYCLES * rem) := by
  have hsubC0 : CodeAt signImage SG_PC_sign_wct_loop sgBlkWctCoord0 := by
    simpa [sgBlkWctCoord0, SG_PC_sign_wct_loop] using
      CodeAt.sub codeAt_signTop 62 8 (by rw [signTopCode_len]; decide)
  have hsubCSh : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 70)) sgBlkWctCoordSh :=
    CodeAt.sub codeAt_signTop 70 1 (by rw [signTopCode_len]; decide)
  have hsubC1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 71)) sgBlkWctCoord1 :=
    CodeAt.sub codeAt_signTop 71 5 (by rw [signTopCode_len]; decide)
  have hsubCP : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 77)) sgBlkWctCallP :=
    CodeAt.sub codeAt_signTop 77 5 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 83)) sgBlkWctPost :=
    CodeAt.sub codeAt_signTop 83 11 (by rw [signTopCode_len]; decide)
  have hjal_wu_code : signTopCode[76]? = some 0x320000ef#32 := rfl
  have hjal_bt_code : signTopCode[82]? = some 0x42c000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro j roots sigNodes s _ hjrem hlen hpc hsp hs22 hs26 hs27 hsig hdig hcnt hfroot
    have hjlt : j < WCT_K := by unfold WCT_K at *; omega
    have hj_eq : WCT_K - (rem' + 1) = j := by omega
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have hsh11 : (11#64 : Word).toNat % 64 = 11 := rfl
    have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
    -- 1. Extract word from DIG[1 + j/2]
    have hdigAddr : 0x1248#64 + ((BitVec.ofNat 64 j >>> 1) <<< 3) =
        ADDR_DIG + BitVec.ofNat 64 (8 * (1 + j / 2)) := by
      rw [bv_ofNat_shr_small (by unfold WCT_K at hjlt; omega), bv_ofNat_shl,
          show (0x1248#64 : Word) = BitVec.ofNat 64 0x1248 by rfl,
          show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_add]
      congr 1; omega
    have hoblC0 : sgSymWctCoord0.res.obligs s := by
      simp only [Result.obligs, sgSymWctCoord0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hs22, hsh1, hsh3]
      rw [show (BitVec.ofNat 64 j >>> 1 <<< 3) + 0x1248#64 = 0x1248#64 + (BitVec.ofNat 64 j >>> 1 <<< 3) by
            rw [BitVec.add_comm], hdigAddr]
      rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
        (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
    have hstC0 : Steps signImage s 8 8 _ := symRun_reloc sgSymWctCoord0 sgIndepWctCoord0 hsubC0 s hpc hoblC0
    set s1 := sgSymWctCoord0.res.st.toState s (sgSymWctCoord0.res.pc.eval s + (SG_PC_sign_wct_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved sgPresWctCoord0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilWctCoord0 s _
    have hs1_x7 : s1.getReg .x7 = mAns.extractLsb' (64 * (1 + j / 2)) 64 := by
      simp only [s1, SymState.toState_getReg, sgSymWctCoord0.res, RegFile.get, E.eval, BinOp.eval,
        hs22, hsh1, hsh3]
      rw [show (BitVec.ofNat 64 j >>> 1 <<< 3) + 0x1248#64 = 0x1248#64 + (BitVec.ofNat 64 j >>> 1 <<< 3) by
            rw [BitVec.add_comm], hdigAddr]
      exact hdig (1 + j / 2) (by unfold WCT_K at hjlt; omega)
    have hand1 : (BitVec.ofNat 64 j &&& 1#64) = BitVec.ofNat 64 (j % 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
          show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          bv_ofNat_toNat_small (by omega)]
    -- Optional shift by 24 if j % 2 == 1
    have hStepCoordMid : ∃ (kSh : Nat) (s2 : MachineState),
        kSh ≤ 1 ∧
        Steps signImage s1 kSh kSh s2 ∧
        s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 71) ∧
        s2.getReg .x7 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
                         else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 24) ∧
        RegsPreserved [.x7] s1 s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hmod : j % 2 = 0
      · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 71) := by
          simp only [s1, SymState.toState_pc, sgSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
            hs22, hand1, hmod, beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_wct_loop 0x24#64
        exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [hmod, hs1_x7], RegsPreserved.refl _ _, hmem1⟩
      · have hmod1 : j % 2 = 1 := by omega
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70) := by
          simp only [s1, SymState.toState_pc, sgSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
            hs22, hand1, hmod1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_wct_loop 0x20#64
        have hstSh : Steps signImage s1 1 1 _ := symRun_reloc sgSymWctCoordSh sgIndepWctCoordSh hsubCSh s1 hpc1 trivial
        set s2 := sgSymWctCoordSh.res.st.toState s1
          (sgSymWctCoordSh.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstSh, ?_, ?_, SymState.regsPreserved sgPresWctCoordSh s1 _,
          fun a => (SymState.memEq_of_nil sgMemNilWctCoordSh s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, sgSymWctCoordSh.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 70)) 4#64
        · simp only [s2, SymState.toState_getReg, sgSymWctCoordSh.res, RegFile.get, E.eval, BinOp.eval,
            hs1_x7, hsh24, hmod, ↓reduceIte]
    obtain ⟨kSh, s2, hkSh, hstSh, hpc2, hs2_x7, hregs2, hmem2⟩ := hStepCoordMid
    -- 2. sgBlkWctCoord1 (5 steps): s4 = child_j, a0 = rank_j
    have hstC1 : Steps signImage s2 5 5 _ := symRun_reloc sgSymWctCoord1 sgIndepWctCoord1 hsubC1 s2 hpc2 trivial
    set s3 := sgSymWctCoord1.res.st.toState s2
      (sgSymWctCoord1.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
    have hregs3 : RegsPreserved [.x10, .x20, .x28] s2 s3 := SymState.regsPreserved sgPresWctCoord1 s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil sgMemNilWctCoord1 s2 _ a).trans (hmem2 a)
    have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 76) := by
      simp only [s3, SymState.toState_pc, sgSymWctCoord1.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 71)) 0x14#64
    set jFin : Fin 5 := ⟨j, hjlt⟩
    set coord := extractWctCoord mAns jFin
    have hcoord_ext := wct_coord_extract mAns jFin
    have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 coord.1.val := by
      simp only [s3, SymState.toState_getReg, sgSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval, hs2_x7]
      exact hcoord_ext.1
    have hs3_a0 : s3.getReg .x10 = BitVec.ofNat 64 coord.2.val := by
      simp only [s3, SymState.toState_getReg, sgSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval,
        hs2_x7, hsh11]
      exact hcoord_ext.2
    -- 3. jal ra, wct_unrank (1 step) + wctUnrank_spec (kWu <= 240 steps)
    have hfJalWu : fetch signImage s3 = some (.base (.JAL .x1 0x320#21)) := by
      rw [top_fetch_eq 76 _ hjal_wu_code s3 hpc3, decode_jal_wu]
    have hstJalWu := Steps.of_jal_ra hfJalWu
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x320#21)
    have hpc4 : s4.pc = SG_PC_wct_unrank := by
      change s3.pc + signExtend21 0x320#21 = _; rw [hpc3]; decide
    have hs4_ra : s4.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 77) := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
    have hcnt4 : WctCntTableValid s4 := fun m hm sum hs => by
      unfold MachineState.getHalfword; dsimp only [s4]
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]; exact hcnt m hm sum hs
    have hs4_a0 : s4.getReg .x10 = BitVec.ofNat 64 coord.2.val := by
      dsimp only [s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a0]
    obtain ⟨kWu, s5, hkWu, hstWu, hpc5, hdig5, hregs5, hmem5⟩ :=
      wctUnrank_spec codeAt_wctUnrank_sign coord.2 s4 hpc4 hcnt4 hs4_a0
    have hpc5' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 77) := by
      rw [hpc5, hs4_ra]; decide
    -- 4. sgBlkWctCallP (5 steps) + jal ra, build_tree (1 step)
    have hstCP : Steps signImage s5 5 5 _ := symRun_reloc sgSymWctCallP sgIndepWctCallP hsubCP s5 hpc5' trivial
    set s6 := sgSymWctCallP.res.st.toState s5
      (sgSymWctCallP.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 77) - 0x1000#64))
    have hregs6 : RegsPreserved [.x8, .x9, .x18, .x19, .x21] s5 s6 := SymState.regsPreserved sgPresWctCallP s5 _
    have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilWctCallP s5 _
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 82) := by
      simp only [s6, SymState.toState_pc, sgSymWctCallP.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 77)) 0x14#64
    have hfJalBt : fetch signImage s6 = some (.base (.JAL .x1 0x42c#21)) := by
      rw [top_fetch_eq 82 _ hjal_bt_code s6 hpc6, decode_jal_bt1]
    have hstJalBt := Steps.of_jal_ra hfJalBt
    set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x42c#21)
    have hpc7 : s7.pc = SG_PC_build_tree := by
      change s6.pc + signExtend21 0x42c#21 = _; rw [hpc6]; decide
    have hs7_ra : s7.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 83) := by
      dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
    -- Preserved regs & memory from s to s7
    have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x20, .x28] s s4 := by
      have h12 : RegsPreserved [.x5, .x6, .x7] s s2 :=
        hregs1.trans hregs2 (by decide) (by decide)
      have h123 : RegsPreserved [.x5, .x6, .x7, .x10, .x20, .x28] s s3 :=
        h12.trans hregs3 (by decide) (by decide)
      have h4 : RegsPreserved [.x1] s3 s4 :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact h123.trans h4 (by decide) (by decide)
    have hregs_s_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x20, .x28, .x29, .x30, .x31] s s5 :=
      hregs_s_s4.trans hregs5 (by decide) (by decide)
    have hregs_s5_s7 : RegsPreserved [.x1, .x8, .x9, .x18, .x19, .x21] s5 s7 := by
      have h67 : RegsPreserved [.x1] s6 s7 :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs6.trans h67 (by decide) (by decide)
    have hregs_s_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x21, .x28, .x29, .x30, .x31] s s7 :=
      hregs_s_s5.trans hregs_s5_s7 (by decide) (by decide)
    have hmem_s_s7 : MemEqOutside wctUnrankMem s s7 := fun a ha => by
      dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a, hmem5 a ha]
      dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
    have hlow7 : LowMemEq s s7 :=
      LowMemEq.of_memEqOutside hmem_s_s7 (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; decide)
    have hsig7 : SigPrefixInv skSeed r ctrFts (wctSigBase j) sigNodes s7 :=
      hsig.of_lowMemEq hlow7 (by have := wctSigBase_bound j hjlt; omega)
    have hdig7 : DigValid mAns s7 :=
      hdig.of_memEqOutside hmem_s_s7 (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; omega)
    have hcnt7 : WctCntTableValid s7 :=
      wctCntValid_of_memEqOutside hcnt hmem_s_s7
        (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; decide)
        (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; omega)
    have hPreSteps : Steps signImage s (8 + kSh + 5 + 1 + kWu + 5 + 1) (8 + kSh + 5 + 1 + kWu + 5 + 1) s7 :=
      Steps.of_eq ((((((hstC0.trans hstSh).trans hstC1).trans hstJalWu).trans hstWu).trans hstCP).trans hstJalBt)
        (by omega) (by omega)
    -- 5. Call buildTree_spec!
    have hbt := buildTree_spec buildTreeLayout_sign true skSeed j pos WCT_HC (wctSigBase j)
      (some (extractWctCoord mAns ⟨j, hjlt⟩).1.val)
      (some (fun ci => if h : ci < WCT_LC then (wctUnrank (extractWctCoord mAns ⟨j, hjlt⟩).2 ⟨ci, h⟩).val else 0))
      (by unfold WCT_K at hjlt; omega) (by decide) s7 hpc7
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
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s6, SymState.toState_getReg, sgSymWctCallP.res, RegFile.get, E.eval, BinOp.eval,
            hregs_s_s5 .x22 (by decide), hs22, hsh4, bv_ofNat_shl, wctSigBase]
          exact congrArg (BitVec.ofNat 64) (by omega))
      hsig7.hsk0 hsig7.hsk1
      ⟨coord.1.isLt,
       by rw [hregs_s5_s7 .x20 (by decide), hregs5 .x20 (by decide)]
          dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_s4],
       fun ci hci => by
         simp only [ite_true] at hci ⊢
         simp only [hci, ↓reduceDIte]
         have := (wctUnrank coord.2 ⟨ci, hci⟩).isLt
         unfold WCT_WC at *; omega,
       fun ci hci => by
         simp only [ite_true] at hci
         have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
           unfold MachineState.getByte; dsimp only [s7]
           rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
         rw [hgb, hdig5 ⟨ci, hci⟩]; simp [hci, coord, jFin],
       wctSigBase_bound j hjlt,
       fun idx hlo hhi => hsig7.hzero idx hlo (lt_of_lt_of_le hhi (wctSigBase_bound j hjlt))⟩
    -- 6. Rewrite signWctLoop and bind buildTree_spec with post-block + recursion
    rw [signWctLoop_succ skSeed pos (extractWctCoord mAns) rem' roots sigNodes j hj_eq hjlt]
    have hBtRun := SimRun.steps_then hPreSteps hbt
    refine (SimRun.bind hBtRun
      (m₂ := 11 + WCT_ITER_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 94) ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x26 = BitVec.ofNat 64 pos ∧
        t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        res.1.length = WCT_K ∧
        SigPrefixInv skSeed r ctrFts 80 res.2 t ∧
        (∀ k (hk : k < res.1.length),
          t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (res.1[k]'hk) ∧
          t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (res.1[k]'hk)) ∧
        c.steps ≤ 11 + WCT_ITER_STEPS * rem' ∧
        c.cycles ≤ 11 + WCT_ITER_CYCLES * rem')
      (fun s8 resBt cBt ⟨cB,
        ⟨hpc8, hs8_14, hs8_15, hs8_16, hregs8, ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, hmem8⟩, hcyB⟩, _, _⟩ _ => by
      rcases resBt with ⟨rootJ, authJ, chainsJ⟩
      dsimp only at hs8_14 hs8_15 hs8_16 hlenA hauth8 hlenS hsaved8
      have hpc8' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 83) := by
        rw [hpc8, hs7_ra]; decide
      have hs7_sp : s7.getReg .x2 = SP_INIT := by rw [hregs_s_s7 .x2 (by decide), hsp]
      rw [hs7_sp] at hmem8
      have hs8_sp : s8.getReg .x2 = SP_INIT := by rw [hregs8 .x2 (by decide), hs7_sp]
      have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 j := by
        rw [hregs8 .x22 (by decide), hregs_s_s7 .x22 (by decide), hs22]
      have hs8_26 : s8.getReg .x26 = BitVec.ofNat 64 pos := by
        rw [hregs8 .x26 (by decide), hregs_s_s7 .x26 (by decide), hs26]
      have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) := by
        rw [hregs8 .x27 (by decide), hregs_s_s7 .x27 (by decide), hs27]
      have hsig8 : SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (sigNodes ++ chainsJ ++ authJ) s8 := by
        rw [← wctSigBase_step j]
        exact hsig7.after_buildTree (wctSigBase_bound j hjlt) hlenS hlenA hsaved8 hauth8 hsr8
      have hdig8 : DigValid mAns s8 :=
        hdig7.of_memAlignedEqOutside hmem8 (fun rng hrng => by
          simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide))
      have hcnt8 : WctCntTableValid s8 :=
        wctCntValid_of_memAlignedEqOutside hcnt7 hmem8 btMem_aligned (fun rng hrng => by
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
          · intro rng hrng; simp only [wctUnrankMem, List.mem_singleton] at hrng; subst hrng
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            omega
          · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            omega
          · intro rng hrng
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); simp [MEMORY_BYTES]; omega)
        rw [hkeep (16 * k) (by unfold WCT_K at hjlt; omega) (by omega),
            hkeep (16 * k + 8) (by unfold WCT_K at hjlt; omega) (by omega)]
        exact hfroot k hk
      -- 7. sgBlkWctPost (11 steps)
      have hfAddr0 : (BitVec.ofNat 64 j <<< 4) + 0x1600#64 = ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
        rw [bv_ofNat_shl, show (0x1600#64 : Word) = BitVec.ofNat 64 0x1600 by rfl,
            show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hfAddr8 : (BitVec.ofNat 64 j <<< 4) + 0x1608#64 = ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
        rw [bv_ofNat_shl, show (0x1608#64 : Word) = BitVec.ofNat 64 0x1608 by rfl,
            show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hoblPost : sgSymWctPost.res.obligs s8 := by
        simp only [Result.obligs, sgSymWctPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8]
        refine ⟨?_, ?_⟩
        · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 8
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
        · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 8
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
      have hstPost : Steps signImage s8 11 11 _ :=
        symRun_reloc sgSymWctPost sgIndepWctPost hsubPost s8 hpc8' hoblPost
      set s9 := sgSymWctPost.res.st.toState s8
        (sgSymWctPost.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 83) - 0x1000#64))
      have hregs9 : RegsPreserved [.x5, .x6, .x22, .x27] s8 s9 := SymState.regsPreserved sgPresWctPost s8 _
      have hs9_sp : s9.getReg .x2 = SP_INIT := by rw [hregs9 .x2 (by decide), hs8_sp]
      have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 (j + 1) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_22, bv_ofNat_add]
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
      have hmem9_out : MemEqOutside [(0x1600, 0x1650)] s8 s9 := by
        intro a ha
        have h1 := ha (0x1600, 0x1650) (by simp)
        simp only [s9, SymState.toState_getMem, sgSymWctPost.res, memEval, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8]
        have hne0 : a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
          intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at h1
          unfold WCT_K at hjlt; omega
        have hne8 : a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
          intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at h1
          unfold WCT_K at hjlt; omega
        simp [hne0, hne8]
      have hsig9 : SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (sigNodes ++ chainsJ ++ authJ) s9 :=
        hsig8.of_lowMemEq
          (LowMemEq.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; decide))
          (by rw [← wctSigBase_step j]; exact wctSigBase_bound j hjlt)
      have hdig9 : DigValid mAns s9 :=
        hdig8.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; omega)
      have hcnt9 : WctCntTableValid s9 :=
        wctCntValid_of_memEqOutside hcnt8 hmem9_out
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
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          simp only [hne, ↓reduceIte, List.reverse_cons]
          have hget : (roots.reverse ++ [rootJ])[k]'(by simp [hlen]) = rootJ := by
            rw [List.getElem_append_right (by simp [hlen])]; simp [hlen]
          rw [hget]; exact ⟨rfl, rfl⟩
        · have hne00 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne08 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne80 : ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne88 : ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1600 by rfl, bv_ofNat_add, bv_ofNat_add,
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
        have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 94) := by
          simp only [s9, SymState.toState_pc, sgSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hj4, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 83)) 0x2c#64
        rw [signWctLoop_zero]
        refine (SimRun.of_steps_val ((rootJ :: roots).reverse, sigNodes ++ chainsJ ++ authJ) hstPost).conseq
          (m₂ := 11 + WCT_ITER_STEPS * 0) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hpc9, hs9_sp, hs9_26, hs9_27, by simp [hlen, WCT_K, hj4],
          by rwa [hj4] at hsig9,
          fun k hk => hfroot9 k (by simp [hlen] at hk; omega), by dsimp; omega, by dsimp; omega⟩
      | succ rem'' =>
        have hlt5 : j + 1 < 5 := by unfold WCT_K at hjrem; omega
        have hpc9 : s9.pc = SG_PC_sign_wct_loop := by
          simp only [s9, SymState.toState_pc, sgSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hlt5, decide_true, ↓reduceIte]
          decide
        have hrec := ih (j + 1) (rootJ :: roots) (sigNodes ++ chainsJ ++ authJ) s9
          (by omega) (by omega) (by simp [hlen])
          hpc9 hs9_sp hs9_22 hs9_26 hs9_27 hsig9 hdig9 hcnt9 hfroot9
        refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 11 + WCT_ITER_STEPS * (rem'' + 1)) le_rfl ?_
        rintro t res c ⟨c', ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot, hst', hcy'⟩, _, rfl⟩ _
        exact ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot,
          by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩)).conseq
      (m₂ := WCT_ITER_STEPS * (rem' + 1)) (wct_step_bound hkSh hkWu) ?_
    rintro t res cost ⟨s8, resBt, c1, c2, ⟨cB, ⟨_, _, _, _, _, _, hcyB⟩, hstB, rfl⟩, _,
      ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot,
      wct_cost_steps_bound hkSh hkWu hstB hst2,
      wct_cost_cycles_bound hkSh hkWu hcyB hcy2⟩

/-! ============================================================================
    SECTION 7: Phase 4 — ForestRoot Hash (`0x1178..0x122c`)
    ============================================================================ -/

private theorem signForestRoot_spec (skSeed r : BitVec 128) (ctrFts pos : Nat)
    (treeRoots wctSigNodes : List Node)
    (_hpos : pos < 2 ^ 40) (hlen : treeRoots.length = WCT_K)
    (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 94))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs26 : s.getReg .x26 = BitVec.ofNat 64 pos)
    (hs27 : s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hsig : SigPrefixInv skSeed r ctrFts 80 wctSigNodes s)
    (hfroot : ∀ k (hk : k < treeRoots.length),
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (treeRoots[k]'hk) ∧
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (treeRoots[k]'hk)) :
    SimRun signImage s (hQuery (wireForestRoot pos treeRoots)) 46
      (fun t frAns cost =>
        t.pc = SG_PC_sign_ht_loop ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = nodeLo0 (ansNode frAns) ∧
        t.getReg .x24 = nodeLo1 (ansNode frAns) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNode frAns)) ∧
        t.getReg .x26 = BitVec.ofNat 64 pos ∧
        t.getReg .x27 = BitVec.ofNat 64 80 ∧
        SigPrefixInv skSeed r ctrFts 80 wctSigNodes t ∧
        cost = ⟨46, 305, 2, 1⟩) := by
  have hsubPre : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 94)) sgBlkFrPre :=
    CodeAt.sub codeAt_signTop 94 37 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 132)) sgBlkFrPost :=
    CodeAt.sub codeAt_signTop 132 8 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[131]? = some 0x00000073#32 := rfl
  have hstPre : Steps signImage s 37 37 _ := symRun_reloc sgSymFrPre sgIndepFrPre hsubPre s hpc trivial
  set sPre := sgSymFrPre.res.st.toState s
    (sgSymFrPre.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s sPre :=
    SymState.regsPreserved sgPresFrPre s _
  have hpcPre : sPre.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 131) := by
    simp only [sPre, SymState.toState_pc, sgSymFrPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 94)) 0x94#64
  have hPre_x5 : sPre.getReg .x5 = 0#64 := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval]
  have hPre_x10 : sPre.getReg .x10 = ADDR_HBUF := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 (64 * 2) := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval]
  have hPre_x12 : sPre.getReg .x12 = ADDR_HOUT := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch signImage sPre = some (.base .ECALL) := by
    rw [top_fetch_eq 131 _ hecall_code sPre hpcPre, decode_ecall]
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
    sgSymFrPost.res.st.toState u (sgSymFrPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 132) - 0x1000#64))
  have hAll := SimRun.then_steps hPreHash (f := postOut) (k := 8) (cyc := 8)
    (fun u ans _ ⟨_, ⟨hu, _⟩, _, _⟩ _ => by
      subst hu
      have hpcU : (writeHash sPre ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
        rw [writeHash_pc, hpcPre, BitVec.add_assoc]; rfl
      exact symRun_reloc sgSymFrPost sgIndepFrPost hsubPost (writeHash sPre ans) hpcU trivial)
  refine hAll.conseq (m₂ := 46) (by omega) ?_
  rintro t frAns cost ⟨u, c1, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words sPre frAns
  rw [hPre_x12] at hw
  have hregsPost : RegsPreserved [.x7, .x22, .x23, .x24, .x25, .x27]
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsig.of_lowMemEq hlowAll (by decide), ?_⟩
  · simp only [postOut, SymState.toState_pc, sgSymFrPost.res, E.eval]
    decide
  · rw [hregsPost .x2 (by decide), writeHash_getReg, hregsPre .x2 (by decide), hsp]
  · simp [postOut, sgSymFrPost.res, RegFile.get, E.eval]
  · simp only [postOut, SymState.toState_getReg, sgSymFrPost.res, RegFile.get, E.eval]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_ansNode]
  · simp only [postOut, SymState.toState_getReg, sgSymFrPost.res, RegFile.get, E.eval]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_ansNode]
  · simp only [postOut, SymState.toState_getReg, sgSymFrPost.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeHiBit_eq_and1]
  · rw [hregsPost .x26 (by decide), writeHash_getReg, hregsPre .x26 (by decide), hs26]
  · simp [postOut, sgSymFrPost.res, RegFile.get, E.eval]
  · simp [ExecCost.add, blocks_wireForestRoot, ORACLE_QUERY_RISCV_CYCLES]

/-! ============================================================================
    SECTION 8: Phase 5 — Hypertree Search & Build Loop (`sign_ht_loop`)
    ============================================================================ -/

private def hwotsLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x28, .x29, .x30, .x31]

/-- Symbolic-fuel lockstep simulation of `sign_hwots_loop` (`idx 166..180`) against
    `searchLoop (fun c => wireHWots l tree leaf c curRoot) decodeWots fuel ctr`. -/
private theorem signHWots_loop (l tree leaf : Nat) (curRoot : Node)
    (hl : l < D_LAYERS) (hlf : leaf < 4096) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = M_WOTS →
      s.pc = SG_PC_sign_hwots_loop →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = packHWotsBase l leaf curRoot →
      s.getReg .x21 = BitVec.ofNat 64 M_WOTS →
      HbufHWotsTail tree curRoot s →
      SimRun signImage s
        (searchLoop (fun c => wireHWots l tree leaf c curRoot) decodeWots fuel ctr)
        (145 * fuel)
        (fun t res cost =>
          cost.steps ≤ 145 * fuel ∧
          cost.cycles ≤ 274 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrL, vHt) =>
              ctrL < M_WOTS ∧
              t.pc = SG_PC_sign_hwots_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              RegsPreserved hwotsLoopClob s t ∧
              LowMemEq s t ∧
              (∀ i : Fin 20, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val)) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hwots_loop sgBlkHWotsPre := by
    simpa [sgBlkHWotsPre, SG_PC_sign_hwots_loop] using
      CodeAt.sub codeAt_signTop 166 9 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 177)) sgBlkHWotsChk :=
    CodeAt.sub codeAt_signTop 177 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 178)) sgBlkHWotsNext :=
    CodeAt.sub codeAt_signTop 178 2 (by rw [signTopCode_len]; decide)
  have hsubFail : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 180)) sgBlkHWotsFail :=
    CodeAt.sub codeAt_signTop 180 1 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[175]? = some 0x00000073#32 := rfl
  have hjal_dw_code : signTopCode[176]? = some 0x1f8000ef#32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx8 hx9 hx21 htail
    have hctr_lt : ctr < M_WOTS := by omega
    have hctr_u24 : ctr < 2 ^ 24 := lt_trans hctr_lt (by unfold M_WOTS; omega)
    -- 1. sgBlkHWotsPre (9 steps)
    have hstPre : Steps signImage s 9 9 _ := symRun_reloc sgSymHWotsPre sgIndepHWotsPre hsubPre s hpc trivial
    set s1 := sgSymHWotsPre.res.st.toState s
      (sgSymHWotsPre.res.pc.eval s + (SG_PC_sign_hwots_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHWotsPre s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 175) := by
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
      rw [top_fetch_eq 175 _ hecall_code s1 hpc1, decode_ecall]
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
        exact pack_wireHWots_w0_sign l leaf ctr curRoot (by unfold D_LAYERS at hl; omega) hlf hctr_u24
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
      (m₂ := 135 + 145 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × (Fin 20 → Fin 64))) (c : ExecCost) =>
        c.steps ≤ 135 + 145 * fuel' ∧
        c.cycles ≤ 135 + 274 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrL, vHt) =>
            ctrL < M_WOTS ∧
            t.pc = SG_PC_sign_hwots_ok ∧
            t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            RegsPreserved hwotsLoopClob s t ∧
            LowMemEq s t ∧
            (∀ i : Fin 20, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val))
      (fun sHash wAns c1 ⟨cH, ⟨hsH, hcH⟩, _, _⟩ _ => by
      subst hsH
      have hpcH : (writeHash s1 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 176) := by
        rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
      have hwOut := writeHash_getMem_words s1 wAns
      rw [hs1_x12] at hwOut
      -- 2. jal ra, decode_wots (1 step) + decodeWots_spec (kDw <= 130)
      have hfJalDw : fetch signImage (writeHash s1 wAns) = some (.base (.JAL .x1 0x1f8#21)) := by
        rw [top_fetch_eq 176 _ hjal_dw_code _ hpcH, decode_jal_dw]
      have hstJalDw := Steps.of_jal_ra hfJalDw
      set s2 := ((writeHash s1 wAns).setReg .x1 ((writeHash s1 wAns).pc + 4#64)).setPC
        ((writeHash s1 wAns).pc + signExtend21 0x1f8#21)
      have hpc2 : s2.pc = SG_PC_decode_wots := by
        change (writeHash s1 wAns).pc + signExtend21 0x1f8#21 = _; rw [hpcH]; decide
      have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 177) := by
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
      have hs2_m0 : s2.getMem ADDR_HOUT = wAns.extractLsb' 0 64 := by
        dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hwOut.1]
      have hs2_m1 : s2.getMem (ADDR_HOUT + 8#64) = wAns.extractLsb' 64 64 := by
        dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hwOut.2.1]
      obtain ⟨kDw, s3, hkDw, hstDw, hpc3, hdec3, hregs3, hmem3⟩ :=
        decodeWots_spec codeAt_decodeWots_sign wAns s2 hpc2 hs2_m0 hs2_m1
      have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 177) := by
        rw [hpc3, hs2_ra]; decide
      -- 3. sgBlkHWotsChk (1 step)
      have hstChk : Steps signImage s3 1 1 _ := symRun_reloc sgSymHWotsChk sgIndepHWotsChk hsubChk s3 hpc3' trivial
      set s4 := sgSymHWotsChk.res.st.toState s3
        (sgSymHWotsChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 177) - 0x1000#64))
      have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHWotsChk s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHWotsChk s3 _
      have hregs_s_s4 : RegsPreserved hwotsLoopClob s s4 := by
        have h1w : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s (writeHash s1 wAns) :=
          hregs1.trans (writeHash_regsPreserved [] s1 wAns) (fun _ h => h) (by simp)
        have hw2 : RegsPreserved [.x1] (writeHash s1 wAns) s2 :=
          (setReg_regsPreserved (by decide) _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have h12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s2 :=
          h1w.trans hw2 (by decide) (by decide)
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
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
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
      have hStepDwChk : Steps signImage (writeHash s1 wAns) (1 + kDw + 1) (1 + kDw + 1) s4 :=
        Steps.of_eq ((hstJalDw.trans hstDw).trans hstChk) (by omega) (by omega)
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
        rw [hregs3 .x8 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs1 .x8 (by decide), hx8]
      cases hdw : decodeWots wAns with
      | some vHt =>
        rw [hdw] at hdec3
        rcases hdec3 with ⟨hs3_10, hdig3⟩
        have hpc4 : s4.pc = SG_PC_sign_hwots_ok := by
          simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hs3_10,
            show (1#64 != 0#64) = true by decide, ↓reduceIte]
          decide
        refine (SimRun.of_steps_val (some (ctr, vHt)) hStepDwChk).conseq
          (m₂ := 135 + 145 * fuel') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by dsimp; omega, by dsimp; omega, hctr_lt, hpc4, by rw [hregs4 .x8 (by simp), hs3_8],
          hregs_s_s4, hlow4, fun i => by unfold MachineState.getByte; rw [hmem4]; exact hdig3 i⟩
      | none =>
        rw [hdw] at hdec3
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 178) := by
          simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hdec3,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 177)) 4#64
        -- 4. sgBlkHWotsNext (2 steps)
        have hstNext : Steps signImage s4 2 2 _ :=
          symRun_reloc sgSymHWotsNext sgIndepHWotsNext hsubNext s4 hpc4 trivial
        set s5 := sgSymHWotsNext.res.st.toState s4
          (sgSymHWotsNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 178) - 0x1000#64))
        have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHWotsNext s4 _
        have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilHWotsNext s4 _
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregs4 .x8 (by simp), hs3_8]
        have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 M_WOTS := by rw [hregs_s_s4 .x21 (by decide), hx21]
        have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 M_WOTS) = decide (ctr + 1 < M_WOTS) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
          exact bv_ofNat_slt_small (by unfold M_WOTS at hcf; omega) (by unfold M_WOTS; omega)
        cases fuel' with
        | zero =>
          have hge : ¬ (ctr + 1 < M_WOTS) := by omega
          have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 180) := by
            simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_21, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 178)) 8#64
          -- 5. sgBlkHWotsFail (1 step): jal x0, sign_fail
          have hstFailJ : Steps signImage s5 1 1 _ :=
            symRun_reloc sgSymHWotsFail sgIndepHWotsFail hsubFail s5 hpc5 trivial
          set s6 := sgSymHWotsFail.res.st.toState s5
            (sgSymHWotsFail.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 180) - 0x1000#64))
          have hpc6 : s6.pc = SG_PC_sign_fail := by
            simp only [s6, SymState.toState_pc, sgSymHWotsFail.res, E.eval]
            decide
          have hStepFail : Steps signImage (writeHash s1 wAns) (1 + kDw + 1 + 2 + 1) (1 + kDw + 1 + 2 + 1) s6 :=
            Steps.of_eq ((hStepDwChk.trans hstNext).trans hstFailJ) (by omega) (by omega)
          rw [searchLoop_zero]
          refine (SimRun.of_steps_val none hStepFail).conseq (m₂ := 135 + 145 * 0) (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨by dsimp; omega, by dsimp; omega, hpc6⟩
        | succ fuel'' =>
          have hlt : ctr + 1 < M_WOTS := by omega
          have hpc5 : s5.pc = SG_PC_sign_hwots_loop := by
            simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_21, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hregs_s_s5 : RegsPreserved hwotsLoopClob s s5 :=
            hregs_s_s4.trans hregs5 (fun _ h => h) (by decide)
          have hlow5 : LowMemEq s s5 := fun a ha => (hmem5 a).trans (hlow4 a ha)
          have hStepNext : Steps signImage (writeHash s1 wAns) (1 + kDw + 1 + 2) (1 + kDw + 1 + 2) s5 :=
            Steps.of_eq (hStepDwChk.trans hstNext) (by omega) (by omega)
          have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
            (by simp only [s5, SymState.toState_getReg, sgSymHWotsNext.res, RegFile.get, E.eval, BinOp.eval,
                  hs4_8, bv_ofNat_add])
            (by rw [hregs_s_s5 .x9 (by decide), hx9])
            (by rw [hregs_s_s5 .x21 (by decide), hx21])
            ⟨by rw [hmem5]; exact htail4.1,
             by rw [hmem5]; exact htail4.2.1,
             by rw [hmem5]; exact htail4.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.2.2.1,
             by rw [hmem5]; exact htail4.2.2.2.2.2.2⟩
          refine (SimRun.steps_then hStepNext hrec).conseq (m₂ := 135 + 145 * (fuel'' + 1)) (by omega) ?_
          rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
          cases res with
          | none => exact hmatch
          | some p =>
            rcases hmatch with ⟨hplt, hpc_t, ht8, hregs_t, hlow_t, hdig_t⟩
            exact ⟨hplt, hpc_t, ht8, hregs_s_s5.trans hregs_t (fun _ h => h) (fun _ h => h),
              hlow5.trans hlow_t, hdig_t⟩)).conseq
      (m₂ := 145 * (fuel' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-- Write the 3 little-endian bytes of `ctrL` to `LAYOUT_SIG + OFF_CTR_HT + 3*l + {0,1,2}` (`idx 181..190`). -/
private theorem writeCtrHt_steps (l ctrL : Nat) (ctrs : List (BitVec 24))
    (hl : l < D_LAYERS) (s : MachineState)
    (hpc : s.pc = SG_PC_sign_hwots_ok)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctrL)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 l)
    (hctr : CtrHtPrefixInv l ctrs s) :
    ∃ t : MachineState,
      Steps signImage s 10 10 t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 191) ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x0E38, 0x0E50)] s t ∧
      (∀ a : Word, a.toNat < 0xe3f → t.getByte a = s.getByte a) ∧
      CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) t := by
  have hsubAddr : CodeAt signImage SG_PC_sign_hwots_ok sgBlkCtrAddr := by
    simpa [sgBlkCtrAddr, SG_PC_sign_hwots_ok] using
      CodeAt.sub codeAt_signTop 181 5 (by rw [signTopCode_len]; decide)
  have hsubSh1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 187)) sgBlkCtrSh1 :=
    CodeAt.sub codeAt_signTop 187 1 (by rw [signTopCode_len]; decide)
  have hsubSh2 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 189)) sgBlkCtrSh2 :=
    CodeAt.sub codeAt_signTop 189 1 (by rw [signTopCode_len]; decide)
  have hsb0_code : signTopCode[186]? = some 0x00828023#32 := rfl
  have hsb1_code : signTopCode[188]? = some 0x006280a3#32 := rfl
  have hsb2_code : signTopCode[190]? = some 0x00628123#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  -- 1. sgBlkCtrAddr (5 steps): x5 = 0xE40 + 3*l
  have hstAddr : Steps signImage s 5 5 _ := symRun_reloc sgSymCtrAddr sgIndepCtrAddr hsubAddr s hpc trivial
  set s1 := sgSymCtrAddr.res.st.toState s
    (sgSymCtrAddr.res.pc.eval s + (SG_PC_sign_hwots_ok - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved sgPresCtrAddr s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilCtrAddr s _
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 186) := by
    simp only [s1, SymState.toState_pc, sgSymCtrAddr.res, E.eval]
    exact bv_reloc_pc0 SG_PC_sign_hwots_ok 0x14#64
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
    simp only [s1, SymState.toState_getReg, sgSymCtrAddr.res, RegFile.get, E.eval, BinOp.eval,
      hx22, hsh1, bv_ofNat_shl, bv_ofNat_add]
    congr 1; simp [LAYOUT_SIG, OFF_CTR_HT]; omega
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 ctrL := by rw [hregs1 .x8 (by decide), hx8]
  -- Helper for address validity & MemEqOutside of byte writes in [0xE40, 0xE4F)
  have haddr_add : ∀ b < 3, BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) + BitVec.ofNat 64 b =
      BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b) := fun b _ => bv_ofNat_add _ _
  have hval_b : ∀ b < 3, accessValid (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) 1 = true :=
    fun b hb => accessValid_of_nat _ 1
      (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)]
          simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS, MEMORY_BYTES] at *; omega) (by omega)
  have hmeo_sb : ∀ (u : MachineState) (b : Nat) (hb : b < 3) (v : BitVec 8),
      MemEqOutside [(0x0E38, 0x0E50)] u (u.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) v) := by
    intro u b hb v
    apply setByte_memEqOutside
    intro addr haddr heq
    have h1 := haddr (0x0E38, 0x0E50) (by simp)
    rw [heq, alignToDword_toNat,
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)] at h1
    simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hl h1; omega
  -- 2. sb x8, 0(x5) (1 step)
  have hfsb0 : fetch signImage s1 = some (.base (.SB .x5 .x8 0#12)) := by
    rw [top_fetch_eq 186 _ hsb0_code s1 hpc1, decode_sb_c0]
  have ha0 : s1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0) := by
    rw [hs1_5]; simp [signExtend12]
  have hstSb0 := Steps.of_sb hfsb0 (by rw [ha0]; exact hval_b 0 (by decide))
  set s2 := (s1.setByte (s1.getReg .x5 + signExtend12 0#12) ((s1.getReg .x8).truncate 8)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 187) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hs2_reg : RegsPreserved [] s1 s2 :=
    (setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 3. sgBlkCtrSh1 (1 step): x6 = x8 >>> 8
  have hstSh1 : Steps signImage s2 1 1 _ := symRun_reloc sgSymCtrSh1 sgIndepCtrSh1 hsubSh1 s2 hpc2 trivial
  set s3 := sgSymCtrSh1.res.st.toState s2
    (sgSymCtrSh1.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 187) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved sgPresCtrSh1 s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil sgMemNilCtrSh1 s2 _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 188) := by
    simp only [s3, SymState.toState_pc, sgSymCtrSh1.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 187)) 4#64
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
    rw [hregs3 .x5 (by decide), hs2_reg .x5 (by simp), hs1_5]
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 ctrL >>> 8 := by
    simp only [s3, SymState.toState_getReg, sgSymCtrSh1.res, RegFile.get, E.eval, BinOp.eval, hsh8,
      hs2_reg .x8 (by simp), hs1_8]
  -- 4. sb x6, 1(x5) (1 step)
  have hfsb1 : fetch signImage s3 = some (.base (.SB .x5 .x6 1#12)) := by
    rw [top_fetch_eq 188 _ hsb1_code s3 hpc3, decode_sb_c1]
  have ha1 : s3.getReg .x5 + signExtend12 1#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1) := by
    rw [hs3_5, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, haddr_add 1 (by decide)]
  have hstSb1 := Steps.of_sb hfsb1 (by rw [ha1]; exact hval_b 1 (by decide))
  set s4 := (s3.setByte (s3.getReg .x5 + signExtend12 1#12) ((s3.getReg .x6).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 189) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hs4_reg : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 5. sgBlkCtrSh2 (1 step): x6 = x8 >>> 16
  have hstSh2 : Steps signImage s4 1 1 _ := symRun_reloc sgSymCtrSh2 sgIndepCtrSh2 hsubSh2 s4 hpc4 trivial
  set s5 := sgSymCtrSh2.res.st.toState s4
    (sgSymCtrSh2.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 189) - 0x1000#64))
  have hregs5 : RegsPreserved [.x6] s4 s5 := SymState.regsPreserved sgPresCtrSh2 s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilCtrSh2 s4 _
  have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 190) := by
    simp only [s5, SymState.toState_pc, sgSymCtrSh2.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 189)) 4#64
  have hs5_5 : s5.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
    rw [hregs5 .x5 (by decide), hs4_reg .x5 (by simp), hs3_5]
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 ctrL >>> 16 := by
    simp only [s5, SymState.toState_getReg, sgSymCtrSh2.res, RegFile.get, E.eval, BinOp.eval, hsh16,
      hs4_reg .x8 (by simp), hregs3 .x8 (by decide), hs2_reg .x8 (by simp), hs1_8]
  -- 6. sb x6, 2(x5) (1 step)
  have hfsb2 : fetch signImage s5 = some (.base (.SB .x5 .x6 2#12)) := by
    rw [top_fetch_eq 190 _ hsb2_code s5 hpc5, decode_sb_c2]
  have ha2 : s5.getReg .x5 + signExtend12 2#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2) := by
    rw [hs5_5, show signExtend12 2#12 = BitVec.ofNat 64 2 by decide, haddr_add 2 (by decide)]
  have hstSb2 := Steps.of_sb hfsb2 (by rw [ha2]; exact hval_b 2 (by decide))
  set t := (s5.setByte (s5.getReg .x5 + signExtend12 2#12) ((s5.getReg .x6).truncate 8)).setPC (s5.pc + 4#64)
  have hpct : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 191) := by
    change s5.pc + 4#64 = _; rw [hpc5, BitVec.add_assoc]; rfl
  have hregs_all : RegsPreserved [.x5, .x6] s t := by
    have r6 : RegsPreserved [] s5 t :=
      (setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have h02 : RegsPreserved [.x5, .x6] s s2 := hregs1.trans hs2_reg (fun _ h => h) (by simp)
    have h03 : RegsPreserved [.x5, .x6] s s3 := h02.trans hregs3 (fun _ h => h) (by decide)
    have h04 : RegsPreserved [.x5, .x6] s s4 := h03.trans hs4_reg (fun _ h => h) (by simp)
    have h05 : RegsPreserved [.x5, .x6] s s5 := h04.trans hregs5 (fun _ h => h) (by decide)
    exact h05.trans r6 (fun _ h => h) (by simp)
  have hmem_all : MemEqOutside [(0x0E38, 0x0E50)] s t := by
    have m2 : MemEqOutside [(0x0E38, 0x0E50)] s1 s2 := fun a ha => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, ha0]; exact hmeo_sb s1 0 (by decide) _ a ha
    have m4 : MemEqOutside [(0x0E38, 0x0E50)] s3 s4 := fun a ha => by
      dsimp only [s4]; rw [MachineState.getMem_setPC, ha1]; exact hmeo_sb s3 1 (by decide) _ a ha
    have m6 : MemEqOutside [(0x0E38, 0x0E50)] s5 t := fun a ha => by
      dsimp only [t]; rw [MachineState.getMem_setPC, ha2]; exact hmeo_sb s5 2 (by decide) _ a ha
    exact ((((MemEqOutside.trans (fun a _ => hmem1 a) m2).trans (fun a _ => hmem3 a)).trans m4).trans
      (fun a _ => hmem5 a)).trans m6
  have hne_addr : ∀ {l1 l2 b1 b2 : Nat}, l1 < D_LAYERS → l2 < D_LAYERS → b1 < 3 → b2 < 3 →
      (l1 ≠ l2 ∨ b1 ≠ b2) →
      BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l1 + b1) ≠
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l2 + b2) := by
    intro l1 l2 b1 b2 hl1 hl2 hb1 hb2 hne heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)] at h1
    omega
  have hs2_eq : ∀ a, s2.getMem a =
      (s1.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) ((BitVec.ofNat 64 ctrL).truncate 8)).getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, ha0, hs1_8]
  have hs4_eq : ∀ a, s4.getMem a =
      ((s1.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) ((BitVec.ofNat 64 ctrL).truncate 8)).setByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) ((BitVec.ofNat 64 ctrL >>> 8).truncate 8)).getMem a := fun a => by
    dsimp only [s4]; rw [MachineState.getMem_setPC, ha1, hs3_6]
    exact getMem_setByte_congr (fun x => (hmem3 x).trans (hs2_eq x)) _ _ a
  have htb_all : ∀ a : Word, t.getByte a =
      (((s1.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) ((BitVec.ofNat 64 ctrL).truncate 8)).setByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) ((BitVec.ofNat 64 ctrL >>> 8).truncate 8)).setByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2)) ((BitVec.ofNat 64 ctrL >>> 16).truncate 8)).getByte a := by
    intro a
    unfold MachineState.getByte
    dsimp only [t]; rw [MachineState.getMem_setPC, ha2, hs5_6]
    rw [getMem_setByte_congr (fun x => (hmem5 x).trans (hs4_eq x)) _ _ _]
  refine ⟨t, Steps.of_eq (((((hstAddr.trans hstSb0).trans hstSh1).trans hstSb1).trans hstSh2).trans hstSb2) rfl rfl,
    hpct, hregs_all, hmem_all, ?_, ⟨by simp [hctr.hlen], ?_⟩⟩
  · intro a ha
    have hA : ∀ b < 3, a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b) := by
      intro b hb heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)] at h1
      unfold LAYOUT_SIG OFF_CTR_HT at h1; omega
    rw [htb_all, getByte_setByte_ne _ _ _ _ (hA 2 (by decide)), getByte_setByte_ne _ _ _ _ (hA 1 (by decide)),
        getByte_setByte_ne _ _ _ _ (hA 0 (by decide))]
    unfold MachineState.getByte; rw [hmem1]
  intro l' hl' b hb
  have htb : t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l' + b)) =
      (((s1.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) ((BitVec.ofNat 64 ctrL).truncate 8)).setByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) ((BitVec.ofNat 64 ctrL >>> 8).truncate 8)).setByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2)) ((BitVec.ofNat 64 ctrL >>> 16).truncate 8)).getByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l' + b)) := by
    unfold MachineState.getByte
    dsimp only [t]; rw [MachineState.getMem_setPC, ha2, hs5_6]
    rw [getMem_setByte_congr (fun x => (hmem5 x).trans (hs4_eq x)) _ _ _]
  rw [htb]
  by_cases hll : l' = l
  · subst hll
    have hget : (BitVec.ofNat 24 ctrL :: ctrs).reverse[l']'(by simp [hctr.hlen]) = BitVec.ofNat 24 ctrL := by
      simp only [List.reverse_cons]
      rw [List.getElem_append_right (by simp [hctr.hlen])]; simp [hctr.hlen]
    rw [hget]
    have hbc : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    rcases hbc with rfl | rfl | rfl
    · rw [getByte_setByte_ne _ _ _ _ (hne_addr hl hl (by decide) (by decide) (Or.inr (by decide))),
          getByte_setByte_ne _ _ _ _ (hne_addr hl hl (by decide) (by decide) (Or.inr (by decide))),
          getByte_setByte_eq]
      simpa using bv_shr_truncate8_eq_extract24 ctrL 0 (by decide)
    · rw [getByte_setByte_ne _ _ _ _ (hne_addr hl hl (by decide) (by decide) (Or.inr (by decide))),
          getByte_setByte_eq]
      simpa using bv_shr_truncate8_eq_extract24 ctrL 1 (by decide)
    · rw [getByte_setByte_eq]
      simpa using bv_shr_truncate8_eq_extract24 ctrL 2 (by decide)
  · have hl'lt : l' < l := by omega
    rw [getByte_setByte_ne _ _ _ _ (hne_addr (by omega) hl hb (by decide) (Or.inl hll)),
        getByte_setByte_ne _ _ _ _ (hne_addr (by omega) hl hb (by decide) (Or.inl hll)),
        getByte_setByte_ne _ _ _ _ (hne_addr (by omega) hl hb (by decide) (Or.inl hll))]
    have hs1_gb : s1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l' + b)) =
        s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l' + b)) := by
      unfold MachineState.getByte; rw [hmem1]
    rw [hs1_gb]
    have hget : (BitVec.ofNat 24 ctrL :: ctrs).reverse[l']'(by simp [hctr.hlen]; omega) =
        ctrs.reverse[l']'(by simp [hctr.hlen, hl'lt]) := by
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by simp [hctr.hlen, hl'lt])
    rw [hget]
    exact hctr.hbytes l' hl'lt b hb

private def HT_ITER_STEPS  : Nat := 2334000000
private def HT_ITER_CYCLES : Nat := 4485000000

private theorem ht_bt_step_bound {hl rem' : Nat} (hhl : hl = 8 ∨ hl = 9) :
    14 + (46 + subtreeMaxSteps false hl) + (9 + HT_ITER_STEPS * rem') ≤
      14 + 13374000 + HT_ITER_STEPS * rem' := by
  simp only [subtreeMaxSteps, leafMaxSteps, Bool.false_eq_true, ↓reduceIte]
  rcases hhl with rfl | rfl <;> omega

private theorem ht_bt_cost_steps {hl rem' cBs cTs : Nat} (hhl : hl = 8 ∨ hl = 9)
    (hB : cBs ≤ 46 + subtreeMaxSteps false hl) (hT : cTs ≤ 9 + HT_ITER_STEPS * rem') :
    14 + cBs + cTs ≤ 14 + 13374000 + HT_ITER_STEPS * rem' := by
  simp only [subtreeMaxSteps, leafMaxSteps, Bool.false_eq_true, ↓reduceIte] at hB
  rcases hhl with rfl | rfl <;> omega

private theorem ht_bt_cost_cycles {hl rem' cBc cTc : Nat} (hhl : hl = 8 ∨ hl = 9)
    (hB : cBc ≤ 46 + subtreeMaxCycles false hl) (hT : cTc ≤ 9 + HT_ITER_CYCLES * rem') :
    14 + cBc + cTc ≤ 14 + 100000000 + HT_ITER_CYCLES * rem' := by
  rcases hhl with rfl | rfl
  · have hsub : subtreeMaxCycles false 8 = 49983750 := rfl
    rw [hsub] at hB; omega
  · have hsub : subtreeMaxCycles false 9 = 99967750 := rfl
    rw [hsub] at hB; omega

private theorem ht_iter_step_bound {kH rem' : Nat} (hkH : kH ≤ 1) :
    2 + kH + 23 + 145 * M_WOTS + (14 + 13374000 + HT_ITER_STEPS * rem') ≤
      HT_ITER_STEPS * (rem' + 1) := by
  simp only [HT_ITER_STEPS, M_WOTS]; omega

private theorem ht_iter_cost_steps {kH rem' cWs c2s : Nat} (hkH : kH ≤ 1)
    (hW : cWs ≤ 145 * M_WOTS) (h2 : c2s ≤ 14 + 13374000 + HT_ITER_STEPS * rem') :
    2 + kH + 23 + cWs + c2s ≤ HT_ITER_STEPS * (rem' + 1) := by
  simp only [HT_ITER_STEPS, M_WOTS] at hW h2 ⊢; omega

private theorem ht_iter_cost_cycles {kH rem' cWc c2c : Nat} (hkH : kH ≤ 1)
    (hW : cWc ≤ 274 * M_WOTS) (h2 : c2c ≤ 14 + 100000000 + HT_ITER_CYCLES * rem') :
    2 + kH + 23 + cWc + c2c ≤ HT_ITER_CYCLES * (rem' + 1) := by
  simp only [HT_ITER_CYCLES, M_WOTS] at hW h2 ⊢; omega

private theorem signHt_loop (skSeed r : BitVec 128) (ctrFts : Nat) :
    ∀ (rem l remPos : Nat) (curRoot : Node) (sigNodes : List Node) (ctrs : List (BitVec 24))
      (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 40 →
      s.pc = SG_PC_sign_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x22 = BitVec.ofNat 64 l →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      s.getReg .x26 = BitVec.ofNat 64 remPos →
      s.getReg .x27 = BitVec.ofNat 64 (htSigBase l) →
      SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s →
      CtrHtPrefixInv l ctrs s →
      SimRun signImage s (signHtLoop skSeed rem remPos curRoot sigNodes ctrs) (HT_ITER_STEPS * rem)
        (fun t res cost =>
          cost.steps ≤ HT_ITER_STEPS * rem ∧
          cost.cycles ≤ HT_ITER_CYCLES * rem ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (allNodes, ctrsHt) =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 204) ∧
              SigPrefixInv skSeed r ctrFts TOTAL_NODES allNodes t ∧
              ctrsHt.length = D_LAYERS ∧
              (∀ l : Fin D_LAYERS, ∀ b < 3,
                t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
                  (ctrsHt.getD l.val 0).extractLsb' (8 * b) 8)) := by
  have hsubH0 : CodeAt signImage SG_PC_sign_ht_loop sgBlkHtH0 := by
    simpa [sgBlkHtH0, SG_PC_sign_ht_loop] using
      CodeAt.sub codeAt_signTop 140 2 (by rw [signTopCode_len]; decide)
  have hsubH1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 142)) sgBlkHtH1 :=
    CodeAt.sub codeAt_signTop 142 1 (by rw [signTopCode_len]; decide)
  have hsubSetup : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 143)) sgBlkHtSetup :=
    CodeAt.sub codeAt_signTop 143 23 (by rw [signTopCode_len]; decide)
  have hsubCP : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 191)) sgBlkHtCallP :=
    CodeAt.sub codeAt_signTop 191 3 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 195)) sgBlkHtPost :=
    CodeAt.sub codeAt_signTop 195 9 (by rw [signTopCode_len]; decide)
  have hjal_bt_code : signTopCode[194]? = some 0x26c000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot sigNodes ctrs s _ hlrem hremPos hpc hsp hs22 hs23 hs24 hs25 hs26 hs27 hsig hctr
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    set hl := htHeight l
    have hhl_rng : hl = 8 ∨ hl = 9 := by unfold hl htHeight; split_ifs <;> simp
    have hhl_mod64 : (BitVec.ofNat 64 hl).toNat % 64 = hl := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    -- 1. Set x19 = hl (2 or 3 steps)
    have hstH0 : Steps signImage s 2 2 _ := symRun_reloc sgSymHtH0 sgIndepHtH0 hsubH0 s hpc trivial
    set s1 := sgSymHtH0.res.st.toState s (sgSymHtH0.res.pc.eval s + (SG_PC_sign_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x19] s s1 := SymState.regsPreserved sgPresHtH0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilHtH0 s _
    have hStepH : ∃ (kH : Nat) (s2 : MachineState),
        kH ≤ 1 ∧ Steps signImage s1 kH kH s2 ∧
        s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 143) ∧
        s2.getReg .x19 = BitVec.ofNat 64 hl ∧
        RegsPreserved [.x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hl0 : l = 0
      · have hhl9 : hl = 8 := by simp [hl, htHeight, hl0]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 142) := by
          simp only [s1, SymState.toState_pc, sgSymHtH0.res, E.eval, CmpOp.eval, hs22, hl0,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_ht_loop 8#64
        have hstH1 : Steps signImage s1 1 1 _ := symRun_reloc sgSymHtH1 sgIndepHtH1 hsubH1 s1 hpc1 trivial
        set s2 := sgSymHtH1.res.st.toState s1
          (sgSymHtH1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstH1, ?_, ?_,
          hregs1.trans (SymState.regsPreserved sgPresHtH1 s1 _) (fun _ h => h) (fun _ h => h),
          fun a => (SymState.memEq_of_nil sgMemNilHtH1 s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, sgSymHtH1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 142)) 4#64
        · simp [s2, sgSymHtH1.res, RegFile.get, E.eval, hhl9]
      · have hhl8 : hl = 8 := by simp [hl, htHeight, hl0]
        have hne0 : BitVec.ofNat 64 l ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_small (by unfold D_LAYERS at hllt; omega)] at this; exact hl0 this
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 143) := by
          simp only [s1, SymState.toState_pc, sgSymHtH0.res, E.eval, CmpOp.eval, hs22,
            bne_iff_ne.mpr hne0, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_ht_loop 0xc#64
        exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [s1, sgSymHtH0.res, RegFile.get, E.eval, hhl8],
          hregs1, hmem1⟩
    obtain ⟨kH, s2, hkH, hstH1, hpc2, hs2_19, hregs2, hmem2⟩ := hStepH
    -- 2. sgBlkHtSetup (23 steps): leaf, tree, HBUF[8..64), x9=hdr0_base, x8=0, x21=M_WOTS
    have hstSetup : Steps signImage s2 23 23 _ :=
      symRun_reloc sgSymHtSetup sgIndepHtSetup hsubSetup s2 hpc2 trivial
    set s3 := sgSymHtSetup.res.st.toState s2
      (sgSymHtSetup.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 143) - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x20, .x21] s2 s3 :=
      SymState.regsPreserved sgPresHtSetup s2 _
    have hpc3 : s3.pc = SG_PC_sign_hwots_loop := by
      simp only [s3, SymState.toState_pc, sgSymHtSetup.res, E.eval]
      decide
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hleaf_lt : leaf < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
    have hleaf_4096 : leaf < 4096 := by rcases hhl_rng with h | h <;> (rw [h] at hleaf_lt; omega)
    have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs2 .x22 (by decide), hs22]
    have hs2_23 : s2.getReg .x23 = nodeLo0 curRoot := by rw [hregs2 .x23 (by decide), hs23]
    have hs2_24 : s2.getReg .x24 = nodeLo1 curRoot := by rw [hregs2 .x24 (by decide), hs24]
    have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) := by rw [hregs2 .x25 (by decide), hs25]
    have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 remPos := by rw [hregs2 .x26 (by decide), hs26]
    have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s3, SymState.toState_getReg, sgSymHtSetup.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_26, hhl_mod64]
      exact bv_and_two_pow_sub_one hremPos (by omega)
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s3, SymState.toState_getReg, sgSymHtSetup.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_26, hhl_mod64]
      exact bv_ofNat_shr (lt_trans hremPos (by decide))
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 0 := by simp [s3, sgSymHtSetup.res, RegFile.get, E.eval]
    have hs3_9 : s3.getReg .x9 = packHWotsBase l leaf curRoot := by
      have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
      have hmask := bv_and_two_pow_sub_one hremPos (by omega : hl ≤ 16)
      simp only [s3, SymState.toState_getReg, sgSymHtSetup.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_22, hs2_25, hs2_26, hhl_mod64, hsh8, hsh12, hsh48, hmask]
      rfl
    have hs3_21 : s3.getReg .x21 = BitVec.ofNat 64 M_WOTS := by
      simp [s3, sgSymHtSetup.res, RegFile.get, E.eval, M_WOTS]
    have htail3 : HbufHWotsTail tree curRoot s3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [s3, SymState.toState_getMem, sgSymHtSetup.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, hs2_19, hs2_23, hs2_24, hs2_26, hhl_mod64];
         try exact bv_ofNat_shr (lt_trans hremPos (by decide));
         try rfl)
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
            hne 0x1038#64 (by simp), hmem2 a]
    have hregs_s_s3 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21] s s3 :=
      hregs2.trans hregs3 (by decide) (by decide)
    have hSetupSteps : Steps signImage s (2 + kH + 23) (2 + kH + 23) s3 :=
      Steps.of_eq ((hstH0.trans hstH1).trans hstSetup) (by omega) (by omega)
    -- 3. Run inner searchLoop (signHWots_loop)
    have hHwRun := SimRun.steps_then hSetupSteps
      (signHWots_loop l tree leaf curRoot hllt hleaf_4096 M_WOTS 0 s3
        (by unfold M_WOTS; omega) (Nat.zero_add M_WOTS) hpc3 hs3_8 hs3_9 hs3_21 htail3)
    rw [signHtLoop_succ skSeed rem' remPos curRoot sigNodes ctrs l hl leaf tree hl_eq rfl rfl rfl]
    refine (SimRun.bind hHwRun
      (m₂ := 14 + 13374000 + HT_ITER_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List (BitVec 24))) (c : ExecCost) =>
        c.steps ≤ 14 + 13374000 + HT_ITER_STEPS * rem' ∧
        c.cycles ≤ 14 + 100000000 + HT_ITER_CYCLES * rem' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (allNodes, ctrsHt) =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 204) ∧
            SigPrefixInv skSeed r ctrFts TOTAL_NODES allNodes t ∧
            ctrsHt.length = D_LAYERS ∧
            (∀ l : Fin D_LAYERS, ∀ b < 3,
              t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
                (ctrsHt.getD l.val 0).extractLsb' (8 * b) 8))
      (fun s4 found cHw ⟨cW, ⟨hstW, hcyW, hmatch4⟩, _, _⟩ _ => by
      cases found with
      | none =>
        refine (SimRun.of_steps_val none (Steps.refl s4)).conseq (m₂ := 14 + 13374000 + HT_ITER_STEPS * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by dsimp; omega, by dsimp; omega, hmatch4⟩
      | some fp =>
        rcases fp with ⟨ctrL, vHt⟩
        rcases hmatch4 with ⟨hctrL_lt, hpc4, hs4_8, hregs4, hlow4, hdig4⟩
        have hs4_sp : s4.getReg .x2 = SP_INIT := by
          rw [hregs4 .x2 (by decide), hregs_s_s3 .x2 (by decide), hsp]
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 tree := by
          rw [hregs4 .x18 (by decide), hs3_18]
        have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 hl := by
          rw [hregs4 .x19 (by decide), hregs3 .x19 (by decide), hs2_19]
        have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 leaf := by
          rw [hregs4 .x20 (by decide), hs3_20]
        have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 l := by
          rw [hregs4 .x22 (by decide), hregs_s_s3 .x22 (by decide), hs22]
        have hs4_27 : s4.getReg .x27 = BitVec.ofNat 64 (htSigBase l) := by
          rw [hregs4 .x27 (by decide), hregs_s_s3 .x27 (by decide), hs27]
        have hlow_s_s4 : LowMemEq s s4 := hlow3.trans hlow4
        have hsig4 : SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s4 :=
          hsig.of_lowMemEq hlow_s_s4 (by have := htSigBase_bound l hllt; omega)
        have hctr4 : CtrHtPrefixInv l ctrs s4 := hctr.of_lowMemEq hlow_s_s4 (by omega)
        -- 4. Write 3-byte ctrL (10 steps)
        obtain ⟨s5, hstCtr, hpc5, hregs5, hmem5, hbyte5, hctr5⟩ :=
          writeCtrHt_steps l ctrL ctrs hllt s4 hpc4 hs4_8 hs4_22 hctr4
        -- 5. sgBlkHtCallP (3 steps) + jal ra, build_tree (1 step)
        have hstCP : Steps signImage s5 3 3 _ :=
          symRun_reloc sgSymHtCallP sgIndepHtCallP hsubCP s5 hpc5 trivial
        set s6 := sgSymHtCallP.res.st.toState s5
          (sgSymHtCallP.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 191) - 0x1000#64))
        have hregs6 : RegsPreserved [.x8, .x9, .x21] s5 s6 := SymState.regsPreserved sgPresHtCallP s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilHtCallP s5 _
        have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 194) := by
          simp only [s6, SymState.toState_pc, sgSymHtCallP.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 191)) 0xc#64
        have hfJalBt : fetch signImage s6 = some (.base (.JAL .x1 0x26c#21)) := by
          rw [top_fetch_eq 194 _ hjal_bt_code s6 hpc6, decode_jal_bt2]
        have hstJalBt := Steps.of_jal_ra hfJalBt
        set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x26c#21)
        have hpc7 : s7.pc = SG_PC_build_tree := by
          change s6.pc + signExtend21 0x26c#21 = _; rw [hpc6]; decide
        have hs7_ra : s7.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 195) := by
          dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
        have hregs_s4_s7 : RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s4 s7 := by
          have h46 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s4 s6 :=
            hregs5.trans hregs6 (by decide) (by decide)
          have h67 : RegsPreserved [.x1] s6 s7 :=
            (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact h46.trans h67 (by decide) (by decide)
        have hmem_s4_s7 : MemEqOutside [(0x0E38, 0x0E50)] s4 s7 := fun a ha => by
          dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a, hmem5 a ha]
        have hsig7 : SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s7 :=
          hsig4.of_memEqBelowE50
            (fun a ha => hmem_s4_s7 a (fun rng hrng => by simp at hrng; subst hrng; exact Or.inl ha))
            (fun a ha => by
              have h5 := hbyte5 a ha
              unfold MachineState.getByte at h5 ⊢; dsimp only [s7]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]; exact h5)
            (by have := htSigBase_bound l hllt; omega)
        have hctr7 : CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s7 :=
          ⟨hctr5.hlen, fun l' hl' b hb => by
            unfold MachineState.getByte; dsimp only [s7]
            rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
            exact hctr5.hbytes l' hl' b hb⟩
        have hPrepSteps : Steps signImage s4 14 14 s7 :=
          Steps.of_eq ((hstCtr.trans hstCP).trans hstJalBt) rfl rfl
        -- 6. Call buildTree_spec!
        have hbt := buildTree_spec buildTreeLayout_sign false skSeed l tree hl (htSigBase l)
          (some leaf) (some (fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0))
          (by unfold D_LAYERS at hllt; omega) (by omega) s7 hpc7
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
             simp only [Bool.false_eq_true, ↓reduceIte] at hci ⊢
             simp only [hci, ↓reduceDIte]
             have := (vHt ⟨ci, hci⟩).isLt
             unfold HT_W at *; omega,
           fun ci hci => by
             simp only [Bool.false_eq_true, ↓reduceIte] at hci
             have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
               refine hmem_s4_s7.getByte (fun rng hrng => by simp at hrng; subst hrng; decide) _ ?_
               intro rng hrng; simp at hrng; subst hrng; right
               rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                   bv_ofNat_toNat_small (by unfold HT_L at hci; omega)]
               omega
             rw [hgb, hdig4 ⟨ci, hci⟩]; simp [hci],
           htSigBase_bound l hllt,
           fun idx hlo hhi => hsig7.hzero idx hlo (lt_of_lt_of_le hhi (htSigBase_bound l hllt))⟩
        have hBtRun := SimRun.steps_then hPrepSteps hbt
        refine (SimRun.bind hBtRun
          (m₂ := 9 + HT_ITER_STEPS * rem')
          (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List (BitVec 24))) (c : ExecCost) =>
            c.steps ≤ 9 + HT_ITER_STEPS * rem' ∧
            c.cycles ≤ 9 + HT_ITER_CYCLES * rem' ∧
            match res with
            | none => t.pc = SG_PC_sign_fail
            | some (allNodes, ctrsHt) =>
                t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 204) ∧
                SigPrefixInv skSeed r ctrFts TOTAL_NODES allNodes t ∧
                ctrsHt.length = D_LAYERS ∧
                (∀ l : Fin D_LAYERS, ∀ b < 3,
                  t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
                    (ctrsHt.getD l.val 0).extractLsb' (8 * b) 8))
          (fun s8 resBt cBt ⟨cB,
            ⟨hpc8, hs8_14, hs8_15, hs8_16, hregs8, ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, _⟩, hcyB⟩, _, _⟩ _ => by
          rcases resBt with ⟨nextRoot, authL, chainsL⟩
          dsimp only at hs8_14 hs8_15 hs8_16 hlenA hauth8 hlenS hsaved8
          have hpc8' : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 195) := by
            rw [hpc8, hs7_ra]; decide
          have hs8_sp : s8.getReg .x2 = SP_INIT := by
            rw [hregs8 .x2 (by decide), hregs_s4_s7 .x2 (by decide), hs4_sp]
          have hs8_18 : s8.getReg .x18 = BitVec.ofNat 64 tree := by
            rw [hregs8 .x18 (by decide), hregs_s4_s7 .x18 (by decide), hs4_18]
          have hs8_19 : s8.getReg .x19 = BitVec.ofNat 64 hl := by
            rw [hregs8 .x19 (by decide), hregs_s4_s7 .x19 (by decide), hs4_19]
          have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 l := by
            rw [hregs8 .x22 (by decide), hregs_s4_s7 .x22 (by decide), hs4_22]
          have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (htSigBase l) := by
            rw [hregs8 .x27 (by decide), hregs_s4_s7 .x27 (by decide), hs4_27]
          have hsig8 : SigPrefixInv skSeed r ctrFts (htSigBase (l + 1)) (sigNodes ++ chainsL ++ authL) s8 := by
            rw [← htSigBase_step l hllt]
            exact hsig7.after_buildTree (htSigBase_bound l hllt) hlenS hlenA hsaved8 hauth8 hsr8
          have hctr8 : CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s8 :=
            hctr7.of_sigRegionPreserved hsr8 (htSigBase_bound l hllt) (by omega)
          -- 7. sgBlkHtPost (9 steps)
          have hstPost : Steps signImage s8 9 9 _ :=
            symRun_reloc sgSymHtPost sgIndepHtPost hsubPost s8 hpc8' trivial
          set s9 := sgSymHtPost.res.st.toState s8
            (sgSymHtPost.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 195) - 0x1000#64))
          have hregs9 : RegsPreserved [.x5, .x22, .x23, .x24, .x25, .x26, .x27] s8 s9 :=
            SymState.regsPreserved sgPresHtPost s8 _
          have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil sgMemNilHtPost s8 _
          have hlow9 : LowMemEq s8 s9 := fun a _ => hmem9 a
          have hsig9 : SigPrefixInv skSeed r ctrFts (htSigBase (l + 1)) (sigNodes ++ chainsL ++ authL) s9 :=
            hsig8.of_lowMemEq hlow9 (by rw [← htSigBase_step l hllt]; exact htSigBase_bound l hllt)
          have hctr9 : CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s9 :=
            hctr8.of_lowMemEq hlow9 (by omega)
          have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 5#64 = decide (l + 1 < 5) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
            exact bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
          cases rem' with
          | zero =>
            have hl5 : l + 1 = 5 := by unfold D_LAYERS at hlrem; omega
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 204) := by
              simp only [s9, SymState.toState_pc, sgSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs8_22, hslt, hl5, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 195)) 0x24#64
            rw [signHtLoop_zero]
            refine (SimRun.of_steps_val (some (sigNodes ++ chainsL ++ authL, (BitVec.ofNat 24 ctrL :: ctrs).reverse)) hstPost).conseq
              (m₂ := 9 + HT_ITER_STEPS * 0) (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            have hsig_tot : SigPrefixInv skSeed r ctrFts TOTAL_NODES (sigNodes ++ chainsL ++ authL) s9 := by
              rwa [hl5] at hsig9
            have hlen_rev : (BitVec.ofNat 24 ctrL :: ctrs).reverse.length = D_LAYERS := by
              rw [List.length_reverse, hctr9.hlen, hl5]; rfl
            refine ⟨by dsimp; omega, by dsimp; omega, hpc9, hsig_tot, hlen_rev, fun lFin b hb => ?_⟩
            have hlt_rev : lFin.val < (BitVec.ofNat 24 ctrL :: ctrs).reverse.length := by
              rw [hlen_rev]; exact lFin.isLt
            simp only [List.getD, List.getElem?_eq_getElem hlt_rev, Option.getD_some]
            exact hctr9.hbytes lFin.val (by unfold D_LAYERS at hlrem; have := lFin.isLt; omega) b hb
          | succ rem'' =>
            have hlt5 : l + 1 < 5 := by unfold D_LAYERS at hlrem; omega
            have hpc9 : s9.pc = SG_PC_sign_ht_loop := by
              simp only [s9, SymState.toState_pc, sgSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs8_22, hslt, hlt5, decide_true, ↓reduceIte]
              decide
            have htree_lt : tree < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self remPos _) hremPos
            have hs9_27 : s9.getReg .x27 = BitVec.ofNat 64 (htSigBase (l + 1)) := by
              simp only [s9, SymState.toState_getReg, sgSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                hs8_27, hs8_19, show (20#64 : Word) = BitVec.ofNat 64 HT_L by rfl, bv_ofNat_add]
              rw [htSigBase_step l hllt]
            have hrec := ih (l + 1) tree nextRoot (sigNodes ++ chainsL ++ authL)
              (BitVec.ofNat 24 ctrL :: ctrs) s9 (by omega) (by omega) htree_lt hpc9
              (by rw [hregs9 .x2 (by decide), hs8_sp])
              (by simp only [s9, SymState.toState_getReg, sgSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                    hs8_22, bv_ofNat_add])
              (by simp [s9, sgSymHtPost.res, RegFile.get, E.eval, hs8_14])
              (by simp [s9, sgSymHtPost.res, RegFile.get, E.eval, hs8_15])
              (by simp [s9, sgSymHtPost.res, RegFile.get, E.eval, hs8_16])
              (by simp [s9, sgSymHtPost.res, RegFile.get, E.eval, hs8_18])
              hs9_27 hsig9 hctr9
            refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 9 + HT_ITER_STEPS * (rem'' + 1)) le_rfl ?_
            rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
            exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := 14 + 13374000 + HT_ITER_STEPS * rem') (ht_bt_step_bound hhl_rng) ?_
        rintro t res c ⟨s8, resBt, cBt, cTail, ⟨cB, ⟨_, _, _, _, _, _, hcyB⟩, hstB, rfl⟩, _,
          ⟨hstT, hcyT, hmatch⟩, _, rfl⟩ _
        exact ⟨ht_bt_cost_steps hhl_rng hstB hstT, ht_bt_cost_cycles hhl_rng hcyB hcyT, hmatch⟩)).conseq
      (m₂ := HT_ITER_STEPS * (rem' + 1)) (ht_iter_step_bound hkH) ?_
    rintro t res cost ⟨s4, found, c1, c2, ⟨cW, ⟨hstW, hcyW, _⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    exact ⟨ht_iter_cost_steps hkH hstW hst2, ht_iter_cost_cycles hkH hcyW hcy2, hmatch⟩

/-! ============================================================================
    SECTION 9: Master Lockstep Simulation (`sign_execSim`) & Certificate Theorems
    ============================================================================ -/

private def SIGN_MAX_STEPS : Nat := 13100000000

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
  have hsubPrfPre : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 1)) sgBlkPrfPre :=
    CodeAt.sub codeAt_signTop 1 21 (by rw [signTopCode_len]; decide)
  have hsubPrfPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 23)) sgBlkPrfPost :=
    CodeAt.sub codeAt_signTop 23 13 (by rw [signTopCode_len]; decide)
  have hsubOk0 : CodeAt signImage SG_PC_sign_hmsg_ok sgBlkHMsgOk0 := by
    simpa [sgBlkHMsgOk0, SG_PC_sign_hmsg_ok] using
      CodeAt.sub codeAt_signTop 55 2 (by rw [signTopCode_len]; decide)
  have hsubOk1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 58)) sgBlkHMsgOk1 :=
    CodeAt.sub codeAt_signTop 58 4 (by rw [signTopCode_len]; decide)
  have hsubOk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 204)) sgBlkOk :=
    CodeAt.sub codeAt_signTop 204 2 (by rw [signTopCode_len]; decide)
  have hjal_bwc_code : signTopCode[0]? = some 0x3bc000ef#32 := rfl
  have hecallPrf_code : signTopCode[22]? = some 0x00000073#32 := rfl
  have hsdFts_code : signTopCode[57]? = some 0xe262bc23#32 := rfl
  have hecallOk_code : signTopCode[206]? = some 0x00000073#32 := rfl
  -- ===== Phase 1a: build_wct_cnt (1 + kBwc <= 12601) =====
  have hfJalBwc : fetch signImage s₀ = some (.base (.JAL .x1 0x3bc#21)) := by
    rw [top_fetch_eq 0 _ hjal_bwc_code s₀ hpc₀, decode_jal_bwc]
  have hstJalBwc := Steps.of_jal_ra hfJalBwc
  set s1 := (s₀.setReg .x1 (s₀.pc + 4#64)).setPC (s₀.pc + signExtend21 0x3bc#21)
  have hpc1 : s1.pc = SG_PC_build_wct_cnt := by
    change s₀.pc + signExtend21 0x3bc#21 = _; rw [hpc₀]; decide
  have hs1_ra : s1.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc₀]
  obtain ⟨kBwc, s2, hkBwc, hstBwc, hpc2, hcnt2, hregs2, hmem2⟩ :=
    buildWctCnt_spec codeAt_buildWctCnt_sign s1 hpc1
  have hpc2' : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hpc2, hs1_ra]; decide
  have hlow2 : LowMemEq s₀ s2 := fun a ha => by
    rw [hmem2 a (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; left; omega)]
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsp2 : s2.getReg .x2 = SP_INIT := by
    rw [hregs2 .x2 (by decide)]; dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hsp₀]
  -- ===== Phase 1b: PRF_msg(skPrf, msg) -> HOUT =====
  have hstPrfPre : Steps signImage s2 21 21 _ :=
    symRun_reloc sgSymPrfPre sgIndepPrfPre hsubPrfPre s2 hpc2' trivial
  set s3 := sgSymPrfPre.res.st.toState s2
    (sgSymPrfPre.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 1) - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
    SymState.regsPreserved sgPresPrfPre s2 _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 22) := by
    simp only [s3, SymState.toState_pc, sgSymPrfPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 1)) 0x54#64
  have hmem3_out : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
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
    rw [top_fetch_eq 22 _ hecallPrf_code s3 hpc3, decode_ecall]
  have hvalidPrf : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hs3_msg : ∀ k < 4, s3.getMem (ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * k)) = msg.extractLsb' (64 * k) 64 := by
    intro k hk
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 0) = 0x1018#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      rw [hlow2 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 1) = 0x1020#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      rw [hlow2 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 2) = 0x1028#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      rw [hlow2 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (24 + 8 * 3) = 0x1030#64 by decide]
      simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, BitVec.reduceEq, ↓reduceIte]
      rw [hlow2 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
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
      rw [hlow2 0#64 (by decide)]; exact hskPrf₀.1
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ↓reduceIte]
      rw [hlow2 8#64 (by decide)]; exact hskPrf₀.2
    · simpa using hs3_msg 0 (by decide)
    · simpa using hs3_msg 1 (by decide)
    · simpa using hs3_msg 2 (by decide)
    · simpa using hs3_msg 3 (by decide)
    · exact hs3_z56
  have hPrePrfSteps : Steps signImage s₀ (1 + kBwc + 21) (1 + kBwc + 21) s3 :=
    Steps.of_eq ((hstJalBwc.trans hstBwc).trans hstPrfPre) (by omega) (by omega)
  have hPrfRun := SimRun.steps_then hPrePrfSteps (SimRun.of_hash hfEcallPrf hs3_5 hvalidPrf hqueryPrf)
  rw [signIdeal_eq]
  refine (SimRun.bind hPrfRun
    (m₂ := 13050000000)
    (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
      c.cycles ≤ 35000000000)
    (fun sHash rAns cPrf ⟨cP, ⟨hsH, hcP⟩, _, _⟩ _ => by
    subst hsH
    generalize hr_def : rAns.extractLsb' 0 128 = r
    have hr_lo0 : rAns.extractLsb' 0 64 = r.extractLsb' 0 64 := by
      rw [← hr_def]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hr_lo1 : rAns.extractLsb' 64 64 = r.extractLsb' 64 64 := by
      rw [← hr_def]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hpcH : (writeHash s3 rAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 23) := by
      rw [writeHash_pc, hpc3, BitVec.add_assoc]; rfl
    have hwOut := writeHash_getMem_words s3 rAns
    rw [hs3_12] at hwOut
    have hsH_6 : (writeHash s3 rAns).getReg .x6 = ADDR_HBUF := by rw [writeHash_getReg, hs3_6]
    have hoblPost : sgSymPrfPost.res.obligs (writeHash s3 rAns) := by
      simp [Result.obligs, sgSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsH_6, ADDR_HBUF]
      decide
    -- sgBlkPrfPost (13 steps): store R to 0x50, 0x58 and HBUF+8, HBUF+16; init loop regs
    have hstPrfPost : Steps signImage (writeHash s3 rAns) 13 13 _ :=
      symRun_reloc sgSymPrfPost sgIndepPrfPost hsubPrfPost (writeHash s3 rAns) hpcH hoblPost
    set s4 := sgSymPrfPost.res.st.toState (writeHash s3 rAns)
      (sgSymPrfPost.res.pc.eval (writeHash s3 rAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
    have hregs4 : RegsPreserved [.x7, .x8, .x9, .x18, .x28, .x29] (writeHash s3 rAns) s4 :=
      SymState.regsPreserved sgPresPrfPost _ _
    have hpc4 : s4.pc = SG_PC_sign_hmsg_loop := by
      simp only [s4, SymState.toState_pc, sgSymPrfPost.res, E.eval]
      decide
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
    have hmem_s2_s4 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220)] s2 s4 := by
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
    have hcnt4 : WctCntTableValid s4 :=
      wctCntValid_of_memEqOutside hcnt2 hmem_s2_s4
        (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide)
        (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> omega)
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
      rw [hmem_s2_s4 16#64 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
          hlow2 16#64 (by decide), hskSeed₀.1]
    have hs4_sk1 : s4.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
      rw [hmem_s2_s4 24#64 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
          hlow2 24#64 (by decide), hskSeed₀.2]
    have hs4_hiZero : ∀ a : Word, 0x0e20 ≤ a.toNat → a.toNat < 0x0e3c → s4.getByte a = 0#8 := by
      intro a hlo hhi
      unfold MachineState.getByte
      have hal_rng : 80 ≤ (alignToDword a).toNat ∧ (alignToDword a).toNat < 0x1000 := by
        rw [alignToDword_toNat]; omega
      rw [hmem_s2_s4 (alignToDword a) (fun rng hrng => by
            simp at hrng; rcases hrng with rfl | rfl | rfl <;> (rw [alignToDword_toNat]; omega)),
          hlow2 (alignToDword a) hal_rng.2, hzero₀ (alignToDword a) hal_rng.1]
      simp [extractByte]
    -- ===== Phase 2: Search H_msg(ctr_fts, R, msg) =====
    have hHMsgRun := SimRun.steps_then hstPrfPost
      (signHMsg_loop s4 r msg M_FTS 0 s4
        (by unfold M_FTS; omega) (Nat.zero_add M_FTS) hpc4
        (by rw [hregs4 .x2 (by decide), writeHash_getReg, hregs3 .x2 (by decide), hsp2])
        (by rw [hregs4 .x6 (by decide), hsH_6])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, M_FTS])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval])
        htail4 (LowMemEq.refl s4) hcnt4)
    refine (SimRun.bind hHMsgRun
      (m₂ := 11700000000)
      (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
        c.cycles ≤ 23000000000)
      (fun s5 found cHM ⟨cM, ⟨hstM, hcyM, hmatch5⟩, _, _⟩ _ => by
      cases found with
      | none =>
        refine (signFail_simRun s5 hmatch5).conseq (m₂ := 11700000000) (by omega) ?_
        rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by dsimp; omega⟩
      | some fpair =>
        rcases fpair with ⟨ctrFts, posBv, coords⟩
        rcases hmatch5 with ⟨mAns, hctrFts_lt, hposBv, rfl, hpc5, hsp5, hs5_8, hs5_29, hlow5, hdig5, hcnt5⟩
        have hpos_lt : posBv.toNat < 2 ^ 40 := posBv.isLt
        -- ===== Phase 2b: Store ctrFts at 0xE3C & extract pos (7 steps) =====
        have hstOk0 : Steps signImage s5 2 2 _ :=
          symRun_reloc sgSymHMsgOk0 sgIndepHMsgOk0 hsubOk0 s5 hpc5 trivial
        set s6 := sgSymHMsgOk0.res.st.toState s5
          (sgSymHMsgOk0.res.pc.eval s5 + (SG_PC_sign_hmsg_ok - 0x1000#64))
        have hregs6 : RegsPreserved [.x5, .x6] s5 s6 := SymState.regsPreserved sgPresHMsgOk0 s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilHMsgOk0 s5 _
        have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 57) := by
          simp only [s6, SymState.toState_pc, sgSymHMsgOk0.res, E.eval]
          exact bv_reloc_pc0 SG_PC_sign_hmsg_ok 8#64
        have hs6_5 : s6.getReg .x5 = 0x1000#64 := by simp [s6, sgSymHMsgOk0.res, RegFile.get, E.eval]
        have hs6_6 : s6.getReg .x6 = BitVec.ofNat 64 ctrFts <<< 28 := by
          have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
          simp only [s6, SymState.toState_getReg, sgSymHMsgOk0.res, RegFile.get, E.eval, BinOp.eval, hsh28, hs5_8]
        have hfSd : fetch signImage s6 = some (.base (.SD .x5 .x6 0xe38#12)) := by
          rw [top_fetch_eq 57 _ hsdFts_code s6 hpc6, decode_sd_fts]
        have haFts : s6.getReg .x5 + signExtend12 0xe38#12 = 0xe38#64 := by
          rw [hs6_5]; decide
        have hstSw := Steps.of_sd hfSd (by rw [haFts]; decide)
        set s7 := (s6.setMem (s6.getReg .x5 + signExtend12 0xe38#12) (s6.getReg .x6)).setPC (s6.pc + 4#64)
        have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 58) := by
          change s6.pc + 4#64 = _; rw [hpc6, BitVec.add_assoc]; rfl
        have hstOk1 : Steps signImage s7 4 4 _ :=
          symRun_reloc sgSymHMsgOk1 sgIndepHMsgOk1 hsubOk1 s7 hpc7 trivial
        set s8 := sgSymHMsgOk1.res.st.toState s7
          (sgSymHMsgOk1.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 58) - 0x1000#64))
        have hregs8 : RegsPreserved [.x22, .x26, .x27] s7 s8 := SymState.regsPreserved sgPresHMsgOk1 s7 _
        have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil sgMemNilHMsgOk1 s7 _
        have hpc8 : s8.pc = SG_PC_sign_wct_loop := by
          simp only [s8, SymState.toState_pc, sgSymHMsgOk1.res, E.eval]
          decide
        have hsp8 : s8.getReg .x2 = SP_INIT := by
          rw [hregs8 .x2 (by decide)]; dsimp only [s7]; rw [MachineState.getReg_setPC]
          exact (hregs6 .x2 (by decide)).trans hsp5
        have hs7_29 : s7.getReg .x29 = mAns.extractLsb' 0 64 := by
          have h76 : s7.getReg .x29 = s6.getReg .x29 := by
            dsimp only [s7]; rw [MachineState.getReg_setPC]; rfl
          rw [h76, hregs6 .x29 (by decide), hs5_29]
        have hs8_26 : s8.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
          have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
          have hsh23 : (23#64 : Word).toNat % 64 = 23 := rfl
          simp only [s8, SymState.toState_getReg, sgSymHMsgOk1.res, RegFile.get, E.eval, BinOp.eval,
            hs7_29, hsh7, hsh23, hposBv]
          exact hmsg_pos_extract mAns
        have hmem5_8_ne : ∀ a : Word, a ≠ 0xe38#64 → s8.getMem a = s5.getMem a := fun a hne => by
          rw [hmem8 a]; dsimp only [s7]
          rw [MachineState.getMem_setPC, haFts, MachineState.getMem_setMem_ne hne, hmem6 a]
        have hmem8_e48 : s8.getMem 0xe38#64 = BitVec.ofNat 64 ctrFts <<< 28 := by
          rw [hmem8]; dsimp only [s7]
          rw [MachineState.getMem_setPC, haFts, MachineState.getMem_setMem_eq, hs6_6]
        have hdig8 : DigValid mAns s8 := fun k hk => by
          rw [hmem5_8_ne _ (by
            rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add]
            intro h; have := congrArg BitVec.toNat h
            rw [bv_ofNat_toNat_small (by omega)] at this; simp at this; omega)]
          exact hdig5 k hk
        have hcnt8 : WctCntTableValid s8 := fun m hm sum hs => by
          unfold MachineState.getHalfword
          rw [hmem5_8_ne _ (by
            intro h; have := congrArg BitVec.toNat h
            rw [alignToDword_toNat, show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by dsimp only [WCT_LC, WCT_VC] at hm hs; omega)] at this
            simp at this; omega)]
          exact hcnt5 m hm sum hs
        have hs8_byte_lo : ∀ a : Word, a.toNat < 0xe38 → s8.getByte a = s5.getByte a := fun a ha => by
          unfold MachineState.getByte
          rw [hmem5_8_ne _ (by
            intro h; have h1 := congrArg BitVec.toNat h
            rw [alignToDword_toNat, show (0xe38#64 : Word).toNat = 3640 from rfl] at h1; omega)]
        have hsig8 : SigPrefixInv (skSeedOf sk) r ctrFts 0 [] s8 := {
          hsk0 := by rw [hmem5_8_ne 16#64 (by decide), hlow5 16#64 (by decide), hs4_sk0]
          hsk1 := by rw [hmem5_8_ne 24#64 (by decide), hlow5 24#64 (by decide), hs4_sk1]
          hr0 := by rw [hmem5_8_ne _ (by decide), hlow5 _ (by decide), hs4_r0]
          hr1 := by rw [hmem5_8_ne _ (by decide), hlow5 _ (by decide), hs4_r1]
          hfts := fun b hb => by
            unfold MachineState.getByte
            have htn : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS + b)).toNat = LAYOUT_SIG + OFF_CTR_FTS + b :=
              bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_FTS]; omega)
            have hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS + b)) = 0xe38#64 := by
              apply BitVec.eq_of_toNat_eq
              rw [alignToDword_toNat, htn, show (0xe38#64 : Word).toNat = 3640 from rfl]
              unfold LAYOUT_SIG OFF_CTR_FTS; omega
            have hbo : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS + b)) = 4 + b := by
              rw [byteOffset_eq, htn]; unfold LAYOUT_SIG OFF_CTR_FTS; omega
            rw [hal, hbo, hmem8_e48]
            exact fts_byte_eq ctrFts b hb
          hpad := fun j hj => by
            unfold MachineState.getByte
            rw [show alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27)) = 0xe38#64 by decide,
                show byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27)) = 3 by decide, hmem8_e48]
            exact fts_pad_eq ctrFts j hj
          hzero := fun idx _ hhi => by
            have hidx : idx < 220 := hhi
            have htn : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat = LAYOUT_SIG + OFF_HI + idx / 8 :=
              bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)
            by_cases hlt : idx < 192
            · have ha_rng : 0x0e20 ≤ (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat ∧
                  (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat < 0x0e38 := by
                rw [htn]; unfold LAYOUT_SIG OFF_HI; omega
              rw [hs8_byte_lo _ ha_rng.2, hlow5.getByte _ (by omega),
                  hs4_hiZero _ ha_rng.1 (by omega)]; simp
            · unfold MachineState.getByte
              have hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) = 0xe38#64 := by
                apply BitVec.eq_of_toNat_eq
                rw [alignToDword_toNat, htn, show (0xe38#64 : Word).toNat = 3640 from rfl]
                unfold LAYOUT_SIG OFF_HI; omega
              have hbo : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) = idx / 8 - 24 := by
                rw [byteOffset_eq, htn]; unfold LAYOUT_SIG OFF_HI; omega
              rw [hal, hbo, hmem8_e48]
              exact fts_lo_zero ctrFts _ _ (Nat.mod_lt _ (by decide)) (by omega)
          hlen := rfl
          hnodes := fun _ hi => by cases hi
        }
        have hOkSteps : Steps signImage s5 7 7 s8 := Steps.of_eq ((hstOk0.trans hstSw).trans hstOk1) rfl rfl
        -- ===== Phase 3: WCT-Forest Loop =====
        have hWctRun := SimRun.steps_then hOkSteps
          (signWct_loop (skSeedOf sk) r ctrFts mAns posBv.toNat hpos_lt WCT_K 0 [] [] s8
            (by decide) (Nat.zero_add WCT_K) rfl hpc8 hsp8
            (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval])
            hs8_26
            (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, hiMaskOf])
            (by simpa [wctSigBase] using hsig8) hdig8 hcnt8 (fun k hk => by omega))
        -- ===== Compose Phase 3 >>= (Phase 4 >>= (Phase 5 >>= Phase 6)) =====
        refine (SimRun.bind hWctRun (fun s9 wctRes cWct ⟨cW,
            ⟨hpc9, hsp9, hs9_26, hs9_27, hlenTR, hsig9, hfroot9, hstW, hcyW⟩, _, _⟩ _ =>
          let hFrRun := signForestRoot_spec (skSeedOf sk) r ctrFts posBv.toNat wctRes.1 wctRes.2
            hpos_lt hlenTR s9 hpc9 hsp9 hs9_26 hs9_27 hsig9 hfroot9
          SimRun.bind hFrRun (fun s10 frAns cFr
              ⟨hpc10, hsp10, hs10_22, hs10_23, hs10_24, hs10_25, hs10_26, hs10_27, hsig10, hcFr⟩ _ =>
            let hHtRun := signHt_loop (skSeedOf sk) r ctrFts D_LAYERS 0 posBv.toNat (ansNode frAns)
              wctRes.2 [] s10 (by decide) (Nat.zero_add D_LAYERS) hpos_lt hpc10 hsp10 hs10_22 hs10_23 hs10_24 hs10_25 hs10_26
              (by simpa [htSigBase] using hs10_27) (by simpa [htSigBase] using hsig10)
              ⟨rfl, fun _ hl => by omega⟩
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
                rcases htPair with ⟨allNodes, ctrsHt⟩
                rcases hmatch11 with ⟨hpc11, hsig11, hlenCtrs, hctrBytes11⟩
                -- ===== Phase 6: Halt with success (2 steps) =====
                have hstOk : Steps signImage s11 2 2 _ :=
                  symRun_reloc sgSymOk sgIndepOk hsubOk s11 hpc11 trivial
                set s12 := sgSymOk.res.st.toState s11
                  (sgSymOk.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 204) - 0x1000#64))
                have hmem12 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemNilOk s11 _
                have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 206) := by
                  simp only [s12, SymState.toState_pc, sgSymOk.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 204)) 8#64
                set p : ParsedSig := {
                  r := r
                  nodes := fun k => allNodes.getD k.val 0
                  ctrFts := BitVec.ofNat 28 ctrFts
                  ctrsHt := fun l => ctrsHt.getD l.val 0
                }
                have hsig12 : SigPrefixInv (skSeedOf sk) r ctrFts TOTAL_NODES allNodes s12 :=
                  hsig11.of_lowMemEq (fun a _ => hmem12 a) le_rfl
                have hrb : readBuffer s12 LAYOUT_SIG S_BYTES = encodeSig p := by
                  refine readBuffer_eq_encodeSig s12 p hsig12.hr0 hsig12.hr1 ?_ hsig12.hpad hsig12.hfts ?_
                  · intro k
                    have hk : k.val < allNodes.length := by rw [hsig12.hlen]; exact k.isLt
                    have hgd : p.nodes k = allNodes[k.val]'hk := by
                      dsimp only [p]; simp [List.getElem?_eq_getElem hk]
                    rw [hgd]; exact hsig12.hnodes k.val hk
                  · intro l b hb
                    dsimp only [p]
                    unfold MachineState.getByte; rw [hmem12]
                    exact hctrBytes11 l b hb
                refine (SimRun.of_steps_val (some (encodeSig p)) hstOk).conseq le_rfl ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                refine ⟨by rw [top_fetch_eq 206 _ hecallOk_code s12 hpc12, decode_ecall],
                  by simp [s12, sgSymOk.res, RegFile.get, E.eval],
                  by rw [show s12.getReg .x10 = 0#64 by simp [s12, sgSymOk.res, RegFile.get, E.eval]]; simp [hrb],
                  by dsimp; omega⟩)))).conseq
          (m₂ := 11700000000)
          (by unfold WCT_K D_LAYERS WCT_ITER_STEPS HT_ITER_STEPS; omega) ?_
        rintro t idealOut c ⟨s9, wctRes, cWct, cRest,
          ⟨cW, ⟨_, _, _, _, _, _, _, _, hcyW⟩, _, rfl⟩, _,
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
        omega)).conseq (m₂ := 13050000000) (by simp only [M_FTS]; omega) ?_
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
