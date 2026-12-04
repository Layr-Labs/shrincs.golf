import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Machine.PackWire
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

set_option maxRecDepth 8000 in
private theorem codeAt_packOutput : CodeAt signImage 0x18b4#64 PackWords.packCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

set_option maxRecDepth 8000 in
private theorem codeAt_packedHalt : CodeAt signImage 0x1990#64 [0x00000073#32] :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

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
    (coords : WctCoords) (roots sigNodes : List Node) :
    signWctLoop skSeed pos coords 0 roots sigNodes = pure (roots.reverse, sigNodes) := rfl

private theorem signWctLoop_succ (skSeed : BitVec 128) (pos : Nat)
    (coords : WctCoords) (rem : Nat) (roots sigNodes : List Node)
    (j : Nat) (hj : WCT_K - (rem + 1) = j) (hjlt : j < WCT_K) :
    signWctLoop skSeed pos coords (rem + 1) roots sigNodes =
      (treehashM true skSeed j pos (some (coords ⟨j, hjlt⟩).1.val)
          (some (fun ci => if h : ci < WCT_LC then (wctUnrank (coords ⟨j, hjlt⟩).2 ⟨ci, h⟩).val else 0))
          (wctHeight j) 0 >>= fun res =>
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
      (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) M_WOTS 0 >>= fun found =>
        match found with
        | none => pure none
        | some (ctrL, vHt) =>
            treehashM false skSeed l tree (some leaf) (some (htVf vHt)) hl 0 >>= fun res =>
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

/-- The 209 top-level RV64IM instructions of `signImage` (`0x1000..0x1340`). -/
def signTopCode : List (BitVec 32) := [
  0x338000ef#32, 0x00001537#32, 0x00200293#32, 0x00553023#32, 0x00003383#32, 0x00803e03#32,
  0x00753423#32, 0x01c53823#32, 0x03003383#32, 0x00753c23#32, 0x03803383#32, 0x02753023#32,
  0x04003383#32, 0x02753423#32, 0x04803383#32, 0x02753823#32, 0x02053c23#32, 0x00000293#32,
  0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00063e03#32, 0x00863e83#32,
  0x05c03823#32, 0x05d03c23#32, 0x01c53423#32, 0x01d53823#32, 0x00000413#32, 0x02be04b7#32,
  0x00001937#32, 0x02041293#32, 0x0032e293#32, 0x00593023#32, 0x00000293#32, 0x00090513#32,
  0x04000593#32, 0x00001637#32, 0x24060613#32, 0x00000073#32, 0x418000ef#32, 0x00051c63#32,
  0x00140413#32, 0xfc9448e3#32, 0x00100293#32, 0x00100513#32, 0x00000073#32, 0x00063e83#32,
  0x000012b7#32, 0xda828293#32, 0x01341313#32, 0x0062b023#32, 0x006e9213#32, 0x01525213#32,
  0x00000893#32, 0x00000193#32, 0x00000a93#32, 0x0b10006f#32, 0x24828293#32, 0x0011d313#32,
  0x00331313#32, 0x006282b3#32, 0x0002b383#32, 0x0011f313#32, 0x00030463#32, 0x0203d393#32,
  0x1ff3fa13#32, 0x0093d513#32, 0x00020e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x2ac000ef#32,
  0x00100413#32, 0x00018493#32, 0x00020913#32, 0x00900993#32, 0x440000ef#32, 0x00ea8a93#32,
  0x000012b7#32, 0x70028293#32, 0x00419313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32,
  0x00381333#32, 0x0068e8b3#32, 0x00118193#32, 0x00500293#32, 0xf851c2e3#32, 0x00001537#32,
  0x6f050513#32, 0x60000293#32, 0x02a89393#32, 0x0072e2b3#32, 0x00553023#32, 0x00453423#32,
  0x06053023#32, 0x06053423#32, 0x06053823#32, 0x06053c23#32, 0x00000293#32, 0x08000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00063b83#32, 0x00863c03#32, 0x01063c83#32,
  0x001cfc93#32, 0x00000193#32, 0x04200893#32, 0x00800993#32, 0x00300293#32, 0x0051d463#32,
  0x00900993#32, 0x00100293#32, 0x013292b3#32, 0xfff28293#32, 0x00527a33#32, 0x01325933#32,
  0x00001337#32, 0x01233423#32, 0x01733823#32, 0x01833c23#32, 0x02033023#32, 0x02033423#32,
  0x02033823#32, 0x02033c23#32, 0x00400493#32, 0x00819293#32, 0x0054e4b3#32, 0x00ca1293#32,
  0x0054e4b3#32, 0x030c9293#32, 0x0054e4b3#32, 0x00000413#32, 0x00780ab7#32, 0x01841293#32,
  0x0054e2b3#32, 0x00001537#32, 0x00553023#32, 0x00000293#32, 0x04000593#32, 0x00001637#32,
  0x20060613#32, 0x00000073#32, 0x7e8000ef#32, 0x00051863#32, 0x00140413#32, 0xfd5448e3#32,
  0xe59ff06f#32, 0x000012b7#32, 0xdae28293#32, 0x00119313#32, 0x00330333#32, 0x006282b3#32,
  0x00828023#32, 0x00845313#32, 0x006280a3#32, 0x01045313#32, 0x00628123#32, 0x00000413#32,
  0x00018493#32, 0x00088a93#32, 0x03d000ef#32, 0x00070b93#32, 0x00078c13#32, 0x00080c93#32,
  0x01488893#32, 0x013888b3#32, 0x00090213#32, 0x00118193#32, 0x00500293#32, 0xf051c4e3#32,
  0x00100293#32, 0x00000513#32, 0x5f40006f#32
]

set_option maxRecDepth 8000 in
private theorem signTopCode_len : signTopCode.length = 177 := rfl

set_option maxRecDepth 8000 in
private theorem signTopCode_take_eq :
    (signCode.drop ((0x1000#64 - 0x1000#64).toNat / 4)).take signTopCode.length =
      signTopCode := by
  change (signCode.drop 0).take 177 = signTopCode
  rfl

theorem codeAt_signTop : CodeAt signImage 0x1000#64 signTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [signTopCode_len]; decide) signTopCode_take_eq

/-- The 39 RV64IM instructions of the appended mixed-height WCT loop `sign_wct_new` (`0x1a40..0x1adc`). -/
def signWctCode : List (BitVec 32) := [
  0x000012b7#32, 0x24828293#32, 0x0011d313#32, 0x00331313#32, 0x006282b3#32, 0x0002b383#32,
  0x0011f313#32, 0x00030463#32, 0x0203d393#32, 0x00900993#32, 0x00019463#32, 0x00a00993#32,
  0x00100313#32, 0x01331333#32, 0xfff30313#32, 0x0063fa33#32, 0x0133d533#32, 0x00008e37#32,
  0xfffe0e13#32, 0x01c57533#32, 0x9e5ff0ef#32, 0x00100413#32, 0x00018493#32, 0x00020913#32,
  0xb7dff0ef#32, 0x004a8a93#32, 0x013a8ab3#32, 0x000012b7#32, 0x70028293#32, 0x00419313#32,
  0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x00381333#32, 0x0068e8b3#32, 0x00118193#32,
  0x00500293#32, 0xf651c6e3#32, 0xf38ff06f#32
]

set_option maxRecDepth 8000 in
private theorem signWctCode_len : signWctCode.length = 39 := rfl

set_option maxRecDepth 8000 in
theorem codeAt_signWct : CodeAt signImage SG_PC_sign_wct_new signWctCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- The 4 RV64IM instructions of the HT `build_tree` dispatcher `ht_bt_l` (`0x1b78..0x1b88`). -/
def htBtLCode : List (BitVec 32) := [
  0x00200293#32, 0xaa54f0e3#32, 0x00188893#32, 0x0480006f#32
]

set_option maxRecDepth 8000 in
private theorem htBtLCode_len : htBtLCode.length = 4 := rfl

set_option maxRecDepth 8000 in
theorem codeAt_htBtL : CodeAt signImage SG_PC_ht_bt_l htBtLCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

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

private theorem hmsg_pos_extract (ans : BitVec 256) :
    (((ans.extractLsb' 0 64) <<< 6) >>> 21) = BitVec.ofNat 64 (ans.extractLsb' 15 43).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h43 : i < 43
  · have hlt64 : 21 + i < 64 := by omega
    have hnot6 : ¬ (21 + i < 6) := by omega
    have heq : 21 + i - 6 = 15 + i := by omega
    simp only [hlt64, hnot6, heq, show 15 + i < 64 by omega, decide_true, Bool.true_and]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [h43]
  · have hge : ¬ (21 + i < 64) := by omega
    have h0 : Nat.testBit (ans.extractLsb' 15 43).toNat i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (ans.extractLsb' 15 43).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [hge]

private theorem wct_coord_extract (ans : BitVec 256) (j : Fin 5) :
    let word := ans.extractLsb' (64 * (1 + j.val / 2)) 64
    let w := if j.val % 2 = 0 then word else word >>> 32
    let hj := wctHeight j.val
    (w &&& ((1#64 <<< hj) + 0xffffffffffffffff#64)) = BitVec.ofNat 64 (extractRawCoord ans j).1.val ∧
    ((w >>> hj) &&& 0x7FFF#64) = BitVec.ofNat 64 (extractRawCoord ans j).2.val := by
  dsimp only [extractRawCoord, wctH, slotBase]
  set hj := wctHeight j.val
  have hhj_rng : hj = 9 ∨ hj = 10 := by unfold hj wctHeight; split_ifs <;> simp
  have hmask : (1#64 <<< hj) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hj - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
    have hpow : 1 ≤ 2 ^ hj := Nat.one_le_pow hj 2 (by decide)
    have hpow_lt : 2 ^ hj < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have h1 := bv_ofNat_add_neg1 (n := 2 ^ hj - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow] at h1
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
    rw [hmask, BitVec.getLsbD_and, getLsbD_mask64 hj i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hlt : i < hj
    · simp only [hlt, decide_true, Bool.and_true]
      rw [hw_bit i (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [hlt]
    · simp only [hlt, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        show (0x7FFF#64 : Word) = BitVec.ofNat 64 (2 ^ 15 - 1) by rfl,
        getLsbD_mask64 15 i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h15 : i < 15
    · simp only [h15, decide_true, Bool.and_true]
      rw [hw_bit (hj + i) (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [h15, Nat.add_assoc]
    · simp only [h15, decide_false, Bool.and_false]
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
      Nat.mod_eq_of_lt (lt_trans hhm (by decide : 2 ^ 5 < 2 ^ 22))]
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

private theorem bv_shr_truncate8_eq_extract24 (n b : Nat) (hb : b < 3) :
    ((BitVec.ofNat 64 n >>> (8 * b)).truncate 8) = (BitVec.ofNat 24 n).extractLsb' (8 * b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    show 8 * b + i < 64 by omega, show 8 * b + i < 24 by omega]

private theorem getMem_setByte_congr {s1 s2 : MachineState} (h : ∀ a, s1.getMem a = s2.getMem a)
    (addr : Word) (v : BitVec 8) (a : Word) :
    (s1.setByte addr v).getMem a = (s2.setByte addr v).getMem a := by
  unfold MachineState.setByte
  by_cases he : a = alignToDword addr
  · subst he; simp [MachineState.getMem_setMem_eq, h]
  · simp [MachineState.getMem_setMem_ne he, h]

private theorem decodeWots_some_digit_lt {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeWots l ans = some v) (ci : Nat) (hci : ci < htL l) :
    htVf v ci ≤ htW l - 1 := by
  have hv := ((decodeWots_some_iff l ans v).mp h).2.1
  have h21 : ci < 21 := by unfold htL at hci; split_ifs at hci <;> omega
  simp only [htVf, h21, ↓reduceDIte]
  have := hv ⟨ci, h21⟩
  omega

private theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  rw [htSigBase_step l hl]
  exact htSigBase_le (l + 1)

private theorem wctSigBase_bound (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + wctHeight j ≤ TOTAL_NODES := by
  rw [wctSigBase_step j hj]
  have := wctSigBase_le (j + 1)
  unfold TOTAL_NODES; omega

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
    (hdisj : ∀ rng ∈ ranges, 0x1680 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid t := by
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
    (hdisj : ∀ rng ∈ ranges, 0x1680 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid t := by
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
  hftsLo : ∀ k < 5,
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26))).getLsbD (3 + k) =
      (BitVec.ofNat 28 ctrFts).getLsbD k
  hftsHi : ∀ b < 3,
    s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b)) =
      (BitVec.ofNat 28 ctrFts).extractLsb' (5 + 8 * b) 8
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
  hftsLo := fun k hk => by rw [hlm.getByte _ (by decide)]; exact h.hftsLo k hk
  hftsHi := fun b hb => by
    rw [hlm.getByte _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)]; simp [LAYOUT_SIG, OFF_HI]; omega)]
    exact h.hftsHi b hb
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

private theorem SigPrefixInv.of_bytesBelowDAE {skSeed r : BitVec 128} {ctrFts nNodes : Nat}
    {sigNodes : List Node} {s t : MachineState}
    (h : SigPrefixInv skSeed r ctrFts nNodes sigNodes s)
    (hb : ∀ a : Word, a.toNat < 0xdae → t.getByte a = s.getByte a)
    (hn : nNodes ≤ TOTAL_NODES) :
    SigPrefixInv skSeed r ctrFts nNodes sigNodes t := by
  have hmem_lo : ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 ≤ 0xdae → t.getMem a = s.getMem a := by
    intro a hal ha
    apply getMem_eq_of_getByte_8 a hal
    intro j hj
    have hlt : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; exact Nat.mod_eq_of_lt (by omega)
    exact hb _ (by omega)
  exact {
    hsk0 := by rw [hmem_lo 16#64 (by decide) (by decide), h.hsk0]
    hsk1 := by rw [hmem_lo 24#64 (by decide) (by decide), h.hsk1]
    hr0 := by rw [hmem_lo _ (by decide) (by decide), h.hr0]
    hr1 := by rw [hmem_lo _ (by decide) (by decide), h.hr1]
    hftsLo := fun k hk => by rw [hb _ (by decide)]; exact h.hftsLo k hk
    hftsHi := fun b hblt => by
      rw [hb _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI]; omega)]; simp [LAYOUT_SIG, OFF_HI]; omega)]
      exact h.hftsHi b hblt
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
      exact ⟨by rw [hmem_lo _
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES]; omega)
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
                hnd.1],
             by rw [hmem_lo _
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES]; omega)
                  (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega),
                hnd.2.1],
             by rw [hb _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)]; simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega), hnd.2.2]⟩
  }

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
  hftsLo := fun k hk => by rw [(hsr.preserves_ctrFts hbound).1 k hk]; exact hpre.hftsLo k hk
  hftsHi := fun b hb => by rw [(hsr.preserves_ctrFts hbound).2 b hb]; exact hpre.hftsHi b hb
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

private def sgBlkPrfPre     : List (BitVec 32) := (signTopCode.drop 1).take 20
private def sgBlkPrfPost    : List (BitVec 32) := (signTopCode.drop 22).take 9
private def sgBlkHMsgPre    : List (BitVec 32) := (signTopCode.drop 31).take 8
private def sgBlkHMsgChk    : List (BitVec 32) := (signTopCode.drop 41).take 1
private def sgBlkHMsgNext   : List (BitVec 32) := (signTopCode.drop 42).take 2
private def sgBlkFail       : List (BitVec 32) := (signTopCode.drop 44).take 2
private def sgBlkHMsgOk     : List (BitVec 32) := (signTopCode.drop 47).take 11
private def sgBlkWctCoord0  : List (BitVec 32) := (signWctCode.drop 0).take 8
private def sgBlkWctCoordSh : List (BitVec 32) := (signWctCode.drop 8).take 1
private def sgBlkWctH0      : List (BitVec 32) := (signWctCode.drop 9).take 2
private def sgBlkWctH1      : List (BitVec 32) := (signWctCode.drop 11).take 1
private def sgBlkWctCoord1  : List (BitVec 32) := (signWctCode.drop 12).take 8
private def sgBlkWctCallP   : List (BitVec 32) := (signWctCode.drop 21).take 3
private def sgBlkWctPost    : List (BitVec 32) := (signWctCode.drop 25).take 13
private def sgBlkWctExit    : List (BitVec 32) := (signWctCode.drop 38).take 1
private def sgBlkFrPre      : List (BitVec 32) := (signTopCode.drop 89).take 15
private def sgBlkFrPost     : List (BitVec 32) := (signTopCode.drop 105).take 6
private def sgBlkHtH0       : List (BitVec 32) := (signTopCode.drop 111).take 3
private def sgBlkHtH1       : List (BitVec 32) := (signTopCode.drop 114).take 1
private def sgBlkHtSetup    : List (BitVec 32) := (signTopCode.drop 115).take 22
private def sgBlkHWotsPre   : List (BitVec 32) := (signTopCode.drop 137).take 8
private def sgBlkHWotsChk   : List (BitVec 32) := (signTopCode.drop 147).take 1
private def sgBlkHWotsNext  : List (BitVec 32) := (signTopCode.drop 148).take 2
private def sgBlkHWotsFail  : List (BitVec 32) := (signTopCode.drop 150).take 1
private def sgBlkCtrAddr    : List (BitVec 32) := (signTopCode.drop 151).take 5
private def sgBlkCtrSh1     : List (BitVec 32) := (signTopCode.drop 157).take 1
private def sgBlkCtrSh2     : List (BitVec 32) := (signTopCode.drop 159).take 1
private def sgBlkHtCallP    : List (BitVec 32) := (signTopCode.drop 161).take 3
private def sgBlkHtBtDisp   : List (BitVec 32) := (htBtLCode.drop 0).take 2
private def sgBlkHtBt21     : List (BitVec 32) := (htBtLCode.drop 2).take 2
private def sgBlkHtPost     : List (BitVec 32) := (signTopCode.drop 165).take 9
private def sgBlkOk         : List (BitVec 32) := (signTopCode.drop 174).take 2

shrincs_block sgSymPrfPre     := symRun {} sgBlkPrfPre     0x1000#64 26
shrincs_block sgSymPrfPost    := symRun {} sgBlkPrfPost    0x1000#64 18
shrincs_block sgSymHMsgPre    := symRun {} sgBlkHMsgPre    0x1000#64 12
shrincs_block sgSymHMsgChk    := symRun {} sgBlkHMsgChk    0x1000#64 8
shrincs_block sgSymHMsgNext   := symRun {} sgBlkHMsgNext   0x1000#64 8
shrincs_block sgSymFail       := symRun {} sgBlkFail       0x1000#64 8
shrincs_block sgSymHMsgOk     := symRun {} sgBlkHMsgOk     0x1000#64 16
shrincs_block sgSymWctCoord0  := symRun {} sgBlkWctCoord0  0x1000#64 12
shrincs_block sgSymWctCoordSh := symRun {} sgBlkWctCoordSh 0x1000#64 8
shrincs_block sgSymWctH0      := symRun {} sgBlkWctH0      0x1000#64 8
shrincs_block sgSymWctH1      := symRun {} sgBlkWctH1      0x1000#64 8
shrincs_block sgSymWctCoord1  := symRun {} sgBlkWctCoord1  0x1000#64 12
shrincs_block sgSymWctCallP   := symRun {} sgBlkWctCallP   0x1000#64 8
shrincs_block sgSymWctPost    := symRun {} sgBlkWctPost    0x1000#64 18
shrincs_block sgSymWctExit    := symRun {} sgBlkWctExit    0x1000#64 4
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
shrincs_block sgSymHtBtDisp   := symRun {} sgBlkHtBtDisp   0x1000#64 8
shrincs_block sgSymHtBt21     := symRun {} sgBlkHtBt21     0x1000#64 8
shrincs_block sgSymHtPost     := symRun {} sgBlkHtPost     0x1000#64 14
shrincs_block sgSymOk         := symRun {} sgBlkOk         0x1000#64 8

private theorem sgIndepPrfPre     : allPcIndep sgBlkPrfPre     = true := rfl
private theorem sgIndepPrfPost    : allPcIndep sgBlkPrfPost    = true := rfl
private theorem sgIndepHMsgPre    : allPcIndep sgBlkHMsgPre    = true := rfl
private theorem sgIndepHMsgChk    : allPcIndep sgBlkHMsgChk    = true := rfl
private theorem sgIndepHMsgNext   : allPcIndep sgBlkHMsgNext   = true := rfl
private theorem sgIndepFail       : allPcIndep sgBlkFail       = true := rfl
private theorem sgIndepHMsgOk     : allPcIndep sgBlkHMsgOk     = true := rfl
private theorem sgIndepWctCoord0  : allPcIndep sgBlkWctCoord0  = true := rfl
private theorem sgIndepWctCoordSh : allPcIndep sgBlkWctCoordSh = true := rfl
private theorem sgIndepWctH0      : allPcIndep sgBlkWctH0      = true := rfl
private theorem sgIndepWctH1      : allPcIndep sgBlkWctH1      = true := rfl
private theorem sgIndepWctCoord1  : allPcIndep sgBlkWctCoord1  = true := rfl
private theorem sgIndepWctCallP   : allPcIndep sgBlkWctCallP   = true := rfl
private theorem sgIndepWctPost    : allPcIndep sgBlkWctPost    = true := rfl
private theorem sgIndepWctExit    : allPcIndep sgBlkWctExit    = true := rfl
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
private theorem sgIndepHtBtDisp   : allPcIndep sgBlkHtBtDisp   = true := rfl
private theorem sgIndepHtBt21     : allPcIndep sgBlkHtBt21     = true := rfl
private theorem sgIndepHtPost     : allPcIndep sgBlkHtPost     = true := rfl
private theorem sgIndepOk         : allPcIndep sgBlkOk         = true := rfl

private theorem sgPresPrfPre     : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymPrfPre.res.st.regs = true := rfl
private theorem sgPresPrfPost    : regFilePreserved [.x7, .x8, .x9, .x18, .x28, .x29] sgSymPrfPost.res.st.regs = true := rfl
private theorem sgPresHMsgPre    : regFilePreserved [.x5, .x10, .x11, .x12] sgSymHMsgPre.res.st.regs = true := rfl
private theorem sgPresHMsgChk    : regFilePreserved [] sgSymHMsgChk.res.st.regs = true := rfl
private theorem sgPresHMsgNext   : regFilePreserved [.x8] sgSymHMsgNext.res.st.regs = true := rfl
private theorem sgPresFail       : regFilePreserved [.x5, .x10] sgSymFail.res.st.regs = true := rfl
private theorem sgPresHMsgOk     : regFilePreserved [.x5, .x6, .x21, .x3, .x4, .x17, .x29] sgSymHMsgOk.res.st.regs = true := rfl
private theorem sgPresWctCoord0  : regFilePreserved [.x5, .x6, .x7] sgSymWctCoord0.res.st.regs = true := rfl
private theorem sgPresWctCoordSh : regFilePreserved [.x7] sgSymWctCoordSh.res.st.regs = true := rfl
private theorem sgPresWctH0      : regFilePreserved [.x19] sgSymWctH0.res.st.regs = true := rfl
private theorem sgPresWctH1      : regFilePreserved [.x19] sgSymWctH1.res.st.regs = true := rfl
private theorem sgPresWctCoord1  : regFilePreserved [.x6, .x10, .x20, .x28] sgSymWctCoord1.res.st.regs = true := rfl
private theorem sgPresWctCallP   : regFilePreserved [.x8, .x9, .x18] sgSymWctCallP.res.st.regs = true := rfl
private theorem sgPresWctPost    : regFilePreserved [.x5, .x6, .x21, .x3, .x17] sgSymWctPost.res.st.regs = true := rfl
private theorem sgPresWctExit    : regFilePreserved [] sgSymWctExit.res.st.regs = true := rfl
private theorem sgPresFrPre      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymFrPre.res.st.regs = true := rfl
private theorem sgPresFrPost     : regFilePreserved [.x7, .x3, .x23, .x24, .x25, .x17] sgSymFrPost.res.st.regs = true := rfl
private theorem sgPresHtH0       : regFilePreserved [.x5, .x19] sgSymHtH0.res.st.regs = true := rfl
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
private theorem sgPresHtBtDisp   : regFilePreserved [.x5] sgSymHtBtDisp.res.st.regs = true := rfl
private theorem sgPresHtBt21     : regFilePreserved [.x17] sgSymHtBt21.res.st.regs = true := rfl
private theorem sgPresHtPost     : regFilePreserved [.x5, .x3, .x23, .x24, .x25, .x4, .x17] sgSymHtPost.res.st.regs = true := rfl
private theorem sgPresOk         : regFilePreserved [.x5, .x10] sgSymOk.res.st.regs = true := rfl

private theorem sgMemNilHMsgChk    : sgSymHMsgChk.res.st.mem = [] := rfl
private theorem sgMemNilHMsgNext   : sgSymHMsgNext.res.st.mem = [] := rfl
private theorem sgMemNilFail       : sgSymFail.res.st.mem = [] := rfl
private theorem sgMemNilWctCoord0  : sgSymWctCoord0.res.st.mem = [] := rfl
private theorem sgMemNilWctCoordSh : sgSymWctCoordSh.res.st.mem = [] := rfl
private theorem sgMemNilWctH0      : sgSymWctH0.res.st.mem = [] := rfl
private theorem sgMemNilWctH1      : sgSymWctH1.res.st.mem = [] := rfl
private theorem sgMemNilWctCoord1  : sgSymWctCoord1.res.st.mem = [] := rfl
private theorem sgMemNilWctCallP   : sgSymWctCallP.res.st.mem = [] := rfl
private theorem sgMemNilWctExit    : sgSymWctExit.res.st.mem = [] := rfl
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
private theorem sgMemNilHtBtDisp   : sgSymHtBtDisp.res.st.mem = [] := rfl
private theorem sgMemNilHtBt21     : sgSymHtBt21.res.st.mem = [] := rfl
private theorem sgMemNilHtPost     : sgSymHtPost.res.st.mem = [] := rfl
private theorem sgMemNilOk         : sgSymOk.res.st.mem = [] := rfl

private theorem decode_jal_bwc : decodeInstruction 0x338000ef#32 = some (.base (.JAL .x1 0x338#21)) := rfl
private theorem decode_jal_ch  : decodeInstruction 0x418000ef#32 = some (.base (.JAL .x1 0x418#21)) := rfl
private theorem decode_jal_wu  : decodeInstruction 0x9e5ff0ef#32 = some (.base (.JAL .x1 0x1ff9e4#21)) := rfl
private theorem decode_jal_bt1 : decodeInstruction 0xb7dff0ef#32 = some (.base (.JAL .x1 0x1ffb7c#21)) := rfl
private theorem decode_jal_dwl : decodeInstruction 0x7e8000ef#32 = some (.base (.JAL .x1 0x7e8#21)) := rfl
private theorem decode_sb_c0   : decodeInstruction 0x00828023#32 = some (.base (.SB .x5 .x8 0#12)) := rfl
private theorem decode_sb_c1   : decodeInstruction 0x006280a3#32 = some (.base (.SB .x5 .x6 1#12)) := rfl
private theorem decode_sb_c2   : decodeInstruction 0x00628123#32 = some (.base (.SB .x5 .x6 2#12)) := rfl
private theorem decode_jal_btl : decodeInstruction 0x03d000ef#32 = some (.base (.JAL .x1 0x83c#21)) := rfl

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : signTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch signImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_signTop idx w hw s hpc

private theorem wct_fetch_eq (idx : Nat) (w : BitVec 32) (hw : signWctCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * idx)) :
    fetch signImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_signWct idx w hw s hpc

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
      CodeAt.sub codeAt_signTop 44 2 (by rw [signTopCode_len]; decide)
  have hst : Steps signImage s 2 2 _ := symRun_reloc sgSymFail sgIndepFail hsub s hpc trivial
  set t := sgSymFail.res.st.toState s (sgSymFail.res.pc.eval s + (SG_PC_sign_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 46) := by
    simp only [t, SymState.toState_pc, sgSymFail.res, E.eval]
    exact bv_reloc_pc0 SG_PC_sign_fail 8#64
  have hecall : signTopCode[46]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 46 _ hecall t htpc, decode_ecall]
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

/-- Symbolic-fuel lockstep simulation of `sign_hmsg_loop` (`idx 35..47`) against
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
      WctCntTableValid s →
      SimRun signImage s (searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr) (48 * fuel)
        (fun t res cost =>
          cost.steps ≤ 48 * fuel ∧
          cost.cycles ≤ 177 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrFts, (posBv, coords)) =>
              ∃ mAns : BitVec 256,
                ctrFts < M_FTS ∧
                posBv = mAns.extractLsb' 15 43 ∧
                (∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
                  (coords j).2.val = (extractRawCoord mAns j).2.val) ∧
                t.pc = SG_PC_sign_hmsg_ok ∧
                t.getReg .x2 = SP_INIT ∧
                t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
                t.getReg .x12 = ADDR_DIG ∧
                LowMemEq sStart t ∧
                DigValid mAns t ∧
                WctCntTableValid t) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hmsg_loop sgBlkHMsgPre := by
    simpa [sgBlkHMsgPre, SG_PC_sign_hmsg_loop] using
      CodeAt.sub codeAt_signTop 31 8 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 41)) sgBlkHMsgChk :=
    CodeAt.sub codeAt_signTop 41 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 42)) sgBlkHMsgNext :=
    CodeAt.sub codeAt_signTop 42 2 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[39]? = some 0x00000073#32 := rfl
  have hjal_ch_code : signTopCode[40]? = some 0x418000ef#32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hsp hx8 hx9 hx18 htail hlow hcnt
    have hctr_lt : ctr < M_FTS := by omega
    have hctr_u32 : ctr < 2 ^ 32 := lt_trans hctr_lt (by unfold M_FTS; omega)
    -- 1. sgBlkHMsgPre (8 steps): write w0 to HBUF[0], setup hash args
    have hoblPre : sgSymHMsgPre.res.obligs s := by
      simp [Result.obligs, sgSymHMsgPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx18, ADDR_HBUF]; decide
    have hstPre : Steps signImage s 8 8 _ := symRun_reloc sgSymHMsgPre sgIndepHMsgPre hsubPre s hpc hoblPre
    set s1 := sgSymHMsgPre.res.st.toState s
      (sgSymHMsgPre.res.pc.eval s + (SG_PC_sign_hmsg_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHMsgPre s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 39) := by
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
      rw [top_fetch_eq 39 _ hecall_code s1 hpc1, decode_ecall]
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
              posBv = mAns.extractLsb' 15 43 ∧
              (∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
                (coords j).2.val = (extractRawCoord mAns j).2.val) ∧
              t.pc = SG_PC_sign_hmsg_ok ∧
              t.getReg .x2 = SP_INIT ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
              t.getReg .x12 = ADDR_DIG ∧
              LowMemEq sStart t ∧
              DigValid mAns t ∧
              WctCntTableValid t)
      (fun sHash mAns c1 ⟨cH, ⟨hsH, hcH⟩, _, _⟩ _ => by
      subst hsH
      have hpcH : (writeHash s1 mAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 40) := by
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
      -- 2. jal ra, check_hmsg (1 step) + checkHMsg_spec (kCh <= 35) + sgBlkHMsgChk (1 step)
      have hfJalCh : fetch signImage (writeHash s1 mAns) = some (.base (.JAL .x1 0x418#21)) := by
        rw [top_fetch_eq 40 _ hjal_ch_code _ hpcH, decode_jal_ch]
      have hstJalCh := Steps.of_jal_ra hfJalCh
      set s2 := ((writeHash s1 mAns).setReg .x1 ((writeHash s1 mAns).pc + 4#64)).setPC
        ((writeHash s1 mAns).pc + signExtend21 0x418#21)
      have hpc2 : s2.pc = SG_PC_check_hmsg := by
        change (writeHash s1 mAns).pc + signExtend21 0x418#21 = _; rw [hpcH]; decide
      have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 41) := by
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
      have hdig2 : ∀ k < 4, s2.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = mAns.extractLsb' (64 * k) 64 := by
        intro k hk; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hdigH k hk
      obtain ⟨kCh, s3, hkCh, hstCh, hpc3, hch3, hregs3, hmem3⟩ :=
        checkHMsg_spec codeAt_checkHMsg_sign mAns s2 hpc2
          (by simpa using hdig2 0 (by decide)) (hdig2 1 (by decide))
          (hdig2 2 (by decide)) (hdig2 3 (by decide))
      have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 41) := by
        rw [hpc3, hs2_ra]; decide
      have hstChk : Steps signImage s3 1 1 _ := symRun_reloc sgSymHMsgChk sgIndepHMsgChk hsubChk s3 hpc3' trivial
      set s4 := sgSymHMsgChk.res.st.toState s3
        (sgSymHMsgChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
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
      have hs4_12 : s4.getReg .x12 = ADDR_DIG := by
        rw [hregs4 .x12 (by simp), hregs3 .x12 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hs1_x12]
      cases hdm : decodeHMsg mAns with
      | some d =>
        have hs3_10 : s3.getReg .x10 = 1#64 := by rw [hch3, hdm]; rfl
        have hpc4 : s4.pc = SG_PC_sign_hmsg_ok := by
          simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10,
            show (1#64 != 0#64) = true by decide, ↓reduceIte]
          decide
        have hd_parts : d.1 = mAns.extractLsb' 15 43 ∧
            ∀ j : Fin 5, (d.2 j).1 = (extractRawCoord mAns j).1 ∧
              (d.2 j).2.val = (extractRawCoord mAns j).2.val := by
          unfold decodeHMsg at hdm
          split_ifs at hdm with hcond
          cases hdm; exact ⟨rfl, fun j => ⟨rfl, rfl⟩⟩
        refine (SimRun.of_steps_val (some (ctr, d)) hStepChChk).conseq (m₂ := 39 + 48 * fuel') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by dsimp; omega, by dsimp; omega, mAns, hctr_lt, hd_parts.1, hd_parts.2, hpc4,
          hs4_sp, hs4_8, hs4_12,
          fun a ha => (hmem4 a).trans (hlowH a ha),
          fun k hk => by rw [hmem4]; exact hdigH k hk,
          fun m hm sum hs => by unfold MachineState.getHalfword; rw [hmem4]; exact hcntH m hm sum hs⟩
      | none =>
        have hs3_10 : s3.getReg .x10 = 0#64 := by rw [hch3, hdm]; rfl
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 42) := by
          simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10,
            show (0#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 41)) 4#64
        -- 3. sgBlkHMsgNext (2 steps)
        have hstNext : Steps signImage s4 2 2 _ := symRun_reloc sgSymHMsgNext sgIndepHMsgNext hsubNext s4 hpc4 trivial
        set s5 := sgSymHMsgNext.res.st.toState s4
          (sgSymHMsgNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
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
            (fun m hm sum hs => by unfold MachineState.getHalfword; rw [hmem5]; exact hcntH m hm sum hs)
          refine (SimRun.steps_then hStepAll hrec).conseq (m₂ := 39 + 48 * (fuel'' + 1)) (by omega) ?_
          rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
          exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
      (m₂ := 48 * (fuel' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ============================================================================
    SECTION 6: Phase 3 — WCT-Forest Loop (`sign_wct_loop`)
    ============================================================================ -/

private def WCT_ITER_STEPS  : Nat := 5000000
private def WCT_ITER_CYCLES : Nat := 35000000

private theorem btMem_aligned :
    ∀ rng ∈ ((0x0060, 0x0E50) :: (SP_INIT.toNat - 64, SP_INIT.toNat) :: btScratchMem),
      rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng
  simp only [btScratchMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide)

private theorem wct_step_bound {hj kSh kH kWu rem' : Nat} (hhj : hj = 9 ∨ hj = 10)
    (h1 : kSh ≤ 1) (h2 : kH ≤ 1) (h3 : kWu ≤ 2000) :
    8 + kSh + 2 + kH + 8 + 1 + kWu + 3 + 1 + (46 + subtreeMaxSteps true hj) + (14 + WCT_ITER_STEPS * rem') ≤
      WCT_ITER_STEPS * (rem' + 1) := by
  rcases hhj with rfl | rfl <;>
    (simp only [WCT_ITER_STEPS, subtreeMaxSteps, leafMaxSteps, ite_true]; omega)

private theorem wct_cost_steps_bound {hj kSh kH kWu rem' cBs c2s : Nat} (hhj : hj = 9 ∨ hj = 10)
    (h1 : kSh ≤ 1) (h2 : kH ≤ 1) (h3 : kWu ≤ 2000)
    (hB : cBs ≤ 46 + subtreeMaxSteps true hj) (h2s : c2s ≤ 14 + WCT_ITER_STEPS * rem') :
    8 + kSh + 2 + kH + 8 + 1 + kWu + 3 + 1 + cBs + c2s ≤ WCT_ITER_STEPS * (rem' + 1) := by
  rcases hhj with rfl | rfl <;>
    (simp only [WCT_ITER_STEPS, subtreeMaxSteps, leafMaxSteps, ite_true] at hB h2s ⊢; omega)

private theorem wct_cost_cycles_bound {hj kSh kH kWu rem' cBc c2c : Nat} (hhj : hj = 9 ∨ hj = 10)
    (h1 : kSh ≤ 1) (h2 : kH ≤ 1) (h3 : kWu ≤ 2000)
    (hB : cBc ≤ 46 + subtreeMaxCycles true hj) (h2c : c2c ≤ 14 + WCT_ITER_CYCLES * rem') :
    8 + kSh + 2 + kH + 8 + 1 + kWu + 3 + 1 + cBc + c2c ≤ WCT_ITER_CYCLES * (rem' + 1) := by
  rcases hhj with rfl | rfl
  · have hsub : subtreeMaxCycles true 9 = 14975750 := rfl
    rw [hsub] at hB
    simp only [WCT_ITER_CYCLES] at h2c ⊢; omega
  · have hsub : subtreeMaxCycles true 10 = 29951750 := rfl
    rw [hsub] at hB
    simp only [WCT_ITER_CYCLES] at h2c ⊢; omega

private theorem signWct_loop (skSeed r : BitVec 128) (ctrFts : Nat) (mAns : BitVec 256) (pos : Nat)
    (coords : WctCoords)
    (hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
      (coords j).2.val = (extractRawCoord mAns j).2.val)
    (_hpos : pos < 2 ^ 43) :
    ∀ (rem j : Nat) (roots sigNodes : List Node) (s : MachineState),
      1 ≤ rem → j + rem = WCT_K → (hlen_r : roots.length = j) →
      s.pc = SG_PC_sign_wct_new →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (wctSigBase j) →
      s.getReg .x3 = BitVec.ofNat 64 j →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x17 = BitVec.ofNat 64 (hiMaskOf roots.reverse) →
      SigPrefixInv skSeed r ctrFts (wctSigBase j) sigNodes s →
      DigValid mAns s →
      WctCntTableValid s →
      (∀ k (hk : k < j),
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) =
          nodeLo0 (roots.reverse[k]'(by rw [List.length_reverse, hlen_r]; exact hk)) ∧
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) =
          nodeLo1 (roots.reverse[k]'(by rw [List.length_reverse, hlen_r]; exact hk))) →
      SimRun signImage s (signWctLoop skSeed pos coords rem roots sigNodes)
        (WCT_ITER_STEPS * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) ∧
          t.getReg .x2 = SP_INIT ∧
          t.getReg .x4 = BitVec.ofNat 64 pos ∧
          t.getReg .x17 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          res.1.length = WCT_K ∧
          SigPrefixInv skSeed r ctrFts 66 res.2 t ∧
          (∀ k (hk : k < res.1.length),
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (res.1[k]'hk) ∧
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (res.1[k]'hk)) ∧
          cost.steps ≤ WCT_ITER_STEPS * rem ∧
          cost.cycles ≤ WCT_ITER_CYCLES * rem) := by
  have hsubC0 : CodeAt signImage SG_PC_sign_wct_new sgBlkWctCoord0 := by
    simpa [sgBlkWctCoord0] using CodeAt.sub codeAt_signWct 0 8 (by rw [signWctCode_len]; decide)
  have hsubCSh : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 8)) sgBlkWctCoordSh :=
    CodeAt.sub codeAt_signWct 8 1 (by rw [signWctCode_len]; decide)
  have hsubH0 : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 9)) sgBlkWctH0 :=
    CodeAt.sub codeAt_signWct 9 2 (by rw [signWctCode_len]; decide)
  have hsubH1 : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 11)) sgBlkWctH1 :=
    CodeAt.sub codeAt_signWct 11 1 (by rw [signWctCode_len]; decide)
  have hsubC1 : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 12)) sgBlkWctCoord1 :=
    CodeAt.sub codeAt_signWct 12 8 (by rw [signWctCode_len]; decide)
  have hsubCP : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 21)) sgBlkWctCallP :=
    CodeAt.sub codeAt_signWct 21 3 (by rw [signWctCode_len]; decide)
  have hsubPost : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 25)) sgBlkWctPost :=
    CodeAt.sub codeAt_signWct 25 13 (by rw [signWctCode_len]; decide)
  have hsubExit : CodeAt signImage (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 38)) sgBlkWctExit :=
    CodeAt.sub codeAt_signWct 38 1 (by rw [signWctCode_len])
  have hjal_wu_code : signWctCode[20]? = some 0x9e5ff0ef#32 := rfl
  have hjal_bt_code : signWctCode[24]? = some 0xb7dff0ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro j roots sigNodes s _ hjrem hlen hpc hsp hs21 hs22 hs26 hs27 hsig hdig hcnt hfroot
    have hjlt : j < WCT_K := by unfold WCT_K at *; omega
    have hj_eq : WCT_K - (rem' + 1) = j := by omega
    set hj := wctHeight j
    have hhj_rng : hj = 9 ∨ hj = 10 := by unfold hj wctHeight; split_ifs <;> simp
    have hhj_mod64 : (BitVec.ofNat 64 hj).toNat % 64 = hj := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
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
    set s1 := sgSymWctCoord0.res.st.toState s (sgSymWctCoord0.res.pc.eval s + (SG_PC_sign_wct_new - 0x1000#64))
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
    -- Optional shift by 32 if j % 2 == 1
    have hStepCoordMid : ∃ (kSh : Nat) (s2 : MachineState),
        kSh ≤ 1 ∧
        Steps signImage s1 kSh kSh s2 ∧
        s2.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 9) ∧
        s2.getReg .x7 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
                         else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) ∧
        RegsPreserved [.x7] s1 s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hmod : j % 2 = 0
      · have hpc1 : s1.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 9) := by
          simp only [s1, SymState.toState_pc, sgSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
            hs22, hand1, hmod, beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_wct_new 0x24#64
        exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [hmod, hs1_x7], RegsPreserved.refl _ _, hmem1⟩
      · have hmod1 : j % 2 = 1 := by omega
        have hpc1 : s1.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 8) := by
          simp only [s1, SymState.toState_pc, sgSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
            hs22, hand1, hmod1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_wct_new 0x20#64
        have hstSh : Steps signImage s1 1 1 _ := symRun_reloc sgSymWctCoordSh sgIndepWctCoordSh hsubCSh s1 hpc1 trivial
        set s2 := sgSymWctCoordSh.res.st.toState s1
          (sgSymWctCoordSh.res.pc.eval s1 + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstSh, ?_, ?_, SymState.regsPreserved sgPresWctCoordSh s1 _,
          fun a => (SymState.memEq_of_nil sgMemNilWctCoordSh s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, sgSymWctCoordSh.res, E.eval]
          exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 8)) 4#64
        · simp only [s2, SymState.toState_getReg, sgSymWctCoordSh.res, RegFile.get, E.eval, BinOp.eval,
            hs1_x7, hsh32, hmod, ↓reduceIte]
    obtain ⟨kSh, s2, hkSh, hstSh, hpc2, hs2_x7, hregs2, hmem2⟩ := hStepCoordMid
    have hs2_22 : s2.getReg .x3 = BitVec.ofNat 64 j := by
      rw [hregs2 .x3 (by decide), hregs1 .x3 (by decide), hs22]
    -- 1b. Set x19 = wctHeight j (2 or 3 steps)
    have hstH0 : Steps signImage s2 2 2 _ := symRun_reloc sgSymWctH0 sgIndepWctH0 hsubH0 s2 hpc2 trivial
    set s2a := sgSymWctH0.res.st.toState s2
      (sgSymWctH0.res.pc.eval s2 + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
    have hregs2a : RegsPreserved [.x19] s2 s2a := SymState.regsPreserved sgPresWctH0 s2 _
    have hmem2a : ∀ a, s2a.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil sgMemNilWctH0 s2 _ a).trans (hmem2 a)
    have hStepWctH : ∃ (kH : Nat) (s2b : MachineState),
        kH ≤ 1 ∧
        Steps signImage s2a kH kH s2b ∧
        s2b.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 12) ∧
        s2b.getReg .x19 = BitVec.ofNat 64 hj ∧
        RegsPreserved [.x19] s2 s2b ∧
        (∀ a, s2b.getMem a = s.getMem a) := by
      by_cases hj0 : j = 0
      · have hhj10 : hj = 10 := by simp [hj, wctHeight, hj0]
        have hpc2a : s2a.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 11) := by
          simp only [s2a, SymState.toState_pc, sgSymWctH0.res, E.eval, CmpOp.eval, hs2_22, hj0,
            show ((BitVec.ofNat 64 0) != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 9)) 8#64
        have hstH1 : Steps signImage s2a 1 1 _ := symRun_reloc sgSymWctH1 sgIndepWctH1 hsubH1 s2a hpc2a trivial
        set s2b := sgSymWctH1.res.st.toState s2a
          (sgSymWctH1.res.pc.eval s2a + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
        refine ⟨1, s2b, le_rfl, hstH1, ?_, ?_,
          hregs2a.trans (SymState.regsPreserved sgPresWctH1 s2a _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil sgMemNilWctH1 s2a _ a).trans (hmem2a a)⟩
        · simp only [s2b, SymState.toState_pc, sgSymWctH1.res, E.eval]
          exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 11)) 4#64
        · simp [s2b, sgSymWctH1.res, RegFile.get, E.eval, hhj10]
      · have hhj9 : hj = 9 := by simp [hj, wctHeight, hj0]
        have hne0 : (BitVec.ofNat 64 j != 0#64) = true := by
          have hjcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by unfold WCT_K at hjlt; omega
          rcases hjcases with rfl | rfl | rfl | rfl <;> decide
        have hpc2a : s2a.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 12) := by
          simp only [s2a, SymState.toState_pc, sgSymWctH0.res, E.eval, CmpOp.eval, hs2_22, hne0, ↓reduceIte]
          exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 9)) 0xc#64
        exact ⟨0, s2a, by omega, Steps.refl _, hpc2a, by simp [s2a, sgSymWctH0.res, RegFile.get, E.eval, hhj9],
          hregs2a, hmem2a⟩
    obtain ⟨kH, s2b, hkH, hstH1, hpc2b, hs2b_19, hregs2b, hmem2b⟩ := hStepWctH
    have hs2b_x7 : s2b.getReg .x7 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
                                     else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) := by
      rw [hregs2b .x7 (by decide), hs2_x7]
    -- 2. sgBlkWctCoord1 (8 steps): s4 = child_j, a0 = rank_j
    have hstC1 : Steps signImage s2b 8 8 _ := symRun_reloc sgSymWctCoord1 sgIndepWctCoord1 hsubC1 s2b hpc2b trivial
    set s3 := sgSymWctCoord1.res.st.toState s2b
      (sgSymWctCoord1.res.pc.eval s2b + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
    have hregs3 : RegsPreserved [.x6, .x10, .x20, .x28] s2b s3 := SymState.regsPreserved sgPresWctCoord1 s2b _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil sgMemNilWctCoord1 s2b _ a).trans (hmem2b a)
    have hpc3 : s3.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 20) := by
      simp only [s3, SymState.toState_pc, sgSymWctCoord1.res, E.eval]
      exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 12)) 0x20#64
    let jFin : Fin 5 := ⟨j, hjlt⟩
    set coord := coords jFin
    have hcoord_ext := wct_coord_extract mAns jFin
    dsimp only at hcoord_ext
    have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 coord.1.val := by
      simp only [s3, SymState.toState_getReg, sgSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval,
        hs2b_x7, hs2b_19, hhj_mod64]
      rw [(hcoords jFin).1]; exact hcoord_ext.1
    have hs3_a0 : s3.getReg .x10 = BitVec.ofNat 64 coord.2.val := by
      simp only [s3, SymState.toState_getReg, sgSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval,
        hs2b_x7, hs2b_19, hhj_mod64]
      rw [(hcoords jFin).2]; exact hcoord_ext.2
    -- 3. jal ra, wct_unrank (1 step) + wctUnrank_spec
    have hfJalWu : fetch signImage s3 = some (.base (.JAL .x1 0x1ff9e4#21)) := by
      rw [wct_fetch_eq 20 _ hjal_wu_code s3 hpc3, decode_jal_wu]
    have hstJalWu := Steps.of_jal_ra hfJalWu
    set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1ff9e4#21)
    have hpc4 : s4.pc = SG_PC_wct_unrank := by
      change s3.pc + signExtend21 0x1ff9e4#21 = _; rw [hpc3]; decide
    have hs4_ra : s4.getReg .x1 = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 21) := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
    have hcnt4 : WctCntTableValid s4 := fun m hm sum hs => by
      unfold MachineState.getHalfword; dsimp only [s4]
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]; exact hcnt m hm sum hs
    have hs4_a0 : s4.getReg .x10 = BitVec.ofNat 64 coord.2.val := by
      dsimp only [s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a0]
    obtain ⟨kWu, s5, hkWu, hstWu, hpc5, hdig5, hregs5, hmem5⟩ :=
      wctUnrank_spec codeAt_wctUnrank_sign coord.2 s4 hpc4 hcnt4 hs4_a0
    have hpc5' : s5.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 21) := by
      rw [hpc5, hs4_ra]; decide
    -- 4. sgBlkWctCallP (3 steps) + jal ra, build_tree (1 step)
    have hstCP : Steps signImage s5 3 3 _ := symRun_reloc sgSymWctCallP sgIndepWctCallP hsubCP s5 hpc5' trivial
    set s6 := sgSymWctCallP.res.st.toState s5
      (sgSymWctCallP.res.pc.eval s5 + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
    have hregs6 : RegsPreserved [.x8, .x9, .x18] s5 s6 := SymState.regsPreserved sgPresWctCallP s5 _
    have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilWctCallP s5 _
    have hpc6 : s6.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 24) := by
      simp only [s6, SymState.toState_pc, sgSymWctCallP.res, E.eval]
      exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 21)) 0xc#64
    have hfJalBt : fetch signImage s6 = some (.base (.JAL .x1 0x1ffb7c#21)) := by
      rw [wct_fetch_eq 24 _ hjal_bt_code s6 hpc6, decode_jal_bt1]
    have hstJalBt := Steps.of_jal_ra hfJalBt
    set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x1ffb7c#21)
    have hpc7 : s7.pc = SG_PC_build_tree := by
      change s6.pc + signExtend21 0x1ffb7c#21 = _; rw [hpc6]; decide
    have hs7_ra : s7.getReg .x1 = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 25) := by
      dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
    -- Preserved regs & memory from s to s7
    have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x19, .x20, .x28] s s4 := by
      have h12 : RegsPreserved [.x5, .x6, .x7] s s2 :=
        hregs1.trans hregs2 (by decide) (by decide)
      have h12b : RegsPreserved [.x5, .x6, .x7, .x19] s s2b :=
        h12.trans hregs2b (by decide) (by decide)
      have h123 : RegsPreserved [.x5, .x6, .x7, .x10, .x19, .x20, .x28] s s3 :=
        h12b.trans hregs3 (by decide) (by decide)
      have h4 : RegsPreserved [.x1] s3 s4 :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact h123.trans h4 (by decide) (by decide)
    have hregs_s_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x19, .x20, .x28, .x29, .x30, .x31] s s5 :=
      hregs_s_s4.trans hregs5 (by decide) (by decide)
    have hregs_s5_s7 : RegsPreserved [.x1, .x8, .x9, .x18] s5 s7 := by
      have h67 : RegsPreserved [.x1] s6 s7 :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs6.trans h67 (by decide) (by decide)
    have hregs_s_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30, .x31] s s7 :=
      hregs_s_s5.trans hregs_s5_s7 (by decide) (by decide)
    have hs7_19 : s7.getReg .x19 = BitVec.ofNat 64 hj := by
      rw [hregs_s5_s7 .x19 (by decide), hregs5 .x19 (by decide)]
      dsimp only [s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregs3 .x19 (by decide), hs2b_19]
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
    have hPreSteps : Steps signImage s (8 + kSh + 2 + kH + 8 + 1 + kWu + 3 + 1)
        (8 + kSh + 2 + kH + 8 + 1 + kWu + 3 + 1) s7 :=
      Steps.of_eq ((((((((hstC0.trans hstSh).trans hstH0).trans hstH1).trans hstC1).trans hstJalWu).trans hstWu).trans hstCP).trans hstJalBt)
        (by omega) (by omega)
    -- 5. Call buildTree_spec!
    have hbt := buildTree_spec buildTreeLayout_sign true skSeed j pos hj (wctSigBase j)
      (some (coords ⟨j, hjlt⟩).1.val)
      (some (fun ci => if h : ci < WCT_LC then (wctUnrank (coords ⟨j, hjlt⟩).2 ⟨ci, h⟩).val else 0))
      codeAt_writeSigNode_sign
      (by intro h; cases h)
      (by unfold WCT_K at hjlt; omega) (by omega) s7 (by rw [hpc7]; decide)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_lo)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_hi)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_al)
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval])
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x3 (by decide), hs22])
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x4 (by decide), hs26])
      hs7_19
      (by rw [hregs_s_s7 .x21 (by decide), hs21])
      hsig7.hsk0 hsig7.hsk1
      ⟨coord.1.isLt,
       by rw [hregs_s5_s7 .x20 (by decide), hregs5 .x20 (by decide)]
          dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_s4],
       fun ci hci => by
         simp only [leafL, leafMaxStep, ite_true] at hci ⊢
         simp only [hci, ↓reduceDIte]
         have := (wctUnrank coord.2 ⟨ci, hci⟩).isLt
         unfold WCT_WC at *; omega,
       fun ci hci => by
         simp only [leafL, ite_true] at hci
         have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
           unfold MachineState.getByte; dsimp only [s7]
           rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
         rw [hgb, hdig5 ⟨ci, hci⟩]; simp [hci, coord, jFin],
       by simpa [leafL] using wctSigBase_bound j hjlt,
       fun idx hlo hhi => hsig7.hzero idx hlo (lt_of_lt_of_le hhi (by simpa [leafL] using wctSigBase_bound j hjlt))⟩
    -- 6. Rewrite signWctLoop and bind buildTree_spec with post-block + recursion
    rw [signWctLoop_succ skSeed pos coords rem' roots sigNodes j hj_eq hjlt]
    have hBtRun := SimRun.steps_then hPreSteps hbt
    refine (SimRun.bind hBtRun
      (m₂ := 14 + WCT_ITER_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x17 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        res.1.length = WCT_K ∧
        SigPrefixInv skSeed r ctrFts 66 res.2 t ∧
        (∀ k (hk : k < res.1.length),
          t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (res.1[k]'hk) ∧
          t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (res.1[k]'hk)) ∧
        c.steps ≤ 14 + WCT_ITER_STEPS * rem' ∧
        c.cycles ≤ 14 + WCT_ITER_CYCLES * rem')
      (fun s8 resBt cBt ⟨cB,
        ⟨hpc8, hs8_14, hs8_15, hs8_16, hregs8, ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, hmem8⟩, hcyB⟩, _, _⟩ _ => by
      rcases resBt with ⟨rootJ, authJ, chainsJ⟩
      dsimp only at hs8_14 hs8_15 hs8_16 hlenA hauth8 hlenS hsaved8
      have hpc8' : s8.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 25) := by
        rw [hpc8, hs7_ra]; decide
      have hs7_sp : s7.getReg .x2 = SP_INIT := by rw [hregs_s_s7 .x2 (by decide), hsp]
      rw [hs7_sp] at hmem8
      have hs8_sp : s8.getReg .x2 = SP_INIT := by rw [hregs8 .x2 (by decide), hs7_sp]
      have hs8_19 : s8.getReg .x19 = BitVec.ofNat 64 hj := by rw [hregs8 .x19 (by decide), hs7_19]
      have hs8_21 : s8.getReg .x21 = BitVec.ofNat 64 (wctSigBase j) := by
        rw [hregs8 .x21 (by decide), hregs_s_s7 .x21 (by decide), hs21]
      have hs8_22 : s8.getReg .x3 = BitVec.ofNat 64 j := by
        rw [hregs8 .x3 (by decide), hregs_s_s7 .x3 (by decide), hs22]
      have hs8_26 : s8.getReg .x4 = BitVec.ofNat 64 pos := by
        rw [hregs8 .x4 (by decide), hregs_s_s7 .x4 (by decide), hs26]
      have hs8_27 : s8.getReg .x17 = BitVec.ofNat 64 (hiMaskOf roots.reverse) := by
        rw [hregs8 .x17 (by decide), hregs_s_s7 .x17 (by decide), hs27]
      have hsig8 : SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (sigNodes ++ chainsJ ++ authJ) s8 := by
        rw [← wctSigBase_step j hjlt]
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
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            omega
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
        (sgSymWctPost.res.pc.eval s8 + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
      have hregs9 : RegsPreserved [.x5, .x6, .x21, .x3, .x17] s8 s9 := SymState.regsPreserved sgPresWctPost s8 _
      have hs9_sp : s9.getReg .x2 = SP_INIT := by rw [hregs9 .x2 (by decide), hs8_sp]
      have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (wctSigBase (j + 1)) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_21, hs8_19, show (4#64 : Word) = BitVec.ofNat 64 WCT_LC by rfl, bv_ofNat_add]
        rw [wctSigBase_step j hjlt]
      have hs9_22 : s9.getReg .x3 = BitVec.ofNat 64 (j + 1) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_22, bv_ofNat_add]
      have hs9_26 : s9.getReg .x4 = BitVec.ofNat 64 pos := by rw [hregs9 .x4 (by decide), hs8_26]
      have hs9_27 : s9.getReg .x17 = BitVec.ofNat 64 (hiMaskOf (rootJ :: roots).reverse) := by
        simp only [s9, SymState.toState_getReg, sgSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_27, hs8_16, hs8_22]
        have hmodj : (BitVec.ofNat 64 j).toNat % 64 = j := by
          rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; unfold WCT_K at hjlt; omega
        rw [hmodj]
        have hhm_lt : hiMaskOf roots.reverse < 2 ^ j := by
          simpa [hlen] using hiMaskOf_lt_pow roots.reverse
        have hmul : nodeHiBit rootJ * 2 ^ j < 2 ^ 64 := by
          have hb : nodeHiBit rootJ ≤ 1 := by unfold nodeHiBit; split <;> decide
          have hpow : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold WCT_K at hjlt; omega)
          calc nodeHiBit rootJ * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ hb
            _ < 2 ^ 64 := by omega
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
      have hsig9 : SigPrefixInv skSeed r ctrFts (wctSigBase (j + 1)) (sigNodes ++ chainsJ ++ authJ) s9 :=
        hsig8.of_lowMemEq
          (LowMemEq.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; decide))
          (by rw [← wctSigBase_step j hjlt]; exact wctSigBase_bound j hjlt)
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
        have hpc9 : s9.pc = SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 38) := by
          simp only [s9, SymState.toState_pc, sgSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hj4, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc SG_PC_sign_wct_new (BitVec.ofNat 64 (4 * 25)) 0x34#64
        have hstExit : Steps signImage s9 1 1 _ :=
          symRun_reloc sgSymWctExit sgIndepWctExit hsubExit s9 hpc9 trivial
        set s10 := sgSymWctExit.res.st.toState s9
          (sgSymWctExit.res.pc.eval s9 + (SG_PC_sign_wct_new + BitVec.ofNat 64 (4 * 38) - 0x1000#64))
        have hregs10 : RegsPreserved [] s9 s10 := SymState.regsPreserved sgPresWctExit s9 _
        have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemNilWctExit s9 _
        have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89) := by
          simp only [s10, SymState.toState_pc, sgSymWctExit.res, E.eval]
          decide
        have hsig10 : SigPrefixInv skSeed r ctrFts 66 (sigNodes ++ chainsJ ++ authJ) s10 := by
          have h9' : SigPrefixInv skSeed r ctrFts 66 (sigNodes ++ chainsJ ++ authJ) s9 := by
            rwa [hj4] at hsig9
          exact h9'.of_lowMemEq (fun a _ => hmem10 a) (by unfold TOTAL_NODES; omega)
        rw [signWctLoop_zero]
        refine (SimRun.of_steps_val ((rootJ :: roots).reverse, sigNodes ++ chainsJ ++ authJ)
          (hstPost.trans hstExit)).conseq (m₂ := 14 + WCT_ITER_STEPS * 0) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hpc10, by rw [hregs10 .x2 (by simp), hs9_sp],
          by rw [hregs10 .x4 (by simp), hs9_26],
          by rw [hregs10 .x17 (by simp), hs9_27],
          by simp [hlen, WCT_K, hj4],
          hsig10,
          fun k hk => by rw [hmem10, hmem10]; exact hfroot9 k (by simp [hlen] at hk; omega),
          by dsimp; omega, by dsimp; omega⟩
      | succ rem'' =>
        have hlt5 : j + 1 < 5 := by unfold WCT_K at hjrem; omega
        have hpc9 : s9.pc = SG_PC_sign_wct_new := by
          simp only [s9, SymState.toState_pc, sgSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hlt5, decide_true, ↓reduceIte]
          decide
        have hrec := ih (j + 1) (rootJ :: roots) (sigNodes ++ chainsJ ++ authJ) s9
          (by omega) (by omega) (by simp [hlen])
          hpc9 hs9_sp hs9_21 hs9_22 hs9_26 hs9_27 hsig9 hdig9 hcnt9 hfroot9
        refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 14 + WCT_ITER_STEPS * (rem'' + 1)) (by omega) ?_
        rintro t res c ⟨c', ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot, hst', hcy'⟩, _, rfl⟩ _
        exact ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot,
          by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩)).conseq
      (m₂ := WCT_ITER_STEPS * (rem' + 1)) (wct_step_bound hhj_rng hkSh hkH (by omega)) ?_
    rintro t res cost ⟨s8, resBt, c1, c2, ⟨cB, ⟨_, _, _, _, _, _, hcyB⟩, hstB, rfl⟩, _,
      ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, htsp, ht26, ht27, htlen, htsig, htfroot,
      wct_cost_steps_bound hhj_rng hkSh hkH (by omega) hstB hst2,
      wct_cost_cycles_bound hhj_rng hkSh hkH (by omega) hcyB hcy2⟩

/-! ============================================================================
    SECTION 7: Phase 4 — ForestRoot Hash (`0x117c..0x1230`)
    ============================================================================ -/

private theorem signForestRoot_spec (skSeed r : BitVec 128) (ctrFts pos : Nat)
    (treeRoots wctSigNodes : List Node)
    (_hpos : pos < 2 ^ 43) (hlen : treeRoots.length = WCT_K)
    (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 89))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs26 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hs27 : s.getReg .x17 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hsig : SigPrefixInv skSeed r ctrFts 66 wctSigNodes s)
    (hfroot : ∀ k (hk : k < treeRoots.length),
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (treeRoots[k]'hk) ∧
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (treeRoots[k]'hk)) :
    SimRun signImage s (hQuery (wireForestRoot pos treeRoots)) 23
      (fun t frAns cost =>
        t.pc = SG_PC_sign_ht_loop ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x3 = 0#64 ∧
        t.getReg .x23 = nodeLo0 (ansNode frAns) ∧
        t.getReg .x24 = nodeLo1 (ansNode frAns) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNode frAns)) ∧
        t.getReg .x4 = BitVec.ofNat 64 pos ∧
        t.getReg .x17 = BitVec.ofNat 64 66 ∧
        SigPrefixInv skSeed r ctrFts 66 wctSigNodes t ∧
        cost = ⟨22, 281, 2, 1⟩) := by
  have hsubPre : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 89)) sgBlkFrPre :=
    CodeAt.sub codeAt_signTop 89 15 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 105)) sgBlkFrPost :=
    CodeAt.sub codeAt_signTop 105 6 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[104]? = some 0x00000073#32 := rfl
  have hstPre : Steps signImage s 15 15 _ := symRun_reloc sgSymFrPre sgIndepFrPre hsubPre s hpc trivial
  set sPre := sgSymFrPre.res.st.toState s
    (sgSymFrPre.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 89) - 0x1000#64))
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s sPre :=
    SymState.regsPreserved sgPresFrPre s _
  have hpcPre : sPre.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 104) := by
    simp only [sPre, SymState.toState_pc, sgSymFrPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 89)) 0x3c#64
  have hPre_x5 : sPre.getReg .x5 = 0#64 := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval]
  have hPre_x10 : sPre.getReg .x10 = 0x16F0#64 := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval, BinOp.eval]
  have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 (64 * 2) := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval]
  have hPre_x12 : sPre.getReg .x12 = ADDR_HOUT := by simp [sPre, sgSymFrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch signImage sPre = some (.base .ECALL) := by
    rw [top_fetch_eq 104 _ hecall_code sPre hpcPre, decode_ecall]
  have hvalid : hashArgumentsValid sPre = true :=
    hashArgumentsValid_of sPre 0x16F0#64 ADDR_HOUT 2 hPre_x10 hPre_x11 hPre_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput sPre = wireForestRoot pos treeRoots := by
    rw [hashInput_eq_mkQuery sPre 0x16F0#64 2 (by decide) hPre_x10 hPre_x11 (by decide) (by decide)]
    unfold wireForestRoot wireCircuit
    apply mkQuery_congr; intro j hj
    have hlen5 : treeRoots.length = 5 := hlen
    have hnone : ∀ idx, 5 ≤ idx → treeRoots[idx]? = none := fun idx hidx =>
      List.getElem?_eq_none (by omega)
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                  j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x16F0#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs27, ↓reduceIte]
      exact pack_forestRoot_w0 treeRoots hlen
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x16f8#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs26, ↓reduceIte]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1700#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1708#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1710#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1718#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1720#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1728#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 8) = 0x1730#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 9) = 0x1738#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 10) = 0x1740#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 11) = 0x1748#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 12) = 0x1750#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 13) = 0x1758#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 14) = 0x1760#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 15) = 0x1768#64 by decide]
      simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
  have hlowPre : LowMemEq s sPre := by
    intro a ha
    have hne : ∀ k ∈ ([0x16F0#64, 0x16f8#64, 0x1750#64, 0x1758#64, 0x1760#64, 0x1768#64] : List Word),
        a ≠ k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
    simp only [sPre, SymState.toState_getMem, sgSymFrPre.res, memEval, Addr.eval, E.eval]
    simp [hne 0x16F0#64 (by simp), hne 0x16f8#64 (by simp), hne 0x1750#64 (by simp),
            hne 0x1758#64 (by simp), hne 0x1760#64 (by simp), hne 0x1768#64 (by simp)]
  have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hPre_x5 hvalid hquery)
  let postOut (u : MachineState) : MachineState :=
    sgSymFrPost.res.st.toState u (sgSymFrPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 105) - 0x1000#64))
  have hAll := SimRun.then_steps hPreHash (f := postOut) (k := 6) (cyc := 6)
    (fun u ans _ ⟨_, ⟨hu, _⟩, _, _⟩ _ => by
      subst hu
      have hpcU : (writeHash sPre ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 105) := by
        rw [writeHash_pc, hpcPre, BitVec.add_assoc]; rfl
      have hU12 : (writeHash sPre ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg, hPre_x12]
      exact symRun_reloc sgSymFrPost sgIndepFrPost hsubPost (writeHash sPre ans) hpcU (by
        simp [Result.obligs, sgSymFrPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hU12, ADDR_HOUT]; decide))
  refine hAll.conseq (m₂ := 23) (by omega) ?_
  rintro t frAns cost ⟨u, c1, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words sPre frAns
  rw [hPre_x12] at hw
  have hregsPost : RegsPreserved [.x7, .x3, .x23, .x24, .x25, .x17]
      (writeHash sPre frAns) (postOut (writeHash sPre frAns)) :=
    SymState.regsPreserved sgPresFrPost _ _
  have hmemPost : ∀ a, (postOut (writeHash sPre frAns)).getMem a = (writeHash sPre frAns).getMem a :=
    SymState.memEq_of_nil sgMemNilFrPost _ _
  have hF12 : (writeHash sPre frAns).getReg .x12 = 0x1200#64 := by rw [writeHash_getReg, hPre_x12]; rfl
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
  · simp only [postOut, SymState.toState_getReg, sgSymFrPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_ansNode]
  · simp only [postOut, SymState.toState_getReg, sgSymFrPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_ansNode]
  · simp only [postOut, SymState.toState_getReg, sgSymFrPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
    rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeHiBit_eq_and1]
  · rw [hregsPost .x4 (by decide), writeHash_getReg, hregsPre .x4 (by decide), hs26]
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
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = packHWotsBase l leaf curRoot →
      s.getReg .x21 = BitVec.ofNat 64 M_WOTS →
      HbufHWotsTail tree curRoot s →
      SimRun signImage s
        (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) fuel ctr)
        (160 * fuel)
        (fun t res cost =>
          cost.steps ≤ 160 * fuel ∧
          cost.cycles ≤ 410 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrL, vHt) =>
              ctrL < M_WOTS ∧
              t.pc = SG_PC_sign_hwots_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              RegsPreserved hwotsLoopClob s t ∧
              LowMemEq s t ∧
              (∀ ci < htL l, htVf vHt ci ≤ htW l - 1) ∧
              (∀ i : Fin 21, i.val < htL l →
                (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val)) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hwots_loop sgBlkHWotsPre := by
    simpa [sgBlkHWotsPre, SG_PC_sign_hwots_loop] using
      CodeAt.sub codeAt_signTop 137 8 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 147)) sgBlkHWotsChk :=
    CodeAt.sub codeAt_signTop 147 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 148)) sgBlkHWotsNext :=
    CodeAt.sub codeAt_signTop 148 2 (by rw [signTopCode_len]; decide)
  have hsubFail : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 150)) sgBlkHWotsFail :=
    CodeAt.sub codeAt_signTop 150 1 (by rw [signTopCode_len]; decide)
  have hecall_code : signTopCode[145]? = some 0x00000073#32 := rfl
  have hjal_dw_code : signTopCode[146]? = some 0x7e8000ef#32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx3 hx8 hx9 hx21 htail
    have hctr_lt : ctr < M_WOTS := by omega
    have hctr_u24 : ctr < 2 ^ 24 := lt_trans hctr_lt (by unfold M_WOTS; omega)
    -- 1. sgBlkHWotsPre (9 steps)
    have hstPre : Steps signImage s 8 8 _ := symRun_reloc sgSymHWotsPre sgIndepHWotsPre hsubPre s hpc trivial
    set s1 := sgSymHWotsPre.res.st.toState s
      (sgSymHWotsPre.res.pc.eval s + (SG_PC_sign_hwots_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHWotsPre s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) := by
      simp only [s1, SymState.toState_pc, sgSymHWotsPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hwots_loop 0x20#64
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := by
      intro a hne
      simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval,
        show (0x1000#64 : Word) = ADDR_HBUF by rfl, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
      rw [top_fetch_eq 145 _ hecall_code s1 hpc1, decode_ecall]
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
      (m₂ := 150 + 160 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 150 + 160 * fuel' ∧
        c.cycles ≤ 270 + 410 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrL, vHt) =>
            ctrL < M_WOTS ∧
            t.pc = SG_PC_sign_hwots_ok ∧
            t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            RegsPreserved hwotsLoopClob s t ∧
            LowMemEq s t ∧
            (∀ ci < htL l, htVf vHt ci ≤ htW l - 1) ∧
            (∀ i : Fin 21, i.val < htL l →
              (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val))
      (fun sHash wAns c1 ⟨cH, ⟨hsH, hcH⟩, _, _⟩ _ => by
      subst hsH
      have hpcH : (writeHash s1 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 146) := by
        rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
      have hwOut := writeHash_getMem_words s1 wAns
      rw [hs1_x12] at hwOut
      -- 2. jal ra, decode_wots_l (1 step) + decodeWotsL_sign_spec (kDw <= 140, cDw <= 260)
      have hfJalDw : fetch signImage (writeHash s1 wAns) = some (.base (.JAL .x1 0x7e8#21)) := by
        rw [top_fetch_eq 146 _ hjal_dw_code _ hpcH, decode_jal_dwl]
      have hstJalDw := Steps.of_jal_ra hfJalDw
      set s2 := ((writeHash s1 wAns).setReg .x1 ((writeHash s1 wAns).pc + 4#64)).setPC
        ((writeHash s1 wAns).pc + signExtend21 0x7e8#21)
      have hpc2 : s2.pc = SG_PC_decode_wots_l := by
        change (writeHash s1 wAns).pc + signExtend21 0x7e8#21 = _; rw [hpcH]; decide
      have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 147) := by
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
      have hs2_x3 : s2.getReg .x3 = BitVec.ofNat 64 l := by
        dsimp only [s2]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            writeHash_getReg, hregs1 .x3 (by decide), hx3]
      have hs2_m0 : s2.getMem ADDR_HOUT = wAns.extractLsb' 0 64 := by
        dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hwOut.1]
      have hs2_m1 : s2.getMem (ADDR_HOUT + 8#64) = wAns.extractLsb' 64 64 := by
        dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hwOut.2.1]
      obtain ⟨kDw, cDw, s3, hkDw, hcDw, hstDw, hpc3, hdec3, hregs3, hmem3⟩ :=
        decodeWotsL_sign_spec l hl wAns s2 hpc2 hs2_x3 hs2_m0 hs2_m1
      have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 147) := by
        rw [hpc3, hs2_ra]; decide
      -- 3. sgBlkHWotsChk (1 step)
      have hstChk : Steps signImage s3 1 1 _ := symRun_reloc sgSymHWotsChk sgIndepHWotsChk hsubChk s3 hpc3' trivial
      set s4 := sgSymHWotsChk.res.st.toState s3
        (sgSymHWotsChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 147) - 0x1000#64))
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
      have hStepDwChk : Steps signImage (writeHash s1 wAns) (1 + kDw + 1) (1 + cDw + 1) s4 :=
        Steps.of_eq ((hstJalDw.trans hstDw).trans hstChk) (by omega) (by omega)
      have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
        rw [hregs3 .x8 (by decide)]
        dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs1 .x8 (by decide), hx8]
      cases hdw : decodeWots l wAns with
      | some vHt =>
        rw [hdw] at hdec3
        rcases hdec3 with ⟨hs3_10, hdig3⟩
        have hpc4 : s4.pc = SG_PC_sign_hwots_ok := by
          simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hs3_10,
            show (1#64 != 0#64) = true by decide, ↓reduceIte]
          decide
        refine (SimRun.of_steps_val (some (ctr, vHt)) hStepDwChk).conseq
          (m₂ := 150 + 160 * fuel') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by dsimp; omega, by dsimp; omega, hctr_lt, hpc4, by rw [hregs4 .x8 (by simp), hs3_8],
          hregs_s_s4, hlow4, decodeWots_some_digit_lt hdw,
          fun i hi => by unfold MachineState.getByte; rw [hmem4]; exact hdig3 i hi⟩
      | none =>
        rw [hdw] at hdec3
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 148) := by
          simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hdec3,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 147)) 4#64
        -- 4. sgBlkHWotsNext (2 steps)
        have hstNext : Steps signImage s4 2 2 _ :=
          symRun_reloc sgSymHWotsNext sgIndepHWotsNext hsubNext s4 hpc4 trivial
        set s5 := sgSymHWotsNext.res.st.toState s4
          (sgSymHWotsNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 148) - 0x1000#64))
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
          have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 150) := by
            simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs4_8, hs4_21, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 148)) 8#64
          -- 5. sgBlkHWotsFail (1 step): jal x0, sign_fail
          have hstFailJ : Steps signImage s5 1 1 _ :=
            symRun_reloc sgSymHWotsFail sgIndepHWotsFail hsubFail s5 hpc5 trivial
          set s6 := sgSymHWotsFail.res.st.toState s5
            (sgSymHWotsFail.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 150) - 0x1000#64))
          have hpc6 : s6.pc = SG_PC_sign_fail := by
            simp only [s6, SymState.toState_pc, sgSymHWotsFail.res, E.eval]
            decide
          have hStepFail : Steps signImage (writeHash s1 wAns) (1 + kDw + 1 + 2 + 1) (1 + cDw + 1 + 2 + 1) s6 :=
            Steps.of_eq ((hStepDwChk.trans hstNext).trans hstFailJ) (by omega) (by omega)
          rw [searchLoop_zero]
          refine (SimRun.of_steps_val none hStepFail).conseq (m₂ := 150 + 160 * 0) (by omega) ?_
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
          have hStepNext : Steps signImage (writeHash s1 wAns) (1 + kDw + 1 + 2) (1 + cDw + 1 + 2) s5 :=
            Steps.of_eq (hStepDwChk.trans hstNext) (by omega) (by omega)
          have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
            (by rw [hregs_s_s5 .x3 (by decide), hx3])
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
          refine (SimRun.steps_then hStepNext hrec).conseq (m₂ := 150 + 160 * (fuel'' + 1)) (by omega) ?_
          rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
          refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
          cases res with
          | none => exact hmatch
          | some p =>
            rcases hmatch with ⟨hplt, hpc_t, ht8, hregs_t, hlow_t, hlt_t, hdig_t⟩
            exact ⟨hplt, hpc_t, ht8, hregs_s_s5.trans hregs_t (fun _ h => h) (fun _ h => h),
              hlow5.trans hlow_t, hlt_t, hdig_t⟩)).conseq
      (m₂ := 160 * (fuel' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-- Write the 3 little-endian bytes of `ctrL` to `LAYOUT_SIG + OFF_CTR_HT + 3*l + {0,1,2}` (`idx 181..190`). -/
private theorem writeCtrHt_steps (l ctrL : Nat) (ctrs : List (BitVec 24))
    (hl : l < D_LAYERS) (s : MachineState)
    (hpc : s.pc = SG_PC_sign_hwots_ok)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ctrL)
    (hx22 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hctr : CtrHtPrefixInv l ctrs s) :
    ∃ t : MachineState,
      Steps signImage s 10 10 t ∧
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 161) ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x0DA8, 0x0DC0)] s t ∧
      (∀ a : Word, a.toNat < 0xdae → t.getByte a = s.getByte a) ∧
      CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) t := by
  have hsubAddr : CodeAt signImage SG_PC_sign_hwots_ok sgBlkCtrAddr := by
    simpa [sgBlkCtrAddr, SG_PC_sign_hwots_ok] using
      CodeAt.sub codeAt_signTop 151 5 (by rw [signTopCode_len]; decide)
  have hsubSh1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 157)) sgBlkCtrSh1 :=
    CodeAt.sub codeAt_signTop 157 1 (by rw [signTopCode_len]; decide)
  have hsubSh2 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 159)) sgBlkCtrSh2 :=
    CodeAt.sub codeAt_signTop 159 1 (by rw [signTopCode_len]; decide)
  have hsb0_code : signTopCode[156]? = some 0x00828023#32 := rfl
  have hsb1_code : signTopCode[158]? = some 0x006280a3#32 := rfl
  have hsb2_code : signTopCode[160]? = some 0x00628123#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  -- 1. sgBlkCtrAddr (5 steps): x5 = 0xE50 + 3*l
  have hstAddr : Steps signImage s 5 5 _ := symRun_reloc sgSymCtrAddr sgIndepCtrAddr hsubAddr s hpc trivial
  set s1 := sgSymCtrAddr.res.st.toState s
    (sgSymCtrAddr.res.pc.eval s + (SG_PC_sign_hwots_ok - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved sgPresCtrAddr s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilCtrAddr s _
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 156) := by
    simp only [s1, SymState.toState_pc, sgSymCtrAddr.res, E.eval]
    exact bv_reloc_pc0 SG_PC_sign_hwots_ok 0x14#64
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
    simp only [s1, SymState.toState_getReg, sgSymCtrAddr.res, RegFile.get, E.eval, BinOp.eval,
      hx22, hsh1, bv_ofNat_shl, bv_ofNat_add]
    congr 1; simp [LAYOUT_SIG, OFF_CTR_HT]; omega
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 ctrL := by rw [hregs1 .x8 (by decide), hx8]
  -- Helper for address validity & MemEqOutside of byte writes in [0xE50, 0xE5F)
  have haddr_add : ∀ b < 3, BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) + BitVec.ofNat 64 b =
      BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b) := fun b _ => bv_ofNat_add _ _
  have hval_b : ∀ b < 3, accessValid (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) 1 = true :=
    fun b hb => accessValid_of_nat _ 1
      (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)]
          simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS, MEMORY_BYTES] at *; omega) (by omega)
  have hmeo_sb : ∀ (u : MachineState) (b : Nat) (hb : b < 3) (v : BitVec 8),
      MemEqOutside [(0x0DA8, 0x0DC0)] u (u.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) v) := by
    intro u b hb v
    apply setByte_memEqOutside
    intro addr haddr heq
    have h1 := haddr (0x0DA8, 0x0DC0) (by simp)
    rw [heq, alignToDword_toNat,
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)] at h1
    simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hl h1; omega
  -- 2. sb x8, 0(x5) (1 step)
  have hfsb0 : fetch signImage s1 = some (.base (.SB .x5 .x8 0#12)) := by
    rw [top_fetch_eq 156 _ hsb0_code s1 hpc1, decode_sb_c0]
  have ha0 : s1.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0) := by
    rw [hs1_5]; simp [signExtend12]
  have hstSb0 := Steps.of_sb hfsb0 (by rw [ha0]; exact hval_b 0 (by decide))
  set s2 := (s1.setByte (s1.getReg .x5 + signExtend12 0#12) ((s1.getReg .x8).truncate 8)).setPC (s1.pc + 4#64)
  have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 157) := by
    change s1.pc + 4#64 = _; rw [hpc1, BitVec.add_assoc]; rfl
  have hs2_reg : RegsPreserved [] s1 s2 :=
    (setByte_regsPreserved [] s1 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 3. sgBlkCtrSh1 (1 step): x6 = x8 >>> 8
  have hstSh1 : Steps signImage s2 1 1 _ := symRun_reloc sgSymCtrSh1 sgIndepCtrSh1 hsubSh1 s2 hpc2 trivial
  set s3 := sgSymCtrSh1.res.st.toState s2
    (sgSymCtrSh1.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 157) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved sgPresCtrSh1 s2 _
  have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil sgMemNilCtrSh1 s2 _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 158) := by
    simp only [s3, SymState.toState_pc, sgSymCtrSh1.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 157)) 4#64
  have hs3_5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
    rw [hregs3 .x5 (by decide), hs2_reg .x5 (by simp), hs1_5]
  have hs3_6 : s3.getReg .x6 = BitVec.ofNat 64 ctrL >>> 8 := by
    simp only [s3, SymState.toState_getReg, sgSymCtrSh1.res, RegFile.get, E.eval, BinOp.eval, hsh8,
      hs2_reg .x8 (by simp), hs1_8]
  -- 4. sb x6, 1(x5) (1 step)
  have hfsb1 : fetch signImage s3 = some (.base (.SB .x5 .x6 1#12)) := by
    rw [top_fetch_eq 158 _ hsb1_code s3 hpc3, decode_sb_c1]
  have ha1 : s3.getReg .x5 + signExtend12 1#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1) := by
    rw [hs3_5, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, haddr_add 1 (by decide)]
  have hstSb1 := Steps.of_sb hfsb1 (by rw [ha1]; exact hval_b 1 (by decide))
  set s4 := (s3.setByte (s3.getReg .x5 + signExtend12 1#12) ((s3.getReg .x6).truncate 8)).setPC (s3.pc + 4#64)
  have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 159) := by
    change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
  have hs4_reg : RegsPreserved [] s3 s4 :=
    (setByte_regsPreserved [] s3 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  -- 5. sgBlkCtrSh2 (1 step): x6 = x8 >>> 16
  have hstSh2 : Steps signImage s4 1 1 _ := symRun_reloc sgSymCtrSh2 sgIndepCtrSh2 hsubSh2 s4 hpc4 trivial
  set s5 := sgSymCtrSh2.res.st.toState s4
    (sgSymCtrSh2.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
  have hregs5 : RegsPreserved [.x6] s4 s5 := SymState.regsPreserved sgPresCtrSh2 s4 _
  have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilCtrSh2 s4 _
  have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 160) := by
    simp only [s5, SymState.toState_pc, sgSymCtrSh2.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 159)) 4#64
  have hs5_5 : s5.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
    rw [hregs5 .x5 (by decide), hs4_reg .x5 (by simp), hs3_5]
  have hs5_6 : s5.getReg .x6 = BitVec.ofNat 64 ctrL >>> 16 := by
    simp only [s5, SymState.toState_getReg, sgSymCtrSh2.res, RegFile.get, E.eval, BinOp.eval, hsh16,
      hs4_reg .x8 (by simp), hregs3 .x8 (by decide), hs2_reg .x8 (by simp), hs1_8]
  -- 6. sb x6, 2(x5) (1 step)
  have hfsb2 : fetch signImage s5 = some (.base (.SB .x5 .x6 2#12)) := by
    rw [top_fetch_eq 160 _ hsb2_code s5 hpc5, decode_sb_c2]
  have ha2 : s5.getReg .x5 + signExtend12 2#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2) := by
    rw [hs5_5, show signExtend12 2#12 = BitVec.ofNat 64 2 by decide, haddr_add 2 (by decide)]
  have hstSb2 := Steps.of_sb hfsb2 (by rw [ha2]; exact hval_b 2 (by decide))
  set t := (s5.setByte (s5.getReg .x5 + signExtend12 2#12) ((s5.getReg .x6).truncate 8)).setPC (s5.pc + 4#64)
  have hpct : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 161) := by
    change s5.pc + 4#64 = _; rw [hpc5, BitVec.add_assoc]; rfl
  have hregs_all : RegsPreserved [.x5, .x6] s t := by
    have r6 : RegsPreserved [] s5 t :=
      (setByte_regsPreserved [] s5 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have h02 : RegsPreserved [.x5, .x6] s s2 := hregs1.trans hs2_reg (fun _ h => h) (by simp)
    have h03 : RegsPreserved [.x5, .x6] s s3 := h02.trans hregs3 (fun _ h => h) (by decide)
    have h04 : RegsPreserved [.x5, .x6] s s4 := h03.trans hs4_reg (fun _ h => h) (by simp)
    have h05 : RegsPreserved [.x5, .x6] s s5 := h04.trans hregs5 (fun _ h => h) (by decide)
    exact h05.trans r6 (fun _ h => h) (by simp)
  have hmem_all : MemEqOutside [(0x0DA8, 0x0DC0)] s t := by
    have m2 : MemEqOutside [(0x0DA8, 0x0DC0)] s1 s2 := fun a ha => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, ha0]; exact hmeo_sb s1 0 (by decide) _ a ha
    have m4 : MemEqOutside [(0x0DA8, 0x0DC0)] s3 s4 := fun a ha => by
      dsimp only [s4]; rw [MachineState.getMem_setPC, ha1]; exact hmeo_sb s3 1 (by decide) _ a ha
    have m6 : MemEqOutside [(0x0DA8, 0x0DC0)] s5 t := fun a ha => by
      dsimp only [t]; rw [MachineState.getMem_setPC, ha2]; exact hmeo_sb s5 2 (by decide) _ a ha
    exact ((((MemEqOutside.trans (fun a _ => hmem1 a) m2).trans (fun a _ => hmem3 a)).trans m4).trans
      (fun a _ => hmem5 a)).trans m6
  have hbytes_lo : ∀ a : Word, a.toNat < 0xdae → t.getByte a = s.getByte a := by
    intro a ha
    have hne_b : ∀ b < 3, a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b) := fun b hb heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)] at h1
      simp [LAYOUT_SIG, OFF_CTR_HT] at h1; omega
    have gt5 : t.getByte a = s5.getByte a := by
      dsimp only [t]; unfold MachineState.getByte; rw [MachineState.getMem_setPC, ha2]
      exact getByte_setByte_ne s5 _ a _ (hne_b 2 (by decide))
    have g54 : s5.getByte a = s4.getByte a := by unfold MachineState.getByte; rw [hmem5]
    have g43 : s4.getByte a = s3.getByte a := by
      dsimp only [s4]; unfold MachineState.getByte; rw [MachineState.getMem_setPC, ha1]
      exact getByte_setByte_ne s3 _ a _ (hne_b 1 (by decide))
    have g32 : s3.getByte a = s2.getByte a := by unfold MachineState.getByte; rw [hmem3]
    have g21 : s2.getByte a = s1.getByte a := by
      dsimp only [s2]; unfold MachineState.getByte; rw [MachineState.getMem_setPC, ha0]
      exact getByte_setByte_ne s1 _ a _ (hne_b 0 (by decide))
    have g10 : s1.getByte a = s.getByte a := by unfold MachineState.getByte; rw [hmem1]
    rw [gt5, g54, g43, g32, g21, g10]
  have hne_addr : ∀ {l1 l2 b1 b2 : Nat}, l1 < D_LAYERS → l2 < D_LAYERS → b1 < 3 → b2 < 3 →
      (l1 ≠ l2 ∨ b1 ≠ b2) →
      BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l1 + b1) ≠
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l2 + b2) := by
    intro l1 l2 b1 b2 hl1 hl2 hb1 hb2 hne heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at *; omega)] at h1
    omega
  refine ⟨t, Steps.of_eq (((((hstAddr.trans hstSb0).trans hstSh1).trans hstSb1).trans hstSh2).trans hstSb2) rfl rfl,
    hpct, hregs_all, hmem_all, hbytes_lo, ⟨by simp [hctr.hlen], ?_⟩⟩
  intro l' hl' b hb
  have hs2_eq : ∀ a, s2.getMem a =
      (s1.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) ((BitVec.ofNat 64 ctrL).truncate 8)).getMem a := fun a => by
    dsimp only [s2]; rw [MachineState.getMem_setPC, ha0, hs1_8]
  have hs4_eq : ∀ a, s4.getMem a =
      ((s1.setByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) ((BitVec.ofNat 64 ctrL).truncate 8)).setByte
        (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) ((BitVec.ofNat 64 ctrL >>> 8).truncate 8)).getMem a := fun a => by
    dsimp only [s4]; rw [MachineState.getMem_setPC, ha1, hs3_6]
    exact getMem_setByte_congr (fun x => (hmem3 x).trans (hs2_eq x)) _ _ a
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

private def HT_ITER_STEPS  : Nat := 1620000000
private def HT_ITER_CYCLES : Nat := 4220000000

private theorem ht_bt_step_bound {hl rem' : Nat} (hhl : hl = 8 ∨ hl = 9) :
    18 + (46 + subtreeMaxSteps false hl) + (9 + HT_ITER_STEPS * rem') ≤
      18 + 14560000 + HT_ITER_STEPS * rem' := by
  rcases hhl with rfl | rfl <;>
    (simp only [subtreeMaxSteps, leafMaxSteps, Bool.false_eq_true, ↓reduceIte]; omega)

private theorem ht_bt_cost_steps {hl rem' cBs cTs : Nat} (hhl : hl = 8 ∨ hl = 9)
    (hB : cBs ≤ 18 + (46 + subtreeMaxSteps false hl)) (hT : cTs ≤ 9 + HT_ITER_STEPS * rem') :
    cBs + cTs ≤ 18 + 14560000 + HT_ITER_STEPS * rem' := by
  rcases hhl with rfl | rfl <;>
    (simp only [subtreeMaxSteps, leafMaxSteps, Bool.false_eq_true, ↓reduceIte] at hB; omega)

private theorem ht_bt_cost_cycles {hl rem' cBc cTc : Nat} (hhl : hl = 8 ∨ hl = 9)
    (hB : cBc ≤ 18 + (46 + subtreeMaxCycles false hl)) (hT : cTc ≤ 9 + HT_ITER_CYCLES * rem') :
    cBc + cTc ≤ 18 + 110000000 + HT_ITER_CYCLES * rem' := by
  rcases hhl with rfl | rfl
  · have hsub : subtreeMaxCycles false 8 = 54847750 := rfl
    rw [hsub] at hB; omega
  · have hsub : subtreeMaxCycles false 9 = 109695750 := rfl
    rw [hsub] at hB; omega

private theorem ht_iter_step_bound {kH rem' : Nat} (hkH : kH ≤ 1) :
    3 + kH + 22 + 160 * M_WOTS + (18 + 14560000 + HT_ITER_STEPS * rem') ≤
      HT_ITER_STEPS * (rem' + 1) := by
  simp only [HT_ITER_STEPS, M_WOTS]; omega

private theorem ht_iter_cost_steps {kH rem' cWs c2s : Nat} (hkH : kH ≤ 1)
    (hW : cWs ≤ 160 * M_WOTS) (h2 : c2s ≤ 18 + 14560000 + HT_ITER_STEPS * rem') :
    3 + kH + 22 + cWs + c2s ≤ HT_ITER_STEPS * (rem' + 1) := by
  simp only [HT_ITER_STEPS, M_WOTS] at hW h2 ⊢; omega

private theorem ht_iter_cost_cycles {kH rem' cWc c2c : Nat} (hkH : kH ≤ 1)
    (hW : cWc ≤ 410 * M_WOTS) (h2 : c2c ≤ 18 + 110000000 + HT_ITER_CYCLES * rem') :
    3 + kH + 22 + cWc + c2c ≤ HT_ITER_CYCLES * (rem' + 1) := by
  simp only [HT_ITER_CYCLES, M_WOTS] at hW h2 ⊢; omega

private theorem signHt_loop (skSeed r : BitVec 128) (ctrFts : Nat) :
    ∀ (rem l remPos : Nat) (curRoot : Node) (sigNodes : List Node) (ctrs : List (BitVec 24))
      (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 43 →
      s.pc = SG_PC_sign_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      s.getReg .x17 = BitVec.ofNat 64 (htSigBase l) →
      SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s →
      CtrHtPrefixInv l ctrs s →
      SimRun signImage s (signHtLoop skSeed rem remPos curRoot sigNodes ctrs) (HT_ITER_STEPS * rem)
        (fun t res cost =>
          cost.steps ≤ HT_ITER_STEPS * rem ∧
          cost.cycles ≤ HT_ITER_CYCLES * rem ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (allNodes, ctrsHt) =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 174) ∧
              SigPrefixInv skSeed r ctrFts TOTAL_NODES allNodes t ∧
              ctrsHt.length = D_LAYERS ∧
              (∀ l : Fin D_LAYERS, ∀ b < 3,
                t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
                  (ctrsHt.getD l.val 0).extractLsb' (8 * b) 8)) := by
  have hsubH0 : CodeAt signImage SG_PC_sign_ht_loop sgBlkHtH0 := by
    simpa [sgBlkHtH0, SG_PC_sign_ht_loop] using
      CodeAt.sub codeAt_signTop 111 3 (by rw [signTopCode_len]; decide)
  have hsubH1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 114)) sgBlkHtH1 :=
    CodeAt.sub codeAt_signTop 114 1 (by rw [signTopCode_len]; decide)
  have hsubSetup : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 115)) sgBlkHtSetup :=
    CodeAt.sub codeAt_signTop 115 22 (by rw [signTopCode_len]; decide)
  have hsubCP : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 161)) sgBlkHtCallP :=
    CodeAt.sub codeAt_signTop 161 3 (by rw [signTopCode_len]; decide)
  have hsubBtDisp : CodeAt signImage SG_PC_ht_bt_l sgBlkHtBtDisp := by
    simpa [sgBlkHtBtDisp] using CodeAt.sub codeAt_htBtL 0 2 (by rw [htBtLCode_len]; decide)
  have hsubBt21 : CodeAt signImage (SG_PC_ht_bt_l + BitVec.ofNat 64 (4 * 2)) sgBlkHtBt21 :=
    CodeAt.sub codeAt_htBtL 2 2 (by rw [htBtLCode_len])
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 165)) sgBlkHtPost :=
    CodeAt.sub codeAt_signTop 165 9 (by rw [signTopCode_len]; decide)
  have hjal_bt_code : signTopCode[164]? = some 0x03d000ef#32 := rfl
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
    -- 1. Set x19 = hl (3 or 4 steps)
    have hstH0 : Steps signImage s 3 3 _ := symRun_reloc sgSymHtH0 sgIndepHtH0 hsubH0 s hpc trivial
    set s1 := sgSymHtH0.res.st.toState s (sgSymHtH0.res.pc.eval s + (SG_PC_sign_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x19] s s1 := SymState.regsPreserved sgPresHtH0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilHtH0 s _
    have hslt3 : BitVec.slt (BitVec.ofNat 64 l) 3#64 = decide (l < 3) := by
      rw [show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
      exact bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
    have hStepH : ∃ (kH : Nat) (s2 : MachineState),
        kH ≤ 1 ∧ Steps signImage s1 kH kH s2 ∧
        s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 115) ∧
        s2.getReg .x19 = BitVec.ofNat 64 hl ∧
        RegsPreserved [.x5, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hl3 : l < 3
      · have hhl9 : hl = 9 := by simp [hl, htHeight, hl3]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 114) := by
          simp only [s1, SymState.toState_pc, sgSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt3, hl3,
            decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_ht_loop 0xc#64
        have hstH1 : Steps signImage s1 1 1 _ := symRun_reloc sgSymHtH1 sgIndepHtH1 hsubH1 s1 hpc1 trivial
        set s2 := sgSymHtH1.res.st.toState s1
          (sgSymHtH1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 114) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstH1, ?_, ?_,
          hregs1.trans (SymState.regsPreserved sgPresHtH1 s1 _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil sgMemNilHtH1 s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, sgSymHtH1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 114)) 4#64
        · simp [s2, sgSymHtH1.res, RegFile.get, E.eval, hhl9]
      · have hhl8 : hl = 8 := by simp [hl, htHeight, hl3]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 115) := by
          simp only [s1, SymState.toState_pc, sgSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt3, hl3,
            decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_ht_loop 0x10#64
        exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [s1, sgSymHtH0.res, RegFile.get, E.eval, hhl8],
          hregs1, hmem1⟩
    obtain ⟨kH, s2, hkH, hstH1, hpc2, hs2_19, hregs2, hmem2⟩ := hStepH
    -- 2. sgBlkHtSetup (23 steps): leaf, tree, HBUF[8..64), x9=hdr0_base, x8=0, x21=M_WOTS
    have hstSetup : Steps signImage s2 22 22 _ :=
      symRun_reloc sgSymHtSetup sgIndepHtSetup hsubSetup s2 hpc2 trivial
    set s3 := sgSymHtSetup.res.st.toState s2
      (sgSymHtSetup.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 115) - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x20, .x21] s2 s3 :=
      SymState.regsPreserved sgPresHtSetup s2 _
    have hpc3 : s3.pc = SG_PC_sign_hwots_loop := by
      simp only [s3, SymState.toState_pc, sgSymHtSetup.res, E.eval]
      decide
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hleaf_lt : leaf < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
    have hleaf_4096 : leaf < 4096 := by rcases hhl_rng with h | h <;> (rw [h] at hleaf_lt; omega)
    have hs2_22 : s2.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs2 .x3 (by decide), hs22]
    have hs2_23 : s2.getReg .x23 = nodeLo0 curRoot := by rw [hregs2 .x23 (by decide), hs23]
    have hs2_24 : s2.getReg .x24 = nodeLo1 curRoot := by rw [hregs2 .x24 (by decide), hs24]
    have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) := by rw [hregs2 .x25 (by decide), hs25]
    have hs2_26 : s2.getReg .x4 = BitVec.ofNat 64 remPos := by rw [hregs2 .x4 (by decide), hs26]
    have hs3_3 : s3.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs3 .x3 (by decide), hs2_22]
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
    have hSetupSteps : Steps signImage s (3 + kH + 22) (3 + kH + 22) s3 :=
      Steps.of_eq ((hstH0.trans hstH1).trans hstSetup) (by omega) (by omega)
    -- 3. Run inner searchLoop (signHWots_loop)
    have hHwRun := SimRun.steps_then hSetupSteps
      (signHWots_loop l tree leaf curRoot hllt hleaf_4096 M_WOTS 0 s3
        (by unfold M_WOTS; omega) (Nat.zero_add M_WOTS) hpc3 hs3_3 hs3_8 hs3_9 hs3_21 htail3)
    rw [signHtLoop_succ skSeed rem' remPos curRoot sigNodes ctrs l hl leaf tree hl_eq rfl rfl rfl]
    refine (SimRun.bind hHwRun
      (m₂ := 18 + 14560000 + HT_ITER_STEPS * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List (BitVec 24))) (c : ExecCost) =>
        c.steps ≤ 18 + 14560000 + HT_ITER_STEPS * rem' ∧
        c.cycles ≤ 18 + 110000000 + HT_ITER_CYCLES * rem' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (allNodes, ctrsHt) =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 174) ∧
            SigPrefixInv skSeed r ctrFts TOTAL_NODES allNodes t ∧
            ctrsHt.length = D_LAYERS ∧
            (∀ l : Fin D_LAYERS, ∀ b < 3,
              t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
                (ctrsHt.getD l.val 0).extractLsb' (8 * b) 8))
      (fun s4 found cHw ⟨cW, ⟨hstW, hcyW, hmatch4⟩, _, _⟩ _ => by
      cases found with
      | none =>
        refine (SimRun.of_steps_val none (Steps.refl s4)).conseq (m₂ := 18 + 14560000 + HT_ITER_STEPS * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨by dsimp; omega, by dsimp; omega, hmatch4⟩
      | some fp =>
        rcases fp with ⟨ctrL, vHt⟩
        rcases hmatch4 with ⟨hctrL_lt, hpc4, hs4_8, hregs4, hlow4, hlt4, hdig4⟩
        have hs4_sp : s4.getReg .x2 = SP_INIT := by
          rw [hregs4 .x2 (by decide), hregs_s_s3 .x2 (by decide), hsp]
        have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 tree := by
          rw [hregs4 .x18 (by decide), hs3_18]
        have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 hl := by
          rw [hregs4 .x19 (by decide), hregs3 .x19 (by decide), hs2_19]
        have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 leaf := by
          rw [hregs4 .x20 (by decide), hs3_20]
        have hs4_22 : s4.getReg .x3 = BitVec.ofNat 64 l := by
          rw [hregs4 .x3 (by decide), hregs_s_s3 .x3 (by decide), hs22]
        have hs4_27 : s4.getReg .x17 = BitVec.ofNat 64 (htSigBase l) := by
          rw [hregs4 .x17 (by decide), hregs_s_s3 .x17 (by decide), hs27]
        have hlow_s_s4 : LowMemEq s s4 := hlow3.trans hlow4
        have hsig4 : SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s4 :=
          hsig.of_lowMemEq hlow_s_s4 (by have := htSigBase_bound l hllt; omega)
        have hctr4 : CtrHtPrefixInv l ctrs s4 := hctr.of_lowMemEq hlow_s_s4 (by omega)
        -- 4. Write 3-byte ctrL (10 steps)
        obtain ⟨s5, hstCtr, hpc5, hregs5, hmem5, hbytes5, hctr5⟩ :=
          writeCtrHt_steps l ctrL ctrs hllt s4 hpc4 hs4_8 hs4_22 hctr4
        -- 5. sgBlkHtCallP (3 steps) + jal ra, ht_bt_l (1 step) + sgBlkHtBtDisp (2 steps)
        have hstCP : Steps signImage s5 3 3 _ :=
          symRun_reloc sgSymHtCallP sgIndepHtCallP hsubCP s5 hpc5 trivial
        set s6 := sgSymHtCallP.res.st.toState s5
          (sgSymHtCallP.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 161) - 0x1000#64))
        have hregs6 : RegsPreserved [.x8, .x9, .x21] s5 s6 := SymState.regsPreserved sgPresHtCallP s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilHtCallP s5 _
        have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 164) := by
          simp only [s6, SymState.toState_pc, sgSymHtCallP.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 161)) 0xc#64
        have hfJalBt : fetch signImage s6 = some (.base (.JAL .x1 0x83c#21)) := by
          rw [top_fetch_eq 164 _ hjal_bt_code s6 hpc6, decode_jal_btl]
        have hstJalBt := Steps.of_jal_ra hfJalBt
        set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x83c#21)
        have hpc6a : s6a.pc = SG_PC_ht_bt_l := by
          change s6.pc + signExtend21 0x83c#21 = _; rw [hpc6]; decide
        have hs6a_ra : s6a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 165) := by
          dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
        have hs6a_8 : s6a.getReg .x8 = 0#64 := by
          dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymHtCallP.res, RegFile.get, E.eval]
        have hs6a_9 : s6a.getReg .x9 = BitVec.ofNat 64 l := by
          dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymHtCallP.res, RegFile.get, E.eval, hregs5 .x3 (by decide), hs4_22]
        have hs6a_21 : s6a.getReg .x21 = BitVec.ofNat 64 (htSigBase l) := by
          dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp [s6, sgSymHtCallP.res, RegFile.get, E.eval, hregs5 .x17 (by decide), hs4_27]
        have hstDisp : Steps signImage s6a 2 2 _ :=
          symRun_reloc sgSymHtBtDisp sgIndepHtBtDisp hsubBtDisp s6a hpc6a trivial
        set s6b := sgSymHtBtDisp.res.st.toState s6a
          (sgSymHtBtDisp.res.pc.eval s6a + (SG_PC_ht_bt_l - 0x1000#64))
        have hregs6b : RegsPreserved [.x5] s6a s6b := SymState.regsPreserved sgPresHtBtDisp s6a _
        have hmem6b : ∀ a, s6b.getMem a = s6a.getMem a := SymState.memEq_of_nil sgMemNilHtBtDisp s6a _
        have hregs_s4_s6b : RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s4 s6b := by
          have h46 : RegsPreserved [.x5, .x6, .x8, .x9, .x21] s4 s6 :=
            hregs5.trans hregs6 (by decide) (by decide)
          have h66a : RegsPreserved [.x1] s6 s6a :=
            (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have h46a : RegsPreserved [.x1, .x5, .x6, .x8, .x9, .x21] s4 s6a :=
            h46.trans h66a (by decide) (by decide)
          exact h46a.trans hregs6b (fun _ h => h) (by decide)
        have hmem_s4_s6b : MemEqOutside [(0x0DA8, 0x0DC0)] s4 s6b := fun a ha => by
          rw [hmem6b a]; dsimp only [s6a]
          rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a, hmem5 a ha]
        have hsig6b : SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s6b :=
          hsig4.of_bytesBelowDAE
            (fun a ha => by
              unfold MachineState.getByte; rw [hmem6b]; dsimp only [s6a]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
              exact hbytes5 a ha)
            (by have := htSigBase_bound l hllt; omega)
        have hctr6b : CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s6b :=
          ⟨hctr5.hlen, fun l' hl' b hb => by
            unfold MachineState.getByte; rw [hmem6b]; dsimp only [s6a]
            rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
            exact hctr5.hbytes l' hl' b hb⟩
        have hult2 : BitVec.ult (BitVec.ofNat 64 l) 2#64 = decide (l < 2) := by
          rw [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold D_LAYERS at hllt; omega)]
          rfl
        have hPrepDisp : Steps signImage s4 16 16 s6b :=
          Steps.of_eq (((hstCtr.trans hstCP).trans hstJalBt).trans hstDisp) rfl rfl
        have hdig_s6b : ∀ ci < leafL false l,
            (s6b.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := by
          intro ci hci
          simp only [leafL, Bool.false_eq_true, ↓reduceIte] at hci
          have h21 : ci < 21 := by unfold htL at hci; split_ifs at hci <;> omega
          have hgb : s6b.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
              s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
            refine hmem_s4_s6b.getByte (fun rng hrng => by simp at hrng; subst hrng; decide) _ ?_
            intro rng hrng; simp at hrng; subst hrng; right
            rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_small (by omega)]
            omega
          rw [hgb, hdig4 ⟨ci, h21⟩ hci]
          simp [htVf, h21]
        have hvf_ok : ∀ ci < leafL false l, htVf vHt ci ≤ leafMaxStep false l := by
          intro ci hci
          simp only [leafL, leafMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
          exact hlt4 ci hci
        -- 6. Dispatch to build_tree21 (l < 2) or build_tree (l >= 2) and unify into hBtRun
        have hBtRun : SimRun signImage s4
            (treehashM false skSeed l tree (some leaf) (some (htVf vHt)) hl 0)
            (18 + (46 + subtreeMaxSteps false hl))
            (fun s8 resBt cBt =>
              s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 165) ∧
              s8.getReg .x2 = SP_INIT ∧
              s8.getReg .x3 = BitVec.ofNat 64 l ∧
              s8.getReg .x14 = nodeLo0 resBt.1 ∧
              s8.getReg .x15 = nodeLo1 resBt.1 ∧
              s8.getReg .x16 = BitVec.ofNat 64 (nodeHiBit resBt.1) ∧
              s8.getReg .x17 = BitVec.ofNat 64 (htSigBase l + if l < 2 then 1 else 0) ∧
              s8.getReg .x18 = BitVec.ofNat 64 tree ∧
              s8.getReg .x19 = BitVec.ofNat 64 hl ∧
              SigPrefixInv skSeed r ctrFts (htSigBase (l + 1)) (sigNodes ++ resBt.2.2 ++ resBt.2.1) s8 ∧
              CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s8 ∧
              cBt.steps ≤ 18 + (46 + subtreeMaxSteps false hl) ∧
              cBt.cycles ≤ 18 + (46 + subtreeMaxCycles false hl)) := by
          by_cases hl2 : l < 2
          · have hpc6b : s6b.pc = SG_PC_ht_bt_l + BitVec.ofNat 64 (4 * 2) := by
              simp only [s6b, SymState.toState_pc, sgSymHtBtDisp.res, E.eval, CmpOp.eval, hs6a_9,
                hult2, hl2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc0 SG_PC_ht_bt_l 8#64
            have hstBt21 : Steps signImage s6b 2 2 _ :=
              symRun_reloc sgSymHtBt21 sgIndepHtBt21 hsubBt21 s6b hpc6b trivial
            set s7 := sgSymHtBt21.res.st.toState s6b
              (sgSymHtBt21.res.pc.eval s6b + (SG_PC_ht_bt_l + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
            have hregs7 : RegsPreserved [.x17] s6b s7 := SymState.regsPreserved sgPresHtBt21 s6b _
            have hmem7 : ∀ a, s7.getMem a = s6b.getMem a := SymState.memEq_of_nil sgMemNilHtBt21 s6b _
            have hpc7 : s7.pc = SG_PC_bt21_vbase + BitVec.ofNat 64 (4 * 7) := by
              simp only [s7, SymState.toState_pc, sgSymHtBt21.res, E.eval]
              decide
            have hs7_ra : s7.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 165) := by
              rw [hregs7 .x1 (by decide), hregs6b .x1 (by decide), hs6a_ra]
            have hs7_17 : s7.getReg .x17 = BitVec.ofNat 64 (htSigBase l + 1) := by
              have hs6b_17 : s6b.getReg .x17 = BitVec.ofNat 64 (htSigBase l) := by
                rw [hregs_s4_s6b .x17 (by decide), hs4_27]
              simp only [s7, SymState.toState_getReg, sgSymHtBt21.res, RegFile.get, E.eval, BinOp.eval,
                hs6b_17, bv_ofNat_add]
            have hsig7 : SigPrefixInv skSeed r ctrFts (htSigBase l) sigNodes s7 :=
              hsig6b.of_lowMemEq (fun a _ => hmem7 a) (by have := htSigBase_bound l hllt; omega)
            have hctr7 : CtrHtPrefixInv (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s7 :=
              hctr6b.of_lowMemEq (fun a _ => hmem7 a) (by omega)
            have hbt := buildTree_spec buildTreeLayout_sign21 false skSeed l tree hl (htSigBase l)
              (some leaf) (some (htVf vHt)) codeAt_writeSigNode_sign21
              (by intro _; simp [hl2])
              (by unfold D_LAYERS at hllt; omega) (by omega) s7 hpc7
              (by rw [hregs7 .x2 (by decide), hregs_s4_s6b .x2 (by decide), hs4_sp]; exact sp_init_lo)
              (by rw [hregs7 .x2 (by decide), hregs_s4_s6b .x2 (by decide), hs4_sp]; exact sp_init_hi)
              (by rw [hregs7 .x2 (by decide), hregs_s4_s6b .x2 (by decide), hs4_sp]; exact sp_init_al)
              (by rw [hregs7 .x8 (by decide), hregs6b .x8 (by decide), hs6a_8]; rfl)
              (by rw [hregs7 .x9 (by decide), hregs6b .x9 (by decide), hs6a_9])
              (by rw [hregs7 .x18 (by decide), hregs_s4_s6b .x18 (by decide), hs4_18])
              (by rw [hregs7 .x19 (by decide), hregs_s4_s6b .x19 (by decide), hs4_19])
              (by rw [hregs7 .x21 (by decide), hregs6b .x21 (by decide), hs6a_21])
              hsig7.hsk0 hsig7.hsk1
              ⟨hleaf_lt,
               by rw [hregs7 .x20 (by decide), hregs_s4_s6b .x20 (by decide), hs4_20],
               hvf_ok,
               fun ci hci => by
                 have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
                     s6b.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
                   unfold MachineState.getByte; rw [hmem7]
                 rw [hgb]; exact hdig_s6b ci hci,
               by simpa [leafL] using htSigBase_bound l hllt,
               fun idx hlo hhi => hsig7.hzero idx hlo (lt_of_lt_of_le hhi (by simpa [leafL] using htSigBase_bound l hllt))⟩
            refine (SimRun.steps_then (Steps.of_eq (hPrepDisp.trans hstBt21) rfl rfl) hbt).conseq le_rfl ?_
            rintro s8 resBt cBt ⟨cB, ⟨hpc8, hs8_14, hs8_15, hs8_16, hregs8,
              ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, _⟩, hcyB⟩, hstB, rfl⟩ _
            refine ⟨by rw [hpc8, hs7_ra]; decide,
              by rw [hregs8 .x2 (by decide), hregs7 .x2 (by decide), hregs_s4_s6b .x2 (by decide), hs4_sp],
              by rw [hregs8 .x3 (by decide), hregs7 .x3 (by decide), hregs_s4_s6b .x3 (by decide), hs4_22],
              hs8_14, hs8_15, hs8_16,
              by simp only [hl2, ↓reduceIte]; rw [hregs8 .x17 (by decide), hs7_17],
              by rw [hregs8 .x18 (by decide), hregs7 .x18 (by decide), hregs_s4_s6b .x18 (by decide), hs4_18],
              by rw [hregs8 .x19 (by decide), hregs7 .x19 (by decide), hregs_s4_s6b .x19 (by decide), hs4_19],
              by rw [← htSigBase_step l hllt]
                 exact hsig7.after_buildTree (by simpa [leafL] using htSigBase_bound l hllt)
                   hlenS hlenA hsaved8 hauth8 hsr8,
              hctr7.of_sigRegionPreserved hsr8 (by simpa [leafL] using htSigBase_bound l hllt) (by omega),
              by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩
          · have hpc6b : s6b.pc = SG_PC_bt_vbase + BitVec.ofNat 64 (4 * 7) := by
              simp only [s6b, SymState.toState_pc, sgSymHtBtDisp.res, E.eval, CmpOp.eval, hs6a_9,
                hult2, hl2, decide_false, Bool.not_false, ↓reduceIte]
              decide
            have hs6b_ra : s6b.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 165) := by
              rw [hregs6b .x1 (by decide), hs6a_ra]
            have hbt := buildTree_spec buildTreeLayout_sign false skSeed l tree hl (htSigBase l)
              (some leaf) (some (htVf vHt)) codeAt_writeSigNode_sign
              (by intro _; simp [hl2])
              (by unfold D_LAYERS at hllt; omega) (by omega) s6b hpc6b
              (by rw [hregs_s4_s6b .x2 (by decide), hs4_sp]; exact sp_init_lo)
              (by rw [hregs_s4_s6b .x2 (by decide), hs4_sp]; exact sp_init_hi)
              (by rw [hregs_s4_s6b .x2 (by decide), hs4_sp]; exact sp_init_al)
              (by rw [hregs6b .x8 (by decide), hs6a_8]; rfl)
              (by rw [hregs6b .x9 (by decide), hs6a_9])
              (by rw [hregs_s4_s6b .x18 (by decide), hs4_18])
              (by rw [hregs_s4_s6b .x19 (by decide), hs4_19])
              (by rw [hregs6b .x21 (by decide), hs6a_21])
              hsig6b.hsk0 hsig6b.hsk1
              ⟨hleaf_lt,
               by rw [hregs_s4_s6b .x20 (by decide), hs4_20],
               hvf_ok,
               hdig_s6b,
               by simpa [leafL] using htSigBase_bound l hllt,
               fun idx hlo hhi => hsig6b.hzero idx hlo (lt_of_lt_of_le hhi (by simpa [leafL] using htSigBase_bound l hllt))⟩
            refine (SimRun.steps_then hPrepDisp hbt).conseq (by omega) ?_
            rintro s8 resBt cBt ⟨cB, ⟨hpc8, hs8_14, hs8_15, hs8_16, hregs8,
              ⟨hlenA, hauth8, hlenS, hsaved8, hsr8, _⟩, hcyB⟩, hstB, rfl⟩ _
            refine ⟨by rw [hpc8, hs6b_ra]; decide,
              by rw [hregs8 .x2 (by decide), hregs_s4_s6b .x2 (by decide), hs4_sp],
              by rw [hregs8 .x3 (by decide), hregs_s4_s6b .x3 (by decide), hs4_22],
              hs8_14, hs8_15, hs8_16,
              by simp only [hl2, ↓reduceIte, Nat.add_zero]; rw [hregs8 .x17 (by decide), hregs_s4_s6b .x17 (by decide), hs4_27],
              by rw [hregs8 .x18 (by decide), hregs_s4_s6b .x18 (by decide), hs4_18],
              by rw [hregs8 .x19 (by decide), hregs_s4_s6b .x19 (by decide), hs4_19],
              by rw [← htSigBase_step l hllt]
                 exact hsig6b.after_buildTree (by simpa [leafL] using htSigBase_bound l hllt)
                   hlenS hlenA hsaved8 hauth8 hsr8,
              hctr6b.of_sigRegionPreserved hsr8 (by simpa [leafL] using htSigBase_bound l hllt) (by omega),
              by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩
        refine (SimRun.bind hBtRun
          (m₂ := 9 + HT_ITER_STEPS * rem')
          (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List (BitVec 24))) (c : ExecCost) =>
            c.steps ≤ 9 + HT_ITER_STEPS * rem' ∧
            c.cycles ≤ 9 + HT_ITER_CYCLES * rem' ∧
            match res with
            | none => t.pc = SG_PC_sign_fail
            | some (allNodes, ctrsHt) =>
                t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 174) ∧
                SigPrefixInv skSeed r ctrFts TOTAL_NODES allNodes t ∧
                ctrsHt.length = D_LAYERS ∧
                (∀ l : Fin D_LAYERS, ∀ b < 3,
                  t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
                    (ctrsHt.getD l.val 0).extractLsb' (8 * b) 8))
          (fun s8 resBt cBt
            ⟨hpc8', hs8_sp, hs8_22, hs8_14, hs8_15, hs8_16, hs8_27, hs8_18, hs8_19, hsig8, hctr8, _, _⟩ _ => by
          rcases resBt with ⟨nextRoot, authL, chainsL⟩
          dsimp only at hs8_14 hs8_15 hs8_16 hsig8
          -- 7. sgBlkHtPost (9 steps)
          have hstPost : Steps signImage s8 9 9 _ :=
            symRun_reloc sgSymHtPost sgIndepHtPost hsubPost s8 hpc8' trivial
          set s9 := sgSymHtPost.res.st.toState s8
            (sgSymHtPost.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 165) - 0x1000#64))
          have hregs9 : RegsPreserved [.x5, .x3, .x23, .x24, .x25, .x4, .x17] s8 s9 :=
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
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 174) := by
              simp only [s9, SymState.toState_pc, sgSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs8_22, hslt, hl5, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 165)) 0x24#64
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
            have htree_lt : tree < 2 ^ 43 := lt_of_le_of_lt (Nat.div_le_self remPos _) hremPos
            have hs9_27 : s9.getReg .x17 = BitVec.ofNat 64 (htSigBase (l + 1)) := by
              simp only [s9, SymState.toState_getReg, sgSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                hs8_27, hs8_19, bv_ofNat_add]
              rw [← htSigBase_step l hllt]
              exact congrArg (BitVec.ofNat 64) (by unfold htL hl; split_ifs <;> omega)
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
          (m₂ := 18 + 14560000 + HT_ITER_STEPS * rem') (ht_bt_step_bound hhl_rng) ?_
        rintro t res c ⟨s8, resBt, cBt, cTail, ⟨_, _, _, _, _, _, _, _, _, _, _, hstB, hcyB⟩, _,
          ⟨hstT, hcyT, hmatch⟩, _, rfl⟩ _
        exact ⟨ht_bt_cost_steps hhl_rng hstB hstT, ht_bt_cost_cycles hhl_rng hcyB hcyT, hmatch⟩)).conseq
      (m₂ := HT_ITER_STEPS * (rem' + 1)) (ht_iter_step_bound hkH) ?_
    rintro t res cost ⟨s4, found, c1, c2, ⟨cW, ⟨hstW, hcyW, _⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    exact ⟨ht_iter_cost_steps hkH hstW hst2, ht_iter_cost_cycles hkH hcyW hcy2, hmatch⟩

/-! ============================================================================
    SECTION 9: Master Lockstep Simulation (`sign_execSim`) & Certificate Theorems
    ============================================================================ -/

private def SIGN_MAX_STEPS : Nat := 11000000000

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
    CodeAt.sub codeAt_signTop 1 20 (by rw [signTopCode_len]; decide)
  have hsubPrfPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 22)) sgBlkPrfPost :=
    CodeAt.sub codeAt_signTop 22 9 (by rw [signTopCode_len]; decide)
  have hsubOkHMsg : CodeAt signImage SG_PC_sign_hmsg_ok sgBlkHMsgOk := by
    simpa [sgBlkHMsgOk, SG_PC_sign_hmsg_ok] using
      CodeAt.sub codeAt_signTop 47 11 (by rw [signTopCode_len]; decide)
  have hsubOk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 174)) sgBlkOk :=
    CodeAt.sub codeAt_signTop 174 2 (by rw [signTopCode_len]; decide)
  have hjal_bwc_code : signTopCode[0]? = some 0x338000ef#32 := rfl
  have hecallPrf_code : signTopCode[21]? = some 0x00000073#32 := rfl
  have hjumpOk_code : signTopCode[176]? = some 0x5f40006f#32 := rfl
  -- ===== Phase 1a: build_wct_cnt =====
  have hfJalBwc : fetch signImage s₀ = some (.base (.JAL .x1 0x338#21)) := by
    rw [top_fetch_eq 0 _ hjal_bwc_code s₀ hpc₀, decode_jal_bwc]
  have hstJalBwc := Steps.of_jal_ra hfJalBwc
  set s1 := (s₀.setReg .x1 (s₀.pc + 4#64)).setPC (s₀.pc + signExtend21 0x338#21)
  have hpc1 : s1.pc = SG_PC_build_wct_cnt := by
    change s₀.pc + signExtend21 0x338#21 = _; rw [hpc₀]; decide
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
  have hstPrfPre : Steps signImage s2 20 20 _ :=
    symRun_reloc sgSymPrfPre sgIndepPrfPre hsubPrfPre s2 hpc2' trivial
  set s3 := sgSymPrfPre.res.st.toState s2
    (sgSymPrfPre.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 1) - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
    SymState.regsPreserved sgPresPrfPre s2 _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 21) := by
    simp only [s3, SymState.toState_pc, sgSymPrfPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 1)) 0x50#64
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
  have hs3_6 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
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
  have hPrePrfSteps : Steps signImage s₀ (1 + kBwc + 20) (1 + kBwc + 20) s3 :=
    Steps.of_eq ((hstJalBwc.trans hstBwc).trans hstPrfPre) (by omega) (by omega)
  have hPrfRun := SimRun.steps_then hPrePrfSteps (SimRun.of_hash hfEcallPrf hs3_5 hvalidPrf hqueryPrf)
  rw [signIdeal_eq]
  refine (SimRun.bind hPrfRun
    (m₂ := 10900000000)
    (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
      c.cycles ≤ 46000000000)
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
    have hsH_6 : (writeHash s3 rAns).getReg .x10 = ADDR_HBUF := by rw [writeHash_getReg, hs3_6]
    have hsH_12 : (writeHash s3 rAns).getReg .x12 = 0x1200#64 := by rw [writeHash_getReg, hs3_12]; rfl
    have hoblPost : sgSymPrfPost.res.obligs (writeHash s3 rAns) := by
      simp [Result.obligs, sgSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsH_6, hsH_12, ADDR_HBUF]
      decide
    -- sgBlkPrfPost (13 steps): store R to 0x50, 0x58 and HBUF+8, HBUF+16; init loop regs
    have hstPrfPost : Steps signImage (writeHash s3 rAns) 9 9 _ :=
      symRun_reloc sgSymPrfPost sgIndepPrfPost hsubPrfPost (writeHash s3 rAns) hpcH hoblPost
    set s4 := sgSymPrfPost.res.st.toState (writeHash s3 rAns)
      (sgSymPrfPost.res.pc.eval (writeHash s3 rAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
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
          hsH_6, hsH_12, BinOp.eval, BitVec.add_zero, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
        rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hwOut.1, hr_lo0]
      · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
          hsH_6, hsH_12, BinOp.eval, BitVec.add_zero, ADDR_HBUF, BitVec.reduceAdd, ↓reduceIte]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hwOut.2.1, hr_lo1]
      · rw [hkeep_hbuf 24#64 (by simp)]; simpa using hs3_msg 0 (by decide)
      · rw [hkeep_hbuf 32#64 (by simp)]; simpa using hs3_msg 1 (by decide)
      · rw [hkeep_hbuf 40#64 (by simp)]; simpa using hs3_msg 2 (by decide)
      · rw [hkeep_hbuf 48#64 (by simp)]; simpa using hs3_msg 3 (by decide)
      · rw [hkeep_hbuf 56#64 (by simp)]; exact hs3_z56
    have hs4_r0 : s4.getMem (BitVec.ofNat 64 LAYOUT_SIG) = r.extractLsb' 0 64 := by
      rw [show BitVec.ofNat 64 LAYOUT_SIG = 0x50#64 by decide]
      simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
        hsH_6, hsH_12, BinOp.eval, BitVec.add_zero, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
      rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hwOut.1, hr_lo0]
    have hs4_r1 : s4.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = r.extractLsb' 64 64 := by
      rw [show BitVec.ofNat 64 (LAYOUT_SIG + 8) = 0x58#64 by decide]
      simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
        hsH_6, hsH_12, BinOp.eval, BitVec.add_zero, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
      rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hwOut.2.1, hr_lo1]
    have hs4_sk0 : s4.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 := by
      rw [hmem_s2_s4 16#64 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
          hlow2 16#64 (by decide), hskSeed₀.1]
    have hs4_sk1 : s4.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
      rw [hmem_s2_s4 24#64 (fun rng hrng => by simp at hrng; rcases hrng with rfl | rfl | rfl <;> decide),
          hlow2 24#64 (by decide), hskSeed₀.2]
    have hs4_hiZero : ∀ a : Word, 0x0d90 ≤ a.toNat → a.toNat < 0x0dae → s4.getByte a = 0#8 := by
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
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, M_FTS])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, ADDR_HBUF])
        htail4 (LowMemEq.refl s4) hcnt4)
    refine (SimRun.bind hHMsgRun
      (m₂ := 8200000000)
      (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
        c.cycles ≤ 35000000000)
      (fun s5 found cHM ⟨cM, ⟨hstM, hcyM, hmatch5⟩, _, _⟩ _ => by
      cases found with
      | none =>
        refine (signFail_simRun s5 hmatch5).conseq (m₂ := 8200000000) (by omega) ?_
        rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by dsimp; omega⟩
      | some fpair =>
        rcases fpair with ⟨ctrFts, posBv, coords⟩
        rcases hmatch5 with ⟨mAns, hctrFts_lt, hposBv, hcoords, hpc5, hsp5, hs5_8, hs5_12, hlow5, hdig5, hcnt5⟩
        have hpos_lt : posBv.toNat < 2 ^ 43 := posBv.isLt
        have hctr_lt28 : ctrFts < 2 ^ 28 := lt_trans hctrFts_lt (by unfold M_FTS; omega)
        -- ===== Phase 2b: sgBlkHMsgOk (11 steps): store ctr_fts<<19 at 0xDA8, extract pos, init regs, jump to sign_wct_new =====
        have hoblOk : sgSymHMsgOk.res.obligs s5 := by
          simp [Result.obligs, sgSymHMsgOk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs5_12, ADDR_DIG]
          decide
        have hstOkHMsg : Steps signImage s5 11 11 _ :=
          symRun_reloc sgSymHMsgOk sgIndepHMsgOk hsubOkHMsg s5 hpc5 hoblOk
        set s8 := sgSymHMsgOk.res.st.toState s5
          (sgSymHMsgOk.res.pc.eval s5 + (SG_PC_sign_hmsg_ok - 0x1000#64))
        have hregs8 : RegsPreserved [.x5, .x6, .x21, .x3, .x4, .x17, .x29] s5 s8 :=
          SymState.regsPreserved sgPresHMsgOk s5 _
        have hpc8 : s8.pc = SG_PC_sign_wct_new := by
          simp only [s8, SymState.toState_pc, sgSymHMsgOk.res, E.eval]
          decide
        have hsp8 : s8.getReg .x2 = SP_INIT := by rw [hregs8 .x2 (by decide), hsp5]
        have hs8_26 : s8.getReg .x4 = BitVec.ofNat 64 posBv.toNat := by
          have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
          have hsh21 : (21#64 : Word).toNat % 64 = 21 := rfl
          simp only [s8, SymState.toState_getReg, sgSymHMsgOk.res, RegFile.get, E.eval, BinOp.eval,
            hsh6, hsh21, hposBv, hs5_12, BitVec.add_zero]
          have hd0 := hdig5 0 (by decide)
          simp only [Nat.mul_zero, BitVec.add_zero] at hd0
          rw [hd0]; exact hmsg_pos_extract mAns
        have hmem5_8_ne : ∀ a : Word, a ≠ 0xda8#64 → s8.getMem a = s5.getMem a := fun a hne => by
          simp only [s8, SymState.toState_getMem, sgSymHMsgOk.res, memEval, Addr.eval, E.eval, hne, ↓reduceIte]
        have hmem8_da8 : s8.getMem 0xda8#64 = BitVec.ofNat 64 ctrFts <<< 19 := by
          have hsh19 : (19#64 : Word).toNat % 64 = 19 := rfl
          simp only [s8, SymState.toState_getMem, sgSymHMsgOk.res, memEval, Addr.eval, E.eval, BinOp.eval,
            hs5_8, hsh19, ↓reduceIte]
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
        have hsig8 : SigPrefixInv (skSeedOf sk) r ctrFts 0 [] s8 := {
          hsk0 := by rw [hmem5_8_ne 16#64 (by decide), hlow5 16#64 (by decide), hs4_sk0]
          hsk1 := by rw [hmem5_8_ne 24#64 (by decide), hlow5 24#64 (by decide), hs4_sk1]
          hr0 := by rw [hmem5_8_ne _ (by decide), hlow5 _ (by decide), hs4_r0]
          hr1 := by rw [hmem5_8_ne _ (by decide), hlow5 _ (by decide), hs4_r1]
          hftsLo := fun k hk => by
            unfold MachineState.getByte
            rw [show alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26)) = 0xda8#64 by decide,
                show byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26)) = 2 by decide,
                hmem8_da8, extractByte_getLsbD]
            simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
              show 3 + k < 8 by omega, decide_true, Bool.true_and,
              show 2 * 8 + (3 + k) < 64 by omega, show ¬ (2 * 8 + (3 + k) < 19) by omega,
              decide_false, Bool.not_false,
              show 2 * 8 + (3 + k) - 19 = k by omega, show k < 28 by omega, show k < 64 by omega]
          hftsHi := fun b hb => by
            apply BitVec.eq_of_getLsbD_eq; intro i hi
            unfold MachineState.getByte
            have hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b)) = 0xda8#64 := by
              interval_cases b <;> decide
            have hbo : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b)) = 3 + b := by
              interval_cases b <;> decide
            rw [hal, hbo, hmem8_da8, extractByte_getLsbD]
            simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
              hi, decide_true, Bool.true_and,
              show (3 + b) * 8 + i < 64 by omega, show ¬ ((3 + b) * 8 + i < 19) by omega,
              decide_false, Bool.not_false,
              show (3 + b) * 8 + i - 19 = 5 + 8 * b + i by omega,
              show 5 + 8 * b + i < 64 by omega]
            by_cases h28 : 5 + 8 * b + i < 28
            · simp [h28]
            · have heq28 : 5 + 8 * b + i = 28 := by omega
              rw [heq28]
              simp only [show ¬ (28 < 28) by decide, decide_false, Bool.false_and]
              exact Nat.testBit_lt_two_pow hctr_lt28
          hzero := fun idx _ hhi => by
            have htoNat : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)).toNat = LAYOUT_SIG + OFF_HI + idx / 8 :=
              bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)
            by_cases hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) = 0xda8#64
            · unfold MachineState.getByte
              rw [hal, hmem8_da8, extractByte_getLsbD]
              have hlt19 : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) * 8 + idx % 8 < 19 := by
                have h1 := alignToDword_add_byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))
                rw [hal, htoNat] at h1
                have hda8 : (0xda8#64 : Word).toNat = 0xda8 := rfl
                rw [hda8] at h1
                simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at h1 hhi ⊢; omega
              have hmod8 : idx % 8 < 8 := Nat.mod_lt idx (by decide)
              simp [hmod8, BitVec.getLsbD_shiftLeft, hlt19]
            · unfold MachineState.getByte
              rw [hmem5_8_ne _ hal]
              have hlow_al : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8))).toNat < 0x1000 := by
                rw [alignToDword_toNat, htoNat]; simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega
              rw [hlow5 _ hlow_al]
              have hb4 : s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + idx / 8)) = 0#8 :=
                hs4_hiZero _ (by rw [htoNat]; simp [LAYOUT_SIG, OFF_HI])
                  (by rw [htoNat]; simp [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at *; omega)
              unfold MachineState.getByte at hb4
              rw [hb4]; simp
          hlen := rfl
          hnodes := fun _ hi => by cases hi
        }
        -- ===== Phase 3: WCT-Forest Loop =====
        have hWctRun := SimRun.steps_then hstOkHMsg
          (signWct_loop (skSeedOf sk) r ctrFts mAns posBv.toNat coords hcoords hpos_lt WCT_K 0 [] [] s8
            (by decide) (Nat.zero_add WCT_K) rfl hpc8 hsp8
            (by simp [s8, sgSymHMsgOk.res, RegFile.get, E.eval, wctSigBase])
            (by simp [s8, sgSymHMsgOk.res, RegFile.get, E.eval])
            hs8_26
            (by simp [s8, sgSymHMsgOk.res, RegFile.get, E.eval, hiMaskOf])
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
              (m₂ := 73)
              (P₂ := fun _ _ _ (t : MachineState) (idealOut : Option (Bytes S_BYTES)) (c : ExecCost) =>
                fetch signImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                (if t.getReg .x10 = 0#64 then some (readBuffer t LAYOUT_SIG S_BYTES) else none) = idealOut ∧
                c.cycles ≤ 73)
              (fun s11 htRes cHt ⟨hstHt, hcyHt, hmatch11⟩ _ => by
              cases htRes with
              | none =>
                refine (signFail_simRun s11 hmatch11).conseq (m₂ := 73) (by decide) ?_
                rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
                exact ⟨hf, hx5, by simp [hx10], by dsimp; omega⟩
              | some htPair =>
                rcases htPair with ⟨allNodes, ctrsHt⟩
                rcases hmatch11 with ⟨hpc11, hsig11, hlenCtrs, hctrBytes11⟩
                -- ===== Phase 6: Halt with success (2 steps) =====
                have hstOk : Steps signImage s11 2 2 _ :=
                  symRun_reloc sgSymOk sgIndepOk hsubOk s11 hpc11 trivial
                set s12 := sgSymOk.res.st.toState s11
                  (sgSymOk.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 174) - 0x1000#64))
                have hmem12 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemNilOk s11 _
                have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 176) := by
                  simp only [s12, SymState.toState_pc, sgSymOk.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 174)) 8#64
                set p : ParsedSig := {
                  r := r
                  nodes := fun k => allNodes.getD k.val 0
                  ctrFts := BitVec.ofNat 28 ctrFts
                  ctrsHt := fun l => ctrsHt.getD l.val 0
                }
                have hsig12 : SigPrefixInv (skSeedOf sk) r ctrFts TOTAL_NODES allNodes s12 :=
                  hsig11.of_lowMemEq (fun a _ => hmem12 a) le_rfl
                have hfts12 : (s12.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 19 28 = p.ctrFts := by
                  apply BitVec.eq_of_getLsbD_eq; intro i hi
                  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, p]
                  by_cases h5 : i < 5
                  · have hgb := hsig12.hftsLo i h5
                    unfold MachineState.getByte at hgb
                    rw [show alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26)) =
                            BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) by decide,
                        show byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 26)) = 2 by decide,
                        extractByte_getLsbD] at hgb
                    simpa [show 3 + i < 8 by omega, show 2 * 8 + (3 + i) = 19 + i by omega] using hgb
                  · set b := (i - 5) / 8
                    set r0 := (i - 5) % 8
                    have hb : b < 3 := by omega
                    have hr0 : r0 < 8 := Nat.mod_lt _ (by decide)
                    have hgb := congrArg (fun x : BitVec 8 => x.getLsbD r0) (hsig12.hftsHi b hb)
                    unfold MachineState.getByte at hgb
                    have hal : alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b)) =
                        BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) := by
                      interval_cases b <;> decide
                    have hbo : byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + b)) = 3 + b := by
                      interval_cases b <;> decide
                    rw [hal, hbo, extractByte_getLsbD] at hgb
                    simpa [hr0, BitVec.getLsbD_extractLsb', show (3 + b) * 8 + r0 = 19 + i by omega,
                      show 5 + 8 * b + r0 = i by omega] using hgb
                have hpad12 : (s12.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).getLsbD 47 = false := by
                  have hgb := congrArg (fun x : BitVec 8 => x.getLsbD 7) (hsig12.hftsHi 2 (by decide))
                  unfold MachineState.getByte at hgb
                  rw [show alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + 2)) =
                          BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) by decide,
                      show byteOffset (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + 27 + 2)) = 5 by decide,
                      extractByte_getLsbD] at hgb
                  simpa [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat] using hgb
                have hht12 : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
                    s12.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3*l.val+b)) =
                      (p.ctrsHt l).extractLsb' (8*b) 8 := by
                  intro l b hb
                  dsimp only [p]
                  unfold MachineState.getByte; rw [hmem12]
                  exact hctrBytes11 l b hb
                have hlegacy : readBuffer s12 LAYOUT_SIG LEGACY_S_BYTES = legacyEncodeSig p := by
                  refine readBuffer_eq_legacyEncodeSig s12 p hsig12.hr0 hsig12.hr1 ?_ hfts12 hpad12 hht12
                  intro k
                  have hk : k.val < allNodes.length := by rw [hsig12.hlen]; exact k.isLt
                  have hgd : p.nodes k = allNodes[k.val]'hk := by
                    dsimp only [p]; simp [List.getElem?_eq_getElem hk]
                  rw [hgd]; exact hsig12.hnodes k.val hk
                have hfj : fetch signImage s12 = some (.base (.JAL .x0 0x5f4#21)) := by
                  exact (top_fetch_eq 176 _ hjumpOk_code s12 hpc12).trans (by rfl)
                obtain ⟨t, hpack, hfetch, ht5, ht10, htmem⟩ :=
                  PackWords.pack_halt s12 hpc12 hfj codeAt_packOutput codeAt_packedHalt
                have hrb : readBuffer t LAYOUT_SIG S_BYTES = encodeSig p :=
                  PackWire.packed_readBuffer_eq p s12 t hlegacy hfts12 hht12 htmem
                have hst : Steps signImage s11 58 73 t := Steps.of_eq (hstOk.trans hpack) rfl rfl
                refine (SimRun.of_steps_val (some (encodeSig p)) hst).conseq (by decide) ?_
                rintro u res c ⟨rfl, rfl, rfl⟩ _
                have hx10 : u.getReg .x10 = 0#64 := by
                  rw [ht10]
                  simp [s12, sgSymOk.res, RegFile.get, E.eval]
                refine ⟨hfetch,
                  by rw [ht5]; simp [s12, sgSymOk.res, RegFile.get, E.eval],
                  by simp [hx10, hrb], by dsimp; omega⟩)))).conseq
          (m₂ := 8200000000)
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
        omega)).conseq (m₂ := 10900000000) (by simp only [M_FTS]; omega) ?_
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
