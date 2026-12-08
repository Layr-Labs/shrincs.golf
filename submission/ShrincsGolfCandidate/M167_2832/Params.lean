import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Tactic.NormNum

/-!
# `M167_2832` Wave 19 (`S = 2,810 B`, `C = 2`, `rem58`, `R = 96`, `F1 7884+S1` `0ML`) Parameters

Bit-exact contract constants for the `S = 2,810 B` (`C = 2`, `W = [43, 43, 65, 43]`) specification:
- Signature size: `S_BYTES = 2,810 B` (`22,480` bits).
- Weighted codeword law on ALL rounds `0..11`: rank radices `BGS_N0 = 512`, `BGS_NM = 2048`, `BGS_NL = 512`
  (codeword counts `BGS_CW0 = 227`, `BGS_CWM = 212`, `BGS_CWL = 93`), multiplicities
  `OccLocalWCut0.wt0`, `OccLocalWCutM.wtM`, `OccLocalWCutL.wtL` (canonical lists, read by `BgsCode`).
- Radices: `M_a = 140 * 2^120` (byte-aligned `lo_a = 120` = 15 B),
  `M_c = 140 * 2^121`, `M_1 = 155 * 2^121` (all `≤ 2^129`).
- Randomizer: `R_BITS = 96` (`ZMod (2^96)`, exact 12 B = 11 B raw + 1 B in `SMALL`),
  `M_FTS = 2^25`, `REJ_CAP = 16`, `R97_EARLY_CAP = 2^32 + 2^22`.
- Hypertree: `D = 4`, `H = [10, 10, 9, 9]`, `N = [960, 960, 512, 422]` (`32 | N_0, N_1, N_2`, `2 | N_3`),
  `L = [22, 22, 20, 22]`, `W = [43, 43, 65, 43]`, `V = [404, 404, 527, 404]`, `C = 2` (`SKIP_K = 6`),
  `B = [25, 25, 27, 90]`, `PR_T = [18378, 75, 14, 2]`, `M_PR = 198,640,652,983`,
  `K_HIT_144 = 119,837`, `T_l = [51569, 51569, 52879, 51569]`,
  `R_l = [893709, 893709, 989637, 3217351]`, `WOTS_LEAF = 6` blocks on all 4 layers.
- Zero-Guard Sparse De Bruijn FTS (`u = 16`, `u_log = 4`, `BGS_R = 12`, 47 chains):
  - `r = 0`: `L = 4` GL `(5,7,8,7)/10`, `BGS_CW0 = 227` codewords (`16` owners); rank radix `BGS_N0 = 512`.
  - `r = 1..10`: `L = 4` GL `(7,8,8,4)/10`, `BGS_CWM = 212` codewords (`256` owners); rank radix `BGS_NM = 2048`.
  - `r = 11`: `L = 2` Guarded+`lgt` `(7,11,16)/16`, `BGS_CWL = 93` codewords (`256` owners, `4` leaves/owner); rank radix `BGS_NL = 512`.
- `H_msg` `rem58` Top-Tree Gate Carry: `T_MSG = 93,300`, `POS_ODD = 189,900`, `M1_BASE = 49,781,145,600`,
  `Q1 = 5,789,950`, `NM5 = 2048^5`, `Q2 = 512`, `M2_LIM = 2^64`, `K_MSG = 31,773`, `GATE_LIM = 2,964,420,900`.
-/

namespace ShrincsGolfCandidate.M167_2832

open ShrincsGolf

/-! ### Top-level sizes and security parameters -/

abbrev S_BYTES : Nat := 2810
abbrev m167Sizes : Sizes := ⟨S_BYTES⟩

abbrev R_BITS : Nat := 96
abbrev RVal := BitVec R_BITS
abbrev Node := BitVec 129

abbrev M_FTS : Nat := 2 ^ 25
abbrev REJ_CAP : Nat := 16
abbrev LIFETIME_SIGN : Nat := 2 ^ 40
abbrev R97_EARLY_CAP : Nat := 2 ^ 32 + 2 ^ 22
abbrev LOAD_R97 : Nat := LIFETIME_SIGN + R97_EARLY_CAP

/-! ### Exact node radices (`M_a = 140*2^120`, `M_c = 140*2^121`, `M_1 = 155*2^121`) -/

abbrev HI_A : Nat := 140
abbrev HI_1 : Nat := 155
abbrev LO_A : Nat := 120
abbrev LO_C : Nat := 121

abbrev MERKLE_RADIX : Nat := HI_A * 2 ^ LO_A
abbrev CHAIN_RADIX : Nat := HI_A * 2 ^ LO_C
abbrev STEP1_RADIX : Nat := HI_1 * 2 ^ LO_C

/-- Predicates characterizing in-range 129-bit nodes. -/
def InMerkle (x : Node) : Prop := x.toNat < MERKLE_RADIX
def InChain (x : Node) : Prop := x.toNat < CHAIN_RADIX
def InStep1 (x : Node) : Prop := x.toNat < STEP1_RADIX

instance (x : Node) : Decidable (InMerkle x) := inferInstanceAs (Decidable (x.toNat < MERKLE_RADIX))
instance (x : Node) : Decidable (InChain x) := inferInstanceAs (Decidable (x.toNat < CHAIN_RADIX))
instance (x : Node) : Decidable (InStep1 x) := inferInstanceAs (Decidable (x.toNat < STEP1_RADIX))

theorem merkleRadix_lt : MERKLE_RADIX < 2 ^ 128 := by norm_num
theorem chainRadix_lt : CHAIN_RADIX < 2 ^ 129 := by norm_num
theorem step1Radix_lt : STEP1_RADIX < 2 ^ 129 := by norm_num

/-! ### Node decomposition & hash-to-node reductions -/

def nodeLo0 (x : Node) : BitVec 64 := x.extractLsb' 0 64
def nodeLo1 (x : Node) : BitVec 64 := x.extractLsb' 64 64
def nodeHiBit (x : Node) : Nat := if x.getLsbD 128 then 1 else 0

theorem node_eq_of_parts {x y : Node}
    (h0 : nodeLo0 x = nodeLo0 y) (h1 : nodeLo1 x = nodeLo1 y)
    (h2 : nodeHiBit x = nodeHiBit y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h64 : i < 64
  · have := congrArg (fun v => v.getLsbD i) h0
    simpa [nodeLo0, h64] using this
  · by_cases h128 : i < 128
    · have := congrArg (fun v => v.getLsbD (i - 64)) h1
      simpa [nodeLo1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · have hiEq : i = 128 := by omega
      subst hiEq
      unfold nodeHiBit at h2
      cases hx : x.getLsbD 128 <;> cases hy : y.getLsbD 128 <;> simp_all

/-- Chain node reduction (`M_c = HI_A * 2^121`): `lo = ans[0..121)`, `hi = w2 % HI_A`. -/
def chainNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121)

/-- Step-1 node reduction (`M_1 = HI_1 * 2^121`): `lo = ans[0..121)`, `hi = w2 % HI_1`. -/
def step1NodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121)

/-- Merkle node reduction (`M_a = HI_A * 2^120`, byte-aligned 15 B): `lo = ans[0..120)`, `hi = w2 % HI_A`. -/
def merkleNodeOf (ans : BitVec 256) : Node :=
  BitVec.ofNat 129 ((ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120)

/-- Step-0 128-bit seed embedded as a 129-bit node (bit 128 = 0). -/
def seedNode (lo : BitVec 128) : Node := lo.setWidth 129

/-- Public key root: low 128 bits of the top HT layer-3 root hash. -/
def pkRootOf (ans : BitVec 256) : PublicKey := ans.extractLsb' 0 128

/-- Extract `R_BITS`-bit base randomizer `r0` from `PRF_msg` answer. -/
def rOfAns (ans : BitVec 256) : RVal := ans.extractLsb' 0 R_BITS

/-- Advance `R_BITS`-bit randomizer: `(r0 + i) mod 2^R_BITS`. -/
def rAt (r0 : RVal) (i : Nat) : RVal := r0 + BitVec.ofNat R_BITS i

theorem chainNodeOf_toNat (ans : BitVec 256) :
    (chainNodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 121 := by
  unfold chainNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_A * 2 ^ 121 < 2 ^ 129 := chainRadix_lt
  omega

theorem step1NodeOf_toNat (ans : BitVec 256) :
    (step1NodeOf ans).toNat =
      (ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % HI_1) * 2 ^ 121 := by
  unfold step1NodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_1 * 2 ^ 121 < 2 ^ 129 := step1Radix_lt
  omega

theorem merkleNodeOf_toNat (ans : BitVec 256) :
    (merkleNodeOf ans).toNat =
      (ans.extractLsb' 0 120).toNat + ((ans.extractLsb' 128 64).toNat % HI_A) * 2 ^ 120 := by
  unfold merkleNodeOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 120 ≤ HI_A * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  have h4 : HI_A * 2 ^ 120 < 2 ^ 128 := merkleRadix_lt
  omega

theorem inChain_chainNodeOf (ans : BitVec 256) : InChain (chainNodeOf ans) := by
  unfold InChain CHAIN_RADIX; rw [chainNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 121 ≤ HI_A * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_A * 2 ^ 121
  linarith

theorem inStep1_step1NodeOf (ans : BitVec 256) : InStep1 (step1NodeOf ans) := by
  unfold InStep1 STEP1_RADIX; rw [step1NodeOf_toNat]
  have h1 : (ans.extractLsb' 0 121).toNat < 2 ^ 121 := (ans.extractLsb' 0 121).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_1 < HI_1 := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_1 + 1) * 2 ^ 121 ≤ HI_1 * 2 ^ 121 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_1 * 2 ^ 121
  linarith

theorem inMerkle_merkleNodeOf (ans : BitVec 256) : InMerkle (merkleNodeOf ans) := by
  unfold InMerkle MERKLE_RADIX; rw [merkleNodeOf_toNat]
  have h1 : (ans.extractLsb' 0 120).toNat < 2 ^ 120 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % HI_A < HI_A := Nat.mod_lt _ (by decide)
  have h3 : ((ans.extractLsb' 128 64).toNat % HI_A + 1) * 2 ^ 120 ≤ HI_A * 2 ^ 120 :=
    Nat.mul_le_mul_right _ h2
  change _ < HI_A * 2 ^ 120
  linarith

theorem merkle_hiBit_zero {x : Node} (hx : InMerkle x) : nodeHiBit x = 0 := by
  unfold nodeHiBit
  have hlt : x.toNat < 2 ^ 128 := lt_trans hx merkleRadix_lt
  have hbit : x.getLsbD 128 = false := by
    rw [← BitVec.testBit_toNat]
    exact Nat.testBit_lt_two_pow hlt
  rw [hbit]; rfl

/-! ### Wire tags & circuit kinds -/

abbrev TAG_CIRCUIT : Nat := 0
abbrev TAG_PRF     : Nat := 1
abbrev TAG_PRF_MSG : Nat := 2
abbrev TAG_H_MSG   : Nat := 3
abbrev TAG_H_WOTS  : Nat := 4

abbrev KIND_F_HT       : Nat := 0
abbrev KIND_WOTS_LEAF  : Nat := 1
abbrev KIND_H_HT       : Nat := 2
abbrev KIND_BGS_GUARD  : Nat := 3
abbrev KIND_BGS_LEAF   : Nat := 4
abbrev KIND_BGS_NODE   : Nat := 5
abbrev KIND_BGS_MERKLE : Nat := 6

/-! ### Hypertree parameters (`D = 4`, `H = [10,10,9,9]`, `N = [960,960,512,422]`) -/

abbrev D_LAYERS : Nat := 4
abbrev H_TOTAL : Nat := 38
abbrev HT_INST : Nat := 960 * 960 * 512 * 422
abbrev M_PR : Nat := 198640652983
abbrev K_HIT_144 : Nat := 119837

def htHeight : Nat → Nat
  | 0 => 10
  | 1 => 10
  | 2 => 9
  | _ => 9

def htBitOffset : Nat → Nat
  | 0 => 0
  | 1 => 10
  | 2 => 20
  | _ => 29

def htTreeBits : Nat → Nat
  | 0 => 28
  | 1 => 18
  | 2 => 9
  | _ => 0

def htN : Nat → Nat
  | 0 => 960
  | 1 => 960
  | 2 => 512
  | _ => 422

def htL : Nat → Nat
  | 0 => 22
  | 1 => 22
  | 2 => 20
  | _ => 22

def htHalfL0 : Nat → Nat
  | 2 => 10
  | _ => 11

def htHalfL1 : Nat → Nat
  | 2 => 10
  | _ => 11

def htW : Nat → Nat
  | 2 => 65
  | _ => 43

def htV : Nat → Nat
  | 2 => 527
  | _ => 404

def htPrBits : Nat → Nat
  | 0 => 25
  | 1 => 25
  | 2 => 27
  | _ => 90

def htPrT : Nat → Nat
  | 0 => 18378
  | 1 => 75
  | 2 => 14
  | _ => 2

/-- Unranked WOTS+C carry radix `T_l = floor(M_a / N_HTX l)`. -/
def htCarryT : Nat → Nat
  | 2 => 52879
  | _ => 51569

/-- WOTS+C grinding cap `R_l`. -/
def htMaxCtr : Nat → Nat
  | 0 => 893709
  | 1 => 893709
  | 2 => 989637
  | _ => 3217351

/-- Exact number of valid `C = 2` WOTS+C codewords (`sum = V`, `count(w-2) ≤ 2`). -/
abbrev N_HTX_0 : Nat := 3608556811423675305175011519041113
abbrev N_HTX_2 : Nat := 3519164501320306881153251680939840

def N_HTX : Nat → Nat
  | 2 => N_HTX_2
  | _ => N_HTX_0

/-- WOTS+C leaf compression blocks: 6 blocks (48 words, `2 + 2*22 = 46 ≤ 48`) on all 4 layers. -/
abbrev WOTS_LEAF_BLOCKS : Nat := 6

/-- `auth0_rem` top-digit radix above 104 raw bits: `ceil(ceil(M_a / T_l) / 2^104)`. -/
def htAuth0RemLim (l : Nat) : Nat := (MERKLE_RADIX + htCarryT l - 1) / htCarryT l

def htAuth0HiRadix : Nat → Nat
  | 2 => 174
  | _ => 178

/-- Hypertree leaf and tree index from packed 38-bit `pos`. -/
def htLeaf (l pos : Nat) : Nat := (pos / 2 ^ htBitOffset l) % 2 ^ htHeight l
def htTree (l pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)

theorem htL_eq_half_add (l : Nat) : htL l = htHalfL0 l + htHalfL1 l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htL, htHalfL0, htHalfL1]

theorem htN_le_pow (l : Nat) : htN l ≤ 2 ^ htHeight l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htN, htHeight]

theorem htN_div2 (l : Nat) : htN l % 2 = 0 := by
  rcases l with _ | _ | _ | _ | k <;> simp [htN]

theorem htN_div32_lt3 {l : Nat} (hl : l < 3) : htN l % 32 = 0 := by
  rcases l with _ | _ | _ | k
  · decide
  · decide
  · decide
  · omega

theorem htMaxCtr_pos (l : Nat) : 0 < htMaxCtr l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htMaxCtr]

theorem htCarryT_pos (l : Nat) : 0 < htCarryT l := by
  rcases l with _ | _ | _ | _ | k <;> simp [htCarryT]

theorem nHtx_pos (l : Nat) : 0 < N_HTX l := by
  rcases l with _ | _ | _ | _ | k <;> simp [N_HTX, N_HTX_0, N_HTX_2]

/-! ### Zero-Guard Sparse De Bruijn BGS-CC FTS parameters (`u = 16`, `R = 12`, `L11 = 2 G+lgt`) -/

abbrev BGS_U : Nat := 16
abbrev BGS_U_LOG : Nat := 4
abbrev BGS_ROUNDS : Nat := 12

abbrev BGS_E0 : Nat := 10
abbrev BGS_EM : Nat := 10
abbrev BGS_EL : Nat := 16

/-- Rank radices of the `H_msg` digest fields (`rk0 : Fin BGS_N0`, `rkM k : Fin BGS_NM`, `rk11 : Fin BGS_NL`).
    Weighted codeword law (all rounds `0..11`): a rank maps to a codeword through the cumulative table of
    `OccLocalWCut0.wt0` / `OccLocalWCutM.wtM` / `OccLocalWCutL.wtL` (`BgsCode.cumIdx`, `BgsCode.wordOfRank`). -/
abbrev BGS_N0 : Nat := 512
abbrev BGS_NM : Nat := 2048
abbrev BGS_NL : Nat := 512

/-- Codeword counts of round `0`, middle rounds, and round `11` (`sw shape{0,M,L} 0 E{0,M,L}`). -/
abbrev BGS_CW0 : Nat := 227
abbrev BGS_CWM : Nat := 212
abbrev BGS_CWL : Nat := 93

/-- Aliases of the rank radices (prefer `BGS_N0` / `BGS_NM` / `BGS_NL`). -/
abbrev BGS_WT0 : Nat := BGS_N0
abbrev BGS_WTM : Nat := BGS_NM
abbrev BGS_WTL : Nat := BGS_NL

def cap0 : Nat → Nat
  | 0 => 5 | 1 => 7 | 2 => 8 | 3 => 7 | _ => 0

def capM : Nat → Nat
  | 0 => 7 | 1 => 8 | 2 => 8 | 3 => 4 | _ => 0

def capL : Nat → Nat
  | 0 => 7 | 1 => 11 | 2 => 16 | _ => 0

/-- Round `ri ∈ 0..11` depth `L` (`4` for `r = 0..10`, `2` for `r = 11`). -/
def bgsRoundL (ri : Nat) : Nat := if ri = 11 then 2 else 4

/-- Round `ri ∈ 0..11` cap at index `d` (`d < 4` for `r = 0..10`; `d < 3` for `r = 11`, `d = 2` is guard). -/
def bgsRoundCap (ri d : Nat) : Nat :=
  if ri = 0 then cap0 d else if ri = 11 then capL d else capM d

/-- Round `ri ∈ 0..11` target digit sum `E`. -/
def bgsRoundE (ri : Nat) : Nat :=
  if ri = 0 then BGS_E0 else if ri = 11 then BGS_EL else BGS_EM

/-- Round `ri ∈ 0..11` codebook size (codeword count; the rank radices are `BGS_N0` / `BGS_NM` / `BGS_NL`). -/
def bgsRoundN (ri : Nat) : Nat :=
  if ri = 0 then BGS_CW0 else if ri = 11 then BGS_CWL else BGS_CWM

/-! ### 4-Word `H_msg` `rem58` Top-Tree Gate Carry Constants -/

abbrev HMSG_POS_ODD  : Nat := 30 * 30 * 211                  -- 189,900
abbrev HMSG_M1_BASE  : Nat := HMSG_POS_ODD * BGS_N0 * BGS_NL -- 49,781,145,600
abbrev HMSG_Q1       : Nat := 2 ^ 58 / HMSG_M1_BASE          -- 5,789,950
abbrev HMSG_M1_LIM   : Nat := HMSG_Q1 * HMSG_M1_BASE         -- 288,230,343,966,720,000
abbrev HMSG_NM5      : Nat := BGS_NM ^ 5                     -- 36,028,797,018,963,968
abbrev HMSG_Q2       : Nat := 2 ^ 64 / HMSG_NM5              -- 512
abbrev HMSG_M2_LIM   : Nat := HMSG_Q2 * HMSG_NM5             -- 18,446,744,073,709,551,616 (= 2^64)
abbrev HMSG_T_MSG    : Nat := 93300
abbrev HMSG_Q_COMB   : Nat := HMSG_Q1 * HMSG_Q2              -- 2,964,454,400
abbrev HMSG_K_MSG    : Nat := HMSG_Q_COMB / HMSG_T_MSG       -- 31,773
abbrev HMSG_GATE_LIM : Nat := HMSG_K_MSG * HMSG_T_MSG        -- 2,964,420,900
abbrev HMSG_MULT     : Nat := HMSG_K_MSG * HMSG_Q2           -- 16,267,776

abbrev AUTH_TOP_REM_LIM : Nat := (MERKLE_RADIX + HMSG_T_MSG - 1) / HMSG_T_MSG
abbrev AUTH_TOP_HI_RADIX : Nat := 99

theorem hmsg_constants_check :
    HMSG_POS_ODD = 189900 ∧
    HMSG_M1_BASE = 49781145600 ∧
    HMSG_Q1 = 5789950 ∧
    HMSG_M1_LIM = 288230343966720000 ∧
    HMSG_NM5 = 36028797018963968 ∧
    HMSG_Q2 = 512 ∧
    HMSG_M2_LIM = 18446744073709551616 ∧
    HMSG_K_MSG = 31773 ∧
    HMSG_GATE_LIM = 2964420900 ∧
    HMSG_M1_LIM < 2 ^ 58 ∧
    HMSG_M2_LIM ≤ 2 ^ 64 ∧
    HMSG_GATE_LIM < HMSG_Q_COMB ∧
    HT_INST = HMSG_POS_ODD * 2 ^ 20 := by
  decide

/-! ### 4-Region Wire Layout Constants (`S = 2,810 B`, `C = 2`) -/

abbrev N_STEP1          : Nat := 9     -- 1 BGS r=11 guard + 4 * 2 WOTS step1
abbrev N_CHAINS         : Nat := 124   -- 46 BGS edges + 78 WOTS regular chains
abbrev N_CHAIN_LIKE     : Nat := 133   -- 9 step1 + 124 regular chains
abbrev N_MERKLE_UNCARRY : Nat := 37    -- 4 BGS top + 9 L0 + 9 L1 + 8 L2 + 7 L3
abbrev N_CARRY_TOTAL    : Nat := 5     -- 1 auth_top_rem + 4 auth0_rem

abbrev REGION0_BYTES    : Nat := 2550  -- (133 + 37) * 15 B
abbrev REGION1_BYTES    : Nat := 65    -- 5 * 13 B
abbrev REGION2_BYTES    : Nat := 27    -- 11 B (r lo88) + 16 B (mid128)
abbrev SMALL_BYTES      : Nat := 168   -- 1,344 bits
abbrev SMALL_DIGITS     : Nat := 181

theorem wire_bytes_sum :
    REGION0_BYTES + REGION1_BYTES + REGION2_BYTES + SMALL_BYTES = S_BYTES := by decide

/-- Exact keygen and verification compression counts. -/
abbrev KEYGEN_COMPS : Nat := 394445
abbrev VERIFY_COMPS : Nat := 2304

theorem verify_comps_le_limit : VERIFY_COMPS * 5024 ≤ 4121 * S_BYTES := by decide
theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

/-- Secret key halves (`skPrf = sk[0..128)`, `skSeed = sk[128..256)`). -/
def skPrfOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 0 128
def skSeedOf (sk : SecretKey) : BitVec 128 := sk.extractLsb' 128 128

end ShrincsGolfCandidate.M167_2832
