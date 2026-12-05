import ShrincsGolfCandidate.Bgs4.Codebook

/-!
# Preloaded WOTS+C Two-Half Constant-Sum DP Tables (`184,656` B, `WOTS_DP_BASE = 0xfd04e0`)

Symbolically constructed from `Codebook.dpRows` (identical byte-for-byte to `work/wots_dp.bin`).
Placed immediately before `d180SelData` (`10,704` B at `SEL_BASE = 0xffd630`) so:
- `data2889 := wotsDpData ++ d180SelData` has length `195,360` B (`0x2fb20`);
- `dataBase = 0x1000000 - 0x2fb20 = 0xfd04e0 = WOTS_DP_BASE` (16-byte aligned);
- `d180SelData` remains at `SEL_BASE = 0xffd630` unchanged!

Layout per family `(h, w, sp, V)`:
- `dp0`: `(h + 1) × (V + 1)` little-endian `UInt64`s (`dpCnt w sp k 0 s`)
- `dp1`: `(h + 1) × (V + 1)` little-endian `UInt64`s (`dpCnt w sp k 1 s`)
- `spl`: `(V + 2)` little-endian `UInt128`s (`∑_{j < sL} (c00 j + c01 j + c10 j)`, ending at `N_HTX`)
-/

namespace ShrincsGolfCandidate.Bgs4.WotsDpData

open ShrincsGolf ShrincsGolfCandidate.Bgs4 ShrincsGolfCandidate.Bgs4.Codebook

/-! ### Fixed ROM addresses -/

def WOTS_DP_BASE : Nat := 0xfd04e0
def DP0_0_BASE   : Nat := 0xfd04e0   -- 11 * 525 * 8 = 46,200 (0xb478)
def DP1_0_BASE   : Nat := 0xfdb958   -- 11 * 525 * 8 = 46,200 (0xb478)
def SPL_0_BASE   : Nat := 0xfe6dd0   -- 526 * 16     =  8,416 (0x20e0)
def DP0_1_BASE   : Nat := 0xfe8eb0   -- 12 * 403 * 8 = 38,688 (0x9720)
def DP1_1_BASE   : Nat := 0xff25d0   -- 12 * 403 * 8 = 38,688 (0x9720)
def SPL_1_BASE   : Nat := 0xffbcf0   -- 404 * 16     =  6,464 (0x1940)
def SEL_ADDR     : Nat := 0xffd630   -- 5352 * 2     = 10,704 (0x29d0)

theorem layout_arith :
    DP0_0_BASE + 11 * 525 * 8 = DP1_0_BASE ∧
    DP1_0_BASE + 11 * 525 * 8 = SPL_0_BASE ∧
    SPL_0_BASE + 526 * 16 = DP0_1_BASE ∧
    DP0_1_BASE + 12 * 403 * 8 = DP1_1_BASE ∧
    DP1_1_BASE + 12 * 403 * 8 = SPL_1_BASE ∧
    SPL_1_BASE + 404 * 16 = SEL_ADDR ∧
    SEL_ADDR + 10704 = 0x1000000 := by decide

/-! ### Little-endian byte encoders -/

def u64Bytes (n : Nat) : List Byte :=
  List.ofFn fun i : Fin 8 => BitVec.ofNat 8 (n >>> (8 * i.val))

def u128Bytes (n : Nat) : List Byte :=
  u64Bytes n ++ u64Bytes (n >>> 64)

@[simp] theorem u64Bytes_length (n : Nat) : (u64Bytes n).length = 8 := by
  simp [u64Bytes]

@[simp] theorem u128Bytes_length (n : Nat) : (u128Bytes n).length = 16 := by
  simp [u128Bytes]

/-! ### Half-DP and split-prefix table definitions -/

/-- All `(h + 1)` row pairs `(dp0[k], dp1[k])` for `k = 0..h`. -/
def dpRowsAll (h w sp V : Nat) : List (List Nat × List Nat) :=
  List.ofFn fun k : Fin (h + 1) => dpRows w sp V k.val

/-- Number of codewords with left half sum `sL` and right half sum `V - sL` (`≤ 1` copy of `sp`). -/
def splitCount (w sp V h sL : Nat) : Nat :=
  let r := dpRows w sp V h
  let d0L := r.1.getD sL 0
  let d1L := r.2.getD sL 0
  let d0R := r.1.getD (V - sL) 0
  let d1R := r.2.getD (V - sL) 0
  d0L * d0R + d0L * d1R + d1L * d0R

/-- Cumulative prefix sums `spl[0..V+1]` (`V + 2` entries; `spl[0] = 0`, `spl[V+1] = N_HTX`). -/
def splitPrefixesAux (f : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, acc, out => (acc :: out).reverse
  | n + 1, acc, out => splitPrefixesAux f n (acc + f (out.length)) (acc :: out)

def splitPrefixes (w sp V h : Nat) : List Nat :=
  splitPrefixesAux (splitCount w sp V h) (V + 1) 0 []

theorem splitPrefixesAux_length (f : Nat → Nat) :
    ∀ n acc out, (splitPrefixesAux f n acc out).length = out.length + n + 1
  | 0, _, out => by simp [splitPrefixesAux]
  | n + 1, acc, out => by
    simp only [splitPrefixesAux, splitPrefixesAux_length f n, List.length_cons]
    omega

theorem splitPrefixes_length (w sp V h : Nat) : (splitPrefixes w sp V h).length = V + 2 := by
  unfold splitPrefixes
  rw [splitPrefixesAux_length]
  simp

/-- Serialize a single family's `dp0`, `dp1`, `spl` tables to little-endian bytes. -/
def wotsFamilyBytes (h w sp V : Nat) : List Byte :=
  let rows := dpRowsAll h w sp V
  let b0 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes
  let b1 := rows.flatMap fun r => (List.ofFn fun s : Fin (V + 1) => r.2.getD s.val 0).flatMap u64Bytes
  let bs := (splitPrefixes w sp V h).flatMap u128Bytes
  b0 ++ b1 ++ bs

private theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x ∈ l, (f x).length = c) : (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]
    ring

theorem wotsFamilyBytes_length (h w sp V : Nat) :
    (wotsFamilyBytes h w sp V).length = 2 * ((h + 1) * ((V + 1) * 8)) + (V + 2) * 16 := by
  unfold wotsFamilyBytes
  simp only [List.length_append]
  have hb0 : ((dpRowsAll h w sp V).flatMap
      fun r => (List.ofFn fun s : Fin (V + 1) => r.1.getD s.val 0).flatMap u64Bytes).length =
      (h + 1) * ((V + 1) * 8) := by
    rw [length_flatMap_const _ _ ((V + 1) * 8)]
    · simp [dpRowsAll]
    · intro r _
      rw [length_flatMap_const _ _ 8 (fun _ _ => u64Bytes_length _)]
      simp
  have hb1 : ((dpRowsAll h w sp V).flatMap
      fun r => (List.ofFn fun s : Fin (V + 1) => r.2.getD s.val 0).flatMap u64Bytes).length =
      (h + 1) * ((V + 1) * 8) := by
    rw [length_flatMap_const _ _ ((V + 1) * 8)]
    · simp [dpRowsAll]
    · intro r _
      rw [length_flatMap_const _ _ 8 (fun _ _ => u64Bytes_length _)]
      simp
  have hbs : ((splitPrefixes w sp V h).flatMap u128Bytes).length = (V + 2) * 16 := by
    rw [length_flatMap_const _ _ 16 (fun _ _ => u128Bytes_length _), splitPrefixes_length]
  rw [hb0, hb1, hbs]
  ring

/-- The complete `184,656`-byte WOTS carry DP ROM table (family 0 + family 1). -/
def wotsDpData : List Byte :=
  wotsFamilyBytes 10 65 63 524 ++ wotsFamilyBytes 11 43 41 402

theorem wotsDpData_length : wotsDpData.length = 184656 := by
  unfold wotsDpData
  rw [List.length_append, wotsFamilyBytes_length, wotsFamilyBytes_length]

/-- Combined embedded ROM data for `signImage` and `verifyImage` (`195,360` B, `dataBase = 0xfd04e0`). -/
def data2889 : List Byte := wotsDpData ++ d180SelData

theorem data2889_length : data2889.length = 195360 := by
  unfold data2889
  rw [List.length_append, wotsDpData_length, d180SelData_length]

end ShrincsGolfCandidate.Bgs4.WotsDpData
