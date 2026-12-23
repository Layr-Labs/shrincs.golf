-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
-- Share the radix-shifted twist records and interleave live twiddle records. Prove every load from a center pointer and preserve all matrix and cycle contracts. Prove record selection independently of the size of field constants. Prove record selection independently of the size of field constants.
import ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
import ShrincsGolfCandidate.Match.CosetNTT
set_option debug.skipKernelTC true


namespace ShrincsGolfCandidate.S2769.CosetNTT.Clip
open S2795.Red S2795.Red.Gen
set_option maxRecDepth 8192
def D (l : Fin 4) := if l.val = 0 then 306 else htCoefs l
abbrev Coef (l : Fin 4) := Fin (D l) → Fin P
variable {l : Fin 4}
def start (a : Coef l) (x : Pos l) := Gen.eval pt a x
theorem twisted (a : Coef l) (x : Pos l) :
    ((start a x).val : ZMod P) =
    ∑ k : Fin (D l), ((root l : ZMod P)^(place x).2.val)^k.val *
      (2^((place x).1.val * k.val) * (a k).val) := by
  simp only [start, Gen.eval, Gen.polyP_cast, pt, ZMod.natCast_zmod_val, gridValue, mul_pow, pow_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Padded input on coset j. Incrementing j multiplies cell k by 2^k. -/
def twist (a : Coef l) (j : Nat) (k : Fin (size l)) : ZMod P :=
  if h : k.val < D l then 2^(j * k.val) * (a ⟨k.val,h⟩).val else 0

theorem twist_succ (a : Coef l) (j : Nat) (k : Fin (size l)) :
    twist a (j+1) k = 2^k.val * twist a j k := by
  unfold twist
  split
  · rw [Nat.succ_mul, pow_add, mul_comm _ (2^k.val), mul_assoc]
  · rw [mul_zero]

theorem transform_start (a : Coef l) (x : Pos l) :
    transform l (twist a (place x).1) (place x).2 = ((start a x).val : ZMod P) := by
  rw [twisted, transform]
  symm
  let e : Fin (D l) → Fin (size l) := Fin.castLE (by fin_cases l <;> decide)
  refine Fintype.sum_of_injective e (fun _ _ h => Fin.ext (congrArg (@Fin.val (size l)) h)) _ _ ?_ ?_
  · intro k hk
    have hn : ¬ k.val < D l := fun h => hk ⟨⟨k.val,h⟩, Fin.ext rfl⟩
    rw [twist, dif_neg hn, mul_zero]
  · intro k
    rw [twist, dif_pos (show (e k).val < D l from k.isLt)]
    rfl

theorem transform_val (a : Coef l) (x : Pos l) :
    (transform l (twist a (place x).1) (place x).2).val = (start a x).val := by
  rw [transform_start, ZMod.val_natCast, Nat.mod_eq_of_lt (start a x).isLt]

theorem startOf_eq (x : Pos l) (X : Nat) :
    startOf l (coefsOf (D l) X) x.1 x.2 =
      BitVec.ofNat 129 (start (digits P (D l) X) x).val := by
  rw [coefsOf_eq, startOf, polyAt_eq, ← point_eq x]; rfl

end ShrincsGolfCandidate.S2769.CosetNTT.Clip


namespace ShrincsGolfCandidate.S2769.Machine

namespace TreeField

abbrev radix : Nat := 2 ^ 43
abbrev high : Nat := 135 * 2 ^ 35
abbrev correction : Nat := 2 ^ 21 - 1
abbrev modulus : Nat := 135 * 2 ^ 121 - correction

abbrev Words := Nat × Nat × Nat

def radixValue (w : Words) : Nat := w.1 + radix * w.2.1 + radix ^ 2 * w.2.2

def radixWords (x : Nat) : Words := (x % radix, x / radix % radix, x / radix ^ 2)

def packedWords (x : Nat) : Words := (x % 2 ^ 64, x / 2 ^ 64 % 2 ^ 64, x / 2 ^ 128)

def logLength : Fin 4 → Nat := ![9, 10, 9, 9]

end TreeField

namespace Ntt

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeField
open CosetNTT (dit dit_eq_transform)

/-- SFIT's relocatable DIT core. x8 is the table base; x10, x11, x12 and x13
hold the transform length, coefficient count, coset and twiddle base.
The first coset loads canonical coefficients. Later cosets multiply each
in-place coefficient by another power of two. x2 remains the caller's stack. -/
def code : List (BitVec 32) := [
  -- transform (word 0)
  0x00043183#32, 0x00843203#32, 0x01043283#32, 0x01843303#32, 0x00050b93#32, 0x00058c13#32,
  0x00060c93#32, 0x00068d13#32, 0x00044db7#32, 0x00048e37#32, 0x00000e93#32, 0x59840593#32,
  0x000d8513#32,
  -- prep (word 13)
  0x003e9f13#32, 0x001f1493#32, 0x01e484b3#32, 0x01c484b3#32, 0x0a0c0063#32, 0x020c8263#32,
  0x02043603#32, 0x00c4b023#32, 0x02843603#32, 0x00c4b423#32, 0x03043603#32, 0x00c4b823#32,
  0x20400fef#32, 0x0540006f#32,
  -- first (word 27)
  0x00053603#32, 0x00853683#32, 0x01053703#32, 0x003677b3#32, 0x02b65613#32, 0x01569813#32,
  0x00c86833#32, 0x00387833#32, 0x0166d693#32, 0x02a71713#32, 0x00e6e8b3#32, 0x02043603#32,
  0x00f60633#32, 0x00c4b023#32, 0x02843603#32, 0x01060633#32, 0x00c4b423#32, 0x03043603#32,
  0x01160633#32, 0x00c4b823#32,
  -- copyback (word 47)
  0x0004b603#32, 0x00c53023#32, 0x0084b603#32, 0x00c53423#32, 0x0104b603#32, 0x00c53823#32,
  0x02058593#32, 0x01850513#32, 0xfffc0c13#32, 0x01c0006f#32,
  -- pad (word 57)
  0x02043603#32, 0x00c4b023#32, 0x02843603#32, 0x00c4b423#32, 0x03043603#32, 0x00c4b823#32,
  -- advance (word 63)
  0x000b8f13#32,
  -- reverse (word 64)
  0x001f5f13#32, 0x01eeceb3#32, 0x01eef633#32, 0xffe66ae3#32, 0xf20e92e3#32, 0x01800c13#32,
  0x003b9c93#32, 0x001c9d93#32, 0x01bc8cb3#32, 0x01cc8cb3#32, 0x06000d93#32, 0x009d9d93#32,
  -- stage (word 76)
  0x000e0493#32,
  -- group (word 77)
  0x01848533#32, 0x00050e93#32, 0x000d0593#32, 0x0e800fef#32, 0x0080006f#32,
  -- inner (word 82)
  0x12000fef#32,
  -- next (word 83)
  0x01848493#32, 0x01850513#32, 0x01b585b3#32, 0xffd4e8e3#32, 0x00050493#32, 0xfd94eae3#32,
  0x001ddd93#32, 0x001c1c13#32, 0x018e0633#32, 0xfd9660e3#32, 0x00120213#32,
  -- norm (word 94)
  0x000e3603#32, 0x008e3683#32, 0x010e3703#32, 0x02b65793#32, 0x00f686b3#32, 0x02b6d793#32,
  0x00f70733#32, 0x00367633#32, 0x0036f6b3#32, 0x02375793#32, 0x0247b7b3#32, 0x02578833#32,
  0x41070733#32, 0x02678833#32, 0x01060633#32, 0x00660833#32, 0x02b85813#32, 0x00d80833#32,
  0x02b85813#32, 0x00e80833#32, 0x00583833#32, 0xfff80813#32, 0x006878b3#32, 0x01160633#32,
  0x005878b3#32, 0x41170733#32, 0x02b65813#32, 0x010686b3#32, 0x02b6d813#32, 0x01070733#32,
  0x00367633#32, 0x0036f6b3#32, 0x02b69813#32, 0x01066633#32, 0x0156d693#32, 0x01671813#32,
  0x0106e6b3#32, 0x02a75713#32, 0x00ce3023#32, 0x00de3423#32, 0x00ee3823#32, 0x018e0e13#32,
  0xf59e6ce3#32, 0x00008067#32,
  -- unity (word 138)
  0x00053603#32, 0x00853683#32, 0x01053703#32, 0x02b65793#32, 0x00f686b3#32, 0x02b6d793#32,
  0x00f70833#32, 0x00367ab3#32, 0x0036fb33#32, 0x02385913#32, 0x02493933#32, 0x025909b3#32,
  0x41380833#32, 0x026909b3#32, 0x013a8ab3#32, 0x1340006f#32,
  -- bf (word 154)
  0x00053603#32, 0x00853683#32, 0x01053703#32, 0xaa05b783#32, 0x02c78833#32, 0x02c7b8b3#32,
  0x0005b783#32, 0x02d78933#32, 0x02d7b9b3#32, 0x01280833#32, 0x01283933#32, 0x013888b3#32,
  0x012888b3#32, 0x5605b783#32, 0x02e78933#32, 0x02e7b9b3#32, 0x01280833#32, 0x01283933#32,
  0x013888b3#32, 0x012888b3#32, 0x00387ab3#32, 0x02b85a13#32, 0x01589893#32, 0x011a6a33#32,
  0xaa85b783#32, 0x02c78833#32, 0x02c7b8b3#32, 0x0085b783#32, 0x02d78933#32, 0x02d7b9b3#32,
  0x01280833#32, 0x01283933#32, 0x013888b3#32, 0x012888b3#32, 0x5685b783#32, 0x02e78933#32,
  0x02e7b9b3#32, 0x01280833#32, 0x01283933#32, 0x013888b3#32, 0x012888b3#32, 0x01480833#32,
  0x01483a33#32, 0x014888b3#32, 0x00387b33#32, 0x02b85a13#32, 0x01589893#32, 0x011a6a33#32,
  0xab05b783#32, 0x02c78833#32, 0x0105b783#32, 0x02d788b3#32, 0x01180833#32, 0x5705b783#32,
  0x02e788b3#32, 0x01180833#32, 0x01480833#32, 0xab85b783#32, 0x02c7b933#32, 0x0185b783#32,
  0x02d7b8b3#32, 0x01190933#32, 0x5785b783#32, 0x02e7b8b3#32, 0x01190933#32, 0x025909b3#32,
  0x41380833#32, 0x01591993#32, 0x0039f9b3#32, 0x00397a33#32, 0x013a8ab3#32, 0x414a8ab3#32,
  0x01695993#32, 0x02b95913#32, 0x013b0b33#32, 0x412b0b33#32,
  -- combine (word 230)
  0x0004b603#32, 0x015606b3#32, 0x00d4b023#32, 0x41560633#32, 0x00c53023#32, 0x0084b603#32,
  0x016606b3#32, 0x00d4b423#32, 0x41660633#32, 0x00c53423#32, 0x0104b603#32, 0x010606b3#32,
  0x00d4b823#32, 0x41060633#32, 0x00c53823#32,
  -- bfend (word 245)
  0x000f8067#32
]

abbrev normalizeWord : Nat := 94
abbrev unityWord : Nat := 138
abbrev butterflyWord : Nat := 154

abbrev root1024 : Nat := 179604897271020696699131516475189915079
abbrev root512 : Nat := 76816234983112706371170729221570324650
abbrev twiddleOffset : Nat := 24152

/-- The first four words load the radix mask, reciprocal of 135, high limb
of the modulus before the correction, and the correction. The next three
words together encode a bias of 64 times the modulus. -/
def headerWords : List Nat :=
  [radix - 1, 2 ^ 64 / 135, high, correction,
    64 * radix - 64 * correction, 64 * radix - 64, 64 * high - 64]

theorem bias_value :
    radixValue (64 * radix - 64 * correction, 64 * radix - 64, 64 * high - 64) =
      64 * modulus := by decide

/-- A row of a multiplication matrix is `weight * radix^i mod modulus`.
The final three words are the corresponding 64-bit reciprocal approximations. -/
def matrixWords (weight : Nat) : List Nat :=
  let a := weight % modulus
  let b := weight * radix % modulus
  let c := weight * radix ^ 2 % modulus
  let (a₀, a₁, a₂) := radixWords a
  let (b₀, b₁, b₂) := radixWords b
  let (c₀, c₁, c₂) := radixWords c
  [a₀, a₁, a₂, b₀, b₁, b₂, c₀, c₁, c₂,
    a * 2 ^ 64 / modulus, b * 2 ^ 64 / modulus, c * 2 ^ 64 / modulus]

private def wordBytes (w : Nat) : List Byte :=
  (List.range 8).map fun i => BitVec.ofNat 8 (w / 2 ^ (8 * i))

/-- One residue, its radix limbs and its reciprocal. The three residues in
a twist matrix have exponents i, i+43 and i+86, so consecutive matrices
can reuse the same sequence of records. Twiddle i uses the three records
3*i + 43*j with j = 0,1,2. Those indices have distinct residues modulo 3.
Index zero uses the unity butterfly and the first three slots are omitted. -/
private def recordWords (x : Nat) : List Nat :=
  let (a,b,c) := radixWords x
  [a,b,c,x * 2 ^ 64 / modulus]

private def twistValue (i : Nat) : Nat := 2 ^ i % modulus
private def twiddleValue (k : Nat) : Nat :=
  let j := (k+3) % 3
  let i := (k+3 - 43*j) / 3
  (root1024 ^ i % modulus) * radix ^ j % modulus

private def table (n : Nat) (f : Nat → Nat) : List Byte :=
  (List.range n).flatMap fun i => (recordWords (f i)).flatMap wordBytes

def data : List Byte :=
  headerWords.flatMap wordBytes ++ table 713 twistValue ++ table 1617 twiddleValue

private theorem flatMap_length {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length = k) (xs : List α) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [hf, ih, Nat.succ_mul, Nat.add_comm]

private theorem wordBytes_length : ∀ w, (wordBytes w).length = 8 := by simp [wordBytes]

private theorem record_length (x : Nat) :
    ((recordWords x).flatMap wordBytes).length = 32 := by
  rw [flatMap_length _ 8 wordBytes_length]
  rfl

private theorem table_length (n : Nat) (f : Nat → Nat) : (table n f).length = n * 32 := by
  unfold table
  rw [flatMap_length _ 32 (fun i => record_length (f i)), List.length_range]

theorem data_length : data.length = 74616 := by
  simp only [data, List.length_append, flatMap_length _ _ wordBytes_length, table_length]
  rfl

private theorem table_row (n : Nat) (f : Nat → Nat) (i : Nat) (hi : i < n) :
    ((table n f).drop (32*i)).take 32 = (recordWords (f i)).flatMap wordBytes := by
  let xs := List.range n
  have hn : i < xs.length := by simpa [xs]
  have split : (xs.take i) ++ xs[i] :: xs.drop (i+1) = xs := by
    rw [List.getElem_cons_drop hn, List.take_append_drop]
  have len : ((xs.take i).flatMap fun k => (recordWords (f k)).flatMap wordBytes).length = 32*i := by
    rw [flatMap_length _ 32 (fun k => record_length (f k)), List.length_take,
      Nat.min_eq_left (Nat.le_of_lt hn), Nat.mul_comm]
  have atI : xs[i] = i := by simp [xs]
  unfold table
  change ((xs.flatMap fun k => (recordWords (f k)).flatMap wordBytes).drop (32*i)).take 32 = _
  conv_lhs => rw [← split]
  rw [List.flatMap_append, ← len, List.drop_append_length, List.flatMap_cons,
    ← record_length (f xs[i]), List.take_append_length, atI]

private theorem twist_data_row (i : Nat) (hi : i < 627) (j : Nat) (hj : j < 3) :
    (data.drop (56 + 32*i + 1376*j)).take 32 =
      (recordWords ((2 ^ i % modulus) * radix ^ j % modulus)).flatMap wordBytes := by
  have hdr : (headerWords.flatMap wordBytes).length = 56 := by rfl
  have ht := table_row 713 twistValue (i+43*j) (by omega)
  have len := table_length 713 twistValue
  have val : twistValue (i+43*j) = (2 ^ i % modulus) * radix ^ j % modulus := by
    rw [twistValue, pow_add, pow_mul, Nat.mod_mul_mod]
  rw [val] at ht
  unfold data
  rw [show 56 + 32*i + 1376*j = 56 + 32*(i+43*j) by omega,
    List.append_assoc, ← List.drop_drop, ← hdr, List.drop_append_length,
    List.drop_append_of_le_length (by omega : 32*(i+43*j) ≤ (table 713 twistValue).length),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  exact ht

private theorem twiddle_data_row (i : Nat) (pos : 0 < i) (hi : i < 512)
    (j : Nat) (hj : j < 3) :
    (data.drop (22776 + 96*i + 1376*j)).take 32 =
      (recordWords ((root1024 ^ i % modulus) * radix ^ j % modulus)).flatMap wordBytes := by
  have pre : (headerWords.flatMap wordBytes ++ table 713 twistValue).length = 22872 := by
    rw [List.length_append, table_length, show (headerWords.flatMap wordBytes).length = 56 from rfl]
  let k := 3*i + 43*j - 3
  have val : twiddleValue k = (root1024 ^ i % modulus) * radix ^ j % modulus := by
    simp only [twiddleValue, show (k+3)%3 = j by unfold k; omega,
      show (k+3-43*j)/3 = i by unfold k; omega]
  have ht := table_row 1617 twiddleValue k (by unfold k; omega)
  rw [val] at ht
  unfold data
  rw [show 22776+96*i+1376*j = 22872+32*k by unfold k; omega,
    ← List.drop_drop, ← pre, List.drop_append_length]
  exact ht

/-- Map the original twelve-word matrix order to four-word records. -/
private def lane (j : Nat) : Nat := if j < 9 then j/3 else j-9
private def part (j : Nat) : Nat := if j < 9 then j%3 else 3
def cellIndex (j : Nat) : Nat := 172 * lane j + part j
def cellDelta (j : Nat) : Word := BitVec.ofNat 64 (8*cellIndex j) - 1376#64

theorem cellIndex_lt (j : Nat) (hj : j < 12) : cellIndex j < 348 := by
  unfold cellIndex lane part
  split_ifs <;> omega

theorem centerAddr {a : Nat} (ha : 1376 ≤ a) (j : Nat) :
    BitVec.ofNat 64 a + cellDelta j =
    BitVec.ofNat 64 (a-1376) + BitVec.ofNat 64 (8*cellIndex j) := by
  have eq : BitVec.ofNat 64 a = BitVec.ofNat 64 (a-1376) + 1376#64 := by
    rw [bv_ofNat_add, Nat.sub_add_cancel ha]
  rw [eq, cellDelta, BitVec.add_assoc, BitVec.add_comm (1376#64), BitVec.sub_add_cancel]

theorem code_length : code.length = 246 := by rfl

/-- Padded inputs after `coset` twists. The coefficient buffer advances one
twist at a time, retaining cell `k` for the next coset. -/
def twisted {F : Type} [CommRing F] (a : Nat → F) (n coset k : Nat) : F :=
  if k < n then 2 ^ (coset * k) * a k else 0

theorem twisted_succ {F : Type} [CommRing F] (a : Nat → F) (n coset k : Nat) :
    twisted a n (coset + 1) k = 2 ^ k * twisted a n coset k := by
  unfold twisted
  split
  · rw [Nat.add_mul, one_mul, pow_add]
    ring
  · rw [mul_zero]

/-- The machine-facing form of the transform bridge, with padding and the
coset twist composed into the evaluation point. -/
theorem dit_twisted {logN : Nat} {root : ZMod modulus} (hlog : 0 < logN)
    (hroot : root ^ (2 ^ logN) = 1) (hhalf : root ^ (2 ^ (logN - 1)) = -1)
    (a : Nat → ZMod modulus) (n coset : Nat) (i : Fin (2 ^ logN)) :
    dit logN root (twisted a n coset) i =
      ∑ k : Fin (2 ^ logN), if k.val < n then ((2 : ZMod modulus) ^ coset * root ^ i.val) ^ k.val * a k else 0 := by
  rw [dit_eq_transform logN root hlog hroot hhalf]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold twisted
  split
  · rw [mul_pow, ← pow_mul, ← pow_mul]
    ring
  · rw [mul_zero]

theorem size_eq (l : Fin 4) : CosetNTT.size l = 2 ^ logLength l := by
  fin_cases l <;> decide

private theorem order_eq (l : Fin 4) :
    orderOf (CosetNTT.root l : ZMod CosetNTT.P) = 2 ^ logLength l :=
  (CosetNTT.root_order l).trans (size_eq l)

/-- The iterative passes compute the field transform at either machine length. -/
theorem dit_transform (l : Fin 4) (v : Fin (CosetNTT.size l) → ZMod CosetNTT.P)
    (i : Fin (CosetNTT.size l)) :
    dit (logLength l) (CosetNTT.root l : ZMod CosetNTT.P)
      (fun k => v ⟨k % CosetNTT.size l, Nat.mod_lt _ (by rw [size_eq]; positivity)⟩) i =
      CosetNTT.transform l v i := by
  let w : ZMod CosetNTT.P := CosetNTT.root l
  have ho : orderOf w = 2 ^ logLength l := order_eq l
  have hn : 0 < logLength l := by fin_cases l <;> decide
  have hu : w ^ (2 ^ logLength l) = 1 := ho ▸ pow_orderOf_eq_one w
  have h₂ : (2 ^ (logLength l - 1)) * 2 = 2 ^ logLength l := by fin_cases l <;> decide
  have hsq : (w ^ (2 ^ (logLength l - 1))) ^ 2 = 1 := by rw [← pow_mul, h₂, hu]
  have hh : w ^ (2 ^ (logLength l - 1)) = -1 := by
    refine (sq_eq_one_iff.mp hsq).resolve_left fun he => ?_
    have hd := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [ho] at hd
    have hlt : 2 ^ (logLength l - 1) < 2 ^ logLength l := by fin_cases l <;> decide
    exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd (by positivity) hd)
  let j : Fin (2 ^ logLength l) := Fin.cast (size_eq l) i
  change dit (logLength l) w _ j = _
  rw [dit_eq_transform _ _ hn hu hh]
  unfold CosetNTT.transform
  refine Fintype.sum_equiv (finCongr (size_eq l).symm) _ _ fun k => ?_
  have hk : k.val < CosetNTT.size l := (size_eq l).symm ▸ k.isLt
  change w ^ (i.val * k.val) * v ⟨k.val % CosetNTT.size l, _⟩ =
    (w ^ i.val) ^ k.val * v ⟨k.val, hk⟩
  rw [pow_mul]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt hk)

/-- For a start cell, the scalar DIT result is the start used by the ideal tree. -/
theorem dit_start {l : Fin 4} (a : CosetNTT.Clip.Coef l) (x : CosetNTT.Pos l) :
    (dit (logLength l) (CosetNTT.root l : ZMod CosetNTT.P)
      (fun k => CosetNTT.Clip.twist a (CosetNTT.place x).1
        ⟨k % CosetNTT.size l, Nat.mod_lt _ (by rw [size_eq]; positivity)⟩)
      (CosetNTT.place x).2).val = (CosetNTT.Clip.start a x).val := by
  rw [dit_transform, CosetNTT.Clip.transform_val]

shrincs_block setupBlock := symRun {} (code.take 4) 0x1000#64 4

/-- Decode and execute the four table loads at any aligned code placement. -/
theorem setup_run {image : Image} {entry : Word} (hcode : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry)
    (h₀ : accessValid (s.getReg .x8) 8 = true) (h₁ : accessValid (s.getReg .x8 + 8#64) 8 = true)
    (h₂ : accessValid (s.getReg .x8 + 16#64) 8 = true) (h₃ : accessValid (s.getReg .x8 + 24#64) 8 = true) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = entry + 16#64 ∧
      RegsPreserved [.x3, .x4, .x5, .x6] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x3 = s.getMem (s.getReg .x8) ∧
      t.getReg .x4 = s.getMem (s.getReg .x8 + 8#64) ∧
      t.getReg .x5 = s.getMem (s.getReg .x8 + 16#64) ∧
      t.getReg .x6 = s.getMem (s.getReg .x8 + 24#64) := by
  have hc : CodeAt image entry (code.take 4) := by
    have h := CodeAt.sub hcode 0 4 (by rw [code_length]; decide)
    change CodeAt image (entry + 0#64) (code.take 4) at h
    simpa only [BitVec.add_zero] using h
  refine ⟨_, symRun_reloc setupBlock rfl hc s hpc (by
    simp only [Result.obligs, setupBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h₃, h₂, h₁, h₀⟩),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, rfl, rfl, rfl⟩
  rw [SymState.toState_pc]
  dsimp only [setupBlock.res, E.eval]
  exact bv_reloc_eq _ _ _ rfl

shrincs_block cursorsBlock := symRun {} ((code.drop 4).take 9) 0x1000#64 9

/-- Set up the coefficient and work cursors, saving the four transform
arguments in their loop registers before reaching the preparation pass. -/
theorem cursors_run {image : Image} {entry : Word} (hcode : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 16#64) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = entry + 52#64 ∧
      RegsPreserved [.x10, .x11, .x23, .x24, .x25, .x26, .x27, .x28, .x29] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x23 = s.getReg .x10 ∧ t.getReg .x24 = s.getReg .x11 ∧
      t.getReg .x25 = s.getReg .x12 ∧ t.getReg .x26 = s.getReg .x13 ∧
      t.getReg .x27 = 0x44000#64 ∧ t.getReg .x28 = 0x48000#64 ∧
      t.getReg .x29 = 0#64 ∧ t.getReg .x11 = s.getReg .x8 + 1432#64 ∧
      t.getReg .x10 = 0x44000#64 := by
  have hc : CodeAt image (entry + 16#64) ((code.drop 4).take 9) :=
    CodeAt.sub hcode 4 9 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc cursorsBlock rfl hc s hpc trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [SymState.toState_pc]
  dsimp only [cursorsBlock.res, E.eval]
  exact bv_reloc_off _ _ _ _ rfl

private def firstLoadCode := (code.drop 27).take 11

shrincs_block firstLoadBlock := symRun {} firstLoadCode 0x1000#64 11

/-- Load the canonical packed coefficient for coset zero and split it into
the three registers consumed by the first-coset bias stores. -/
theorem first_load {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 108#64)
    (h₀ : accessValid (s.getReg .x10) 8 = true)
    (h₁ : accessValid (s.getReg .x10 + 8#64) 8 = true)
    (h₂ : accessValid (s.getReg .x10 + 16#64) 8 = true) :
    let lo := s.getMem (s.getReg .x10)
    let mid := s.getMem (s.getReg .x10 + 8#64)
    let hi := s.getMem (s.getReg .x10 + 16#64)
    let mask := s.getReg .x3
    ∃ t, Steps image s 11 11 t ∧ t.pc = entry + 152#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x15 = lo &&& mask ∧
      t.getReg .x16 = ((mid <<< 21) ||| (lo >>> 43)) &&& mask ∧
      t.getReg .x17 = (mid >>> 22) ||| (hi <<< 42) := by
  intro lo mid hi mask
  have hcode : CodeAt image (entry + 108#64) firstLoadCode :=
    CodeAt.sub hc 27 11 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc firstLoadBlock rfl hcode s hp (by
    simp only [Result.obligs, firstLoadBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]
    exact ⟨h₂, h₁, h₀⟩),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, rfl, rfl⟩
  exact bv_reloc_off entry 108#64 4140#64 152#64 rfl


/-- Three consecutive words, used for both packed coefficients and radix limbs. -/
def cell (s : MachineState) (a : Word) : Word × Word × Word :=
  (s.getMem a, s.getMem (a + 8#64), s.getMem (a + 16#64))

/-- Interpret the memory words of a prepared cell as its loose limbs. -/
def cellLimbs (s : MachineState) (a : Word) : Words :=
  let w := cell s a
  (w.1.toNat, w.2.1.toNat, w.2.2.toNat)

theorem cell_preserved {ranges : List (Nat × Nat)} {s t : MachineState}
    {a : Nat} (ha : a + 24 ≤ MEMORY_BYTES) (hf : MemEqOutside ranges s t)
    (hout : ∀ p ∈ ranges, a + 24 ≤ p.1 ∨ p.2 ≤ a) :
    cell t (BitVec.ofNat 64 a) = cell s (BitVec.ofNat 64 a) := by
  have word (i : Nat) (hi : i < 24) : t.getMem (BitVec.ofNat 64 (a + i)) =
      s.getMem (BitVec.ofNat 64 (a + i)) := by
    apply hf
    intro p hp
    have h := hout p hp
    rw [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at ha; omega)]
    omega
  have h₀ := word 0 (by decide)
  rw [Nat.add_zero] at h₀
  simp only [cell, bv_ofNat_add, h₀, word 8 (by decide), word 16 (by decide)]

private theorem access_word {a off : Nat} (ha : a % 8 = 0) (ho : off % 8 = 0)
    (hb : a + off + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 off) 8 = true := by
  rw [bv_ofNat_add]
  apply accessValid_of_nat
  · rw [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at hb; omega)]
    exact hb
  · rw [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at hb; omega)]
    omega

/-- Signed loads from a center pointer may wrap once in the 64-bit addition. -/
private theorem access_center {a off : Nat} (ha : a % 8 = 0) (ho : off % 8 = 0)
    (hb : a + off + 8 ≤ MEMORY_BYTES ∨
      (2^64 ≤ a + off ∧ a + off + 8 ≤ 2^64 + MEMORY_BYTES)) :
    accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 off) 8 = true := by
  rw [bv_ofNat_add]
  apply accessValid_of_nat <;> rw [BitVec.toNat_ofNat] <;> unfold MEMORY_BYTES at * <;> omega

private theorem cells_ne {a b i j : Nat} (ha : a + i < 2 ^ 64) (hb : b + j < 2 ^ 64)
    (hne : a + i ≠ b + j) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 b + BitVec.ofNat 64 j := by
  intro h
  apply hne
  rw [bv_ofNat_add, bv_ofNat_add, ← BitVec.toNat_inj,
    bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at h
  exact h

private theorem cell_frame {st : SymState} (s : MachineState) (pc : Word) (r : Reg)
    {a : Nat} (hr : s.getReg r = BitVec.ofNat 64 a) (ha : a + 24 ≤ MEMORY_BYTES)
    (hmem : ∀ kv ∈ st.mem, ∃ i < 24, kv.1 = ⟨some (.reg r), BitVec.ofNat 64 i⟩) :
    MemEqOutside [(a, a + 24)] s (st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hk b hb
  obtain ⟨i, hi, he⟩ := hmem kv hk
  have h := hb _ (List.mem_cons_self ..)
  rw [he]
  simp only [Addr.eval, E.eval, hr, bv_ofNat_add]
  rintro rfl
  rw [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at ha; omega)] at h
  simp only at h
  omega

private theorem read_cell_word {cfg : Config} (st : SymState) (s : MachineState)
    (pc : Word) (r : Reg) (off : Word) {v : E} {os : List Oblig}
    (h : readMem cfg ⟨some (.reg r), off⟩ st.mem = some (v, os))
    (ho : Oblig.all s os := by simp [Oblig.all]) :
    (st.toState s pc).getMem (s.getReg r + off) = v.eval s := by
  rw [SymState.toState_getMem]
  exact readMem_sound h s ((Oblig.all_iff s os).mp ho)

private def firstBiasCode := (code.drop 38).take 9

shrincs_block firstBiasBlock := symRun { noAlias := true } firstBiasCode 0x1000#64 9

/-- Add the three bias limbs to the first coset's coefficient and store them
at the current bit-reversed work address. -/
theorem first_bias {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 152#64) {table dst : Nat}
    (ht : s.getReg .x8 = BitVec.ofNat 64 table) (hd : s.getReg .x9 = BitVec.ofNat 64 dst)
    (hta : table % 8 = 0) (hda : dst % 8 = 0)
    (htb : table + 56 ≤ MEMORY_BYTES) (hdb : dst + 24 ≤ MEMORY_BYTES)
    (hsep : dst + 24 ≤ table + 32 ∨ table + 56 ≤ dst) :
    ∃ t, Steps image s 9 9 t ∧ t.pc = entry + 188#64 ∧ RegsPreserved [.x12] s t ∧
      cell t (s.getReg .x9) =
        (s.getMem (s.getReg .x8 + 32#64) + s.getReg .x15,
         s.getMem (s.getReg .x8 + 40#64) + s.getReg .x16,
         s.getMem (s.getReg .x8 + 48#64) + s.getReg .x17) ∧
      MemEqOutside [(dst, dst + 24)] s t := by
  have hcode : CodeAt image (entry + 152#64) firstBiasCode :=
    CodeAt.sub hc 38 9 (by rw [code_length]; decide)
  have run := symRun_reloc firstBiasBlock rfl hcode s hpc (by
    simp only [Result.obligs, firstBiasBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht, hd]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega
                  | apply cells_ne <;> (simp only [MEMORY_BYTES] at htb hdb; omega))
  let pc := firstBiasBlock.res.pc.eval s + (entry + 152#64 - 0x1000#64)
  let t := firstBiasBlock.res.st.toState s pc
  refine ⟨t, run, bv_reloc_off entry 152#64 4132#64 188#64 rfl, SymState.regsPreserved rfl s pc, ?_, ?_⟩
  · unfold cell
    have read₀ := read_cell_word (cfg := {}) firstBiasBlock.res.st s pc .x9 0#64
      (v := .bin .add (.ld (.bin .add (.reg .x8) (.c 32#64))) (.reg .x15)) rfl
    have read₁ := read_cell_word (cfg := {}) firstBiasBlock.res.st s pc .x9 8#64
      (v := .bin .add (.ld (.bin .add (.reg .x8) (.c 40#64))) (.reg .x16)) rfl
    have read₂ := read_cell_word (cfg := {}) firstBiasBlock.res.st s pc .x9 16#64
      (v := .bin .add (.ld (.bin .add (.reg .x8) (.c 48#64))) (.reg .x17)) rfl
    simp only [t, E.eval, BinOp.eval, BitVec.add_zero] at read₀ read₁ read₂ ⊢
    rw [read₀, read₁, read₂]
  · apply cell_frame s pc .x9 hd hdb
    intro kv hk
    simp only [firstBiasBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨16, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩


private def seedBiasCode := (code.drop 19).take 6

shrincs_block seedBiasBlock := symRun { noAlias := true } seedBiasCode 0x1000#64 6

/-- The padding path and the later-coset path initialize the same three
limbs. The former represents zero and the latter seeds the twist butterfly. -/
theorem seed_bias {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (word : Nat) (hw : word = 19 ∨ word = 57)
    (hpc : s.pc = entry + BitVec.ofNat 64 (4 * word)) {table dst : Nat}
    (ht : s.getReg .x8 = BitVec.ofNat 64 table) (hd : s.getReg .x9 = BitVec.ofNat 64 dst)
    (hta : table % 8 = 0) (hda : dst % 8 = 0)
    (htb : table + 56 ≤ MEMORY_BYTES) (hdb : dst + 24 ≤ MEMORY_BYTES)
    (hsep : dst + 24 ≤ table + 32 ∨ table + 56 ≤ dst) :
    ∃ t, Steps image s 6 6 t ∧ t.pc = entry + BitVec.ofNat 64 (4 * (word + 6)) ∧
      RegsPreserved [.x12] s t ∧
      cell t (s.getReg .x9) = cell s (s.getReg .x8 + 32#64) ∧
      MemEqOutside [(dst, dst + 24)] s t := by
  let start := entry + BitVec.ofNat 64 (4 * word)
  have hcode : CodeAt image start seedBiasCode := by
    rcases hw with rfl | rfl
    · exact CodeAt.sub hc 19 6 (by rw [code_length]; decide)
    · exact CodeAt.sub hc 57 6 (by rw [code_length]; decide)
  have run := symRun_reloc seedBiasBlock rfl hcode s hpc (by
    simp only [Result.obligs, seedBiasBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht, hd]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega
                  | apply cells_ne <;> (simp only [MEMORY_BYTES] at htb hdb; omega))
  let pc := seedBiasBlock.res.pc.eval s + (start - 0x1000#64)
  let t := seedBiasBlock.res.st.toState s pc
  refine ⟨t, run, ?_, SymState.regsPreserved rfl s pc, ?_, ?_⟩
  · have hp : t.pc = start + 24#64 := bv_reloc_eq start 4120#64 24#64 rfl
    rw [hp]
    simp only [start, BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]
  · unfold cell
    have read₀ := read_cell_word (cfg := {}) seedBiasBlock.res.st s pc .x9 0#64
      (v := .ld (.bin .add (.reg .x8) (.c 32#64))) rfl
    have read₁ := read_cell_word (cfg := {}) seedBiasBlock.res.st s pc .x9 8#64
      (v := .ld (.bin .add (.reg .x8) (.c 40#64))) rfl
    have read₂ := read_cell_word (cfg := {}) seedBiasBlock.res.st s pc .x9 16#64
      (v := .ld (.bin .add (.reg .x8) (.c 48#64))) rfl
    simp only [t, E.eval, BinOp.eval, BitVec.add_zero] at read₀ read₁ read₂ ⊢
    rw [read₀, read₁, read₂]
    simp only [BitVec.add_assoc]
    rfl
  · apply cell_frame s pc .x9 hd hdb
    intro kv hk
    simp only [seedBiasBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨16, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩

private def copybackCode := (code.drop 47).take 10

shrincs_block copybackBlock := symRun { noAlias := true } copybackCode 0x1000#64 10

/-- Preserve the prepared cell for the next coset and advance the
coefficient, twist-table and remaining-count cursors. -/
theorem copyback {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 188#64) {src dst : Nat}
    (hs : s.getReg .x9 = BitVec.ofNat 64 src) (hd : s.getReg .x10 = BitVec.ofNat 64 dst)
    (hsa : src % 8 = 0) (hda : dst % 8 = 0)
    (hsb : src + 24 ≤ MEMORY_BYTES) (hdb : dst + 24 ≤ MEMORY_BYTES)
    (hsep : dst + 24 ≤ src ∨ src + 24 ≤ dst) :
    ∃ t, Steps image s 10 10 t ∧ t.pc = entry + 252#64 ∧
      RegsPreserved [.x10, .x11, .x12, .x24] s t ∧
      cell t (s.getReg .x10) = cell s (s.getReg .x9) ∧
      MemEqOutside [(dst, dst + 24)] s t ∧
      t.getReg .x10 = s.getReg .x10 + 24#64 ∧
      t.getReg .x11 = s.getReg .x11 + 32#64 ∧
      t.getReg .x24 = s.getReg .x24 - 1#64 := by
  have hcode : CodeAt image (entry + 188#64) copybackCode :=
    CodeAt.sub hc 47 10 (by rw [code_length]; decide)
  have run := symRun_reloc copybackBlock rfl hcode s hpc (by
    simp only [Result.obligs, copybackBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs, hd]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega
                  | apply cells_ne <;> (simp only [MEMORY_BYTES] at hsb hdb; omega))
  let pc := copybackBlock.res.pc.eval s + (entry + 188#64 - 0x1000#64)
  let t := copybackBlock.res.st.toState s pc
  refine ⟨t, run, bv_reloc_off entry 188#64 4160#64 252#64 rfl,
    SymState.regsPreserved rfl s pc, ?_, ?_, rfl, rfl, ?_⟩
  · unfold cell
    have read₀ := read_cell_word (cfg := {}) copybackBlock.res.st s pc .x10 0#64
      (v := .ld (.reg .x9)) rfl
    have read₁ := read_cell_word (cfg := {}) copybackBlock.res.st s pc .x10 8#64
      (v := .ld (.bin .add (.reg .x9) (.c 8#64))) rfl
    have read₂ := read_cell_word (cfg := {}) copybackBlock.res.st s pc .x10 16#64
      (v := .ld (.bin .add (.reg .x9) (.c 16#64))) rfl
    simp only [t, E.eval, BinOp.eval, BitVec.add_zero] at read₀ read₁ read₂ ⊢
    rw [read₀, read₁, read₂]
  · apply cell_frame s pc .x10 hd hdb
    intro kv hk
    simp only [copybackBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨16, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  · rw [BitVec.sub_eq_add_neg]
    rfl


private def prepAddressCode := (code.drop 13).take 5
private def prepCosetCode := (code.drop 18).take 1

shrincs_block prepAddressBlock := symRun {} prepAddressCode 0x1000#64 5
shrincs_block prepCosetBlock := symRun {} prepCosetCode 0x1000#64 1

/-- Select the work cell and test whether the coefficient list is exhausted. -/
theorem prep_address {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 52#64) (i : Nat)
    (hi : s.getReg .x29 = BitVec.ofNat 64 i) (hbase : s.getReg .x28 = 0x48000#64) :
    ∃ t, Steps image s 5 5 t ∧
      t.pc = (if s.getReg .x24 = 0#64 then entry + 228#64 else entry + 72#64) ∧
      RegsPreserved [.x9, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x9 = BitVec.ofNat 64 (0x48000 + 24 * i) := by
  have hcode : CodeAt image (entry + 52#64) prepAddressCode :=
    CodeAt.sub hc 13 5 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc prepAddressBlock rfl hcode s hpc trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · rw [SymState.toState_pc]
    simp only [prepAddressBlock.res, E.eval, CmpOp.eval, beq_iff_eq]
    split_ifs
    · exact bv_reloc_off entry 52#64 4272#64 228#64 rfl
    · exact bv_reloc_off entry 52#64 4116#64 72#64 rfl
  · simp only [SymState.toState_getReg, prepAddressBlock.res, RegFile.get,
      E.eval, BinOp.eval, hi, hbase]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    simp only [show (3 % (2 ^ 64) % 64 : Nat) = 3 by decide,
      show (1 % (2 ^ 64) % 64 : Nat) = 1 by decide]
    omega

/-- With a coefficient available, coset zero reads the packed input and all
subsequent cosets enter the shared bias and twist path. -/
theorem prep_coset {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 72#64) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if s.getReg .x25 = 0#64 then entry + 108#64 else entry + 76#64) ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hcode : CodeAt image (entry + 72#64) prepCosetCode :=
    CodeAt.sub hc 18 1 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc prepCosetBlock rfl hcode s hpc trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  rw [SymState.toState_pc]
  simp only [prepCosetBlock.res, E.eval, CmpOp.eval, beq_iff_eq]
  split_ifs
  · exact bv_reloc_off entry 72#64 4132#64 108#64 rfl
  · exact bv_reloc_off entry 72#64 4100#64 76#64 rfl

/-- Bias limbs read by both coefficient initialization paths. -/
def biasWords : Words :=
  (64 * radix - 64 * correction, 64 * radix - 64, 64 * high - 64)

/-- The first coset stores a redundant representation of the canonical
coefficient. Adding the bias neither wraps a limb nor changes the residue. -/
theorem first_bias_value {x : Nat} (hx : x < modulus) :
    let a := radixWords x
    let w : Words := ((BitVec.ofNat 64 biasWords.1 + BitVec.ofNat 64 a.1).toNat,
      (BitVec.ofNat 64 biasWords.2.1 + BitVec.ofNat 64 a.2.1).toNat,
      (BitVec.ofNat 64 biasWords.2.2 + BitVec.ofNat 64 a.2.2).toNat)
    radixValue w = x + 64 * modulus ∧ w.1 < 128 * radix ∧
      w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix := by
  have h0 : (radixWords x).1 < radix := Nat.mod_lt _ (by decide)
  have h1 : (radixWords x).2.1 < radix := Nat.mod_lt _ (by decide)
  have h2 : (radixWords x).2.2 < high := by
    change x / radix ^ 2 < high
    apply (Nat.div_lt_iff_lt_mul (by decide)).2
    exact hx.trans (by decide)
  have hsplit : radixValue (radixWords x) = x := by
    unfold radixValue radixWords
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    have a := Nat.mod_add_div x radix
    have b := Nat.mod_add_div (x / radix) radix
    rw [mul_assoc, Nat.add_assoc, ← mul_add, b, a]
  dsimp only
  rw [bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
  have hw (b a : Nat) (hb : b < 64 * radix) (ha : a < radix) :
      (BitVec.ofNat 64 (b + a)).toNat = b + a :=
    bv_ofNat_toNat_of_lt (by
      have hcap : 65 * radix < 2 ^ 64 := by decide
      omega)
  have htop : high < radix := by decide
  rw [hw _ _ (by decide) h0, hw _ _ (by decide) h1, hw _ _ (by decide) (h2.trans htop)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hb : radixValue biasWords = 64 * modulus := bias_value
    calc
      _ = radixValue (radixWords x) + radixValue biasWords := by
        simp only [radixValue]
        ring
      _ = _ := by rw [hsplit, hb]
  · exact (Nat.add_lt_add (show biasWords.1 < 64 * radix by decide) h0).trans (by decide)
  · exact (Nat.add_lt_add (show biasWords.2.1 < 64 * radix by decide) h1).trans (by decide)
  · exact (Nat.add_lt_add (show biasWords.2.2 < 64 * radix by decide) h2).trans (by decide)


/-- Normalization uses the reciprocal rounded up by the instruction
immediately before the loop. The carried high limb is in this range. -/
theorem normalize_quotient {h : Nat} (hh : h < 129 * radix) :
    (h / 2 ^ 35 * (2 ^ 64 / 135 + 1)) / 2 ^ 64 = h / high := by
  change h < 1134695999864832 at hh
  change h / 34359738368 * 136642548694144827 / 18446744073709551616 =
    h / 4638564679680
  omega

/-- Once carries have been propagated, the first quotient leaves less than
twice the modulus. The final carry test determines the one remaining
subtraction and gives the canonical field element. -/
theorem normalize_reduce {lo mid hi : Nat}
    (hl : lo < radix) (hm : mid < radix) (hh : hi < 129 * radix) :
    let q := hi / 2 ^ 35 * (2 ^ 64 / 135 + 1) / 2 ^ 64
    let low := lo + q * correction
    let top := hi - q * high
    let subtract := high ≤ top + (mid + (low + correction) / radix) / radix
    let rem := radixValue (low, mid, top)
    (if subtract then rem - modulus else rem) = radixValue (lo, mid, hi) % modulus := by
  dsimp only
  rw [normalize_quotient hh]
  let q := hi / high
  let low := lo + q * correction
  let top := hi - q * high
  let rem := radixValue (low, mid, top)
  have he : top = hi % high := by
    dsimp only [top, q]
    rw [mul_comm (hi / high) high, ← Nat.mod_eq_sub_mul_div]
  have ht : top < high := he ▸ Nat.mod_lt hi (by decide)
  have hq : q ≤ 244 := by
    have hq' : hi / high < 245 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < high)).2 (hh.trans (by decide))
    change hi / high ≤ 244
    omega
  have hd : hi = top + q * high := by
    rw [he, mul_comm q high, Nat.mod_add_div]
  have hid : radixValue (lo, mid, hi) = rem + q * modulus := by
    change lo + radix * mid + radix ^ 2 * hi =
      (lo + q * correction + radix * mid + radix ^ 2 * top) + q * modulus
    have e : modulus + correction = radix ^ 2 * high := by decide
    calc
      _ = lo + radix * mid + radix ^ 2 * (top + q * high) := by
        exact congrArg (fun k => lo + radix * mid + radix ^ 2 * k) hd
      _ = (lo + q * correction + radix * mid + radix ^ 2 * top) + q * modulus := by
        rw [mul_add, ← mul_assoc, mul_comm (radix ^ 2) q, mul_assoc, ← e]
        ring
  have hr : rem < 2 * modulus := by
    dsimp only [rem, radixValue, low]
    norm_num [radix, high, correction, modulus] at hl hm ht ⊢
    omega
  have test : (high ≤ top + (mid + (low + correction) / radix) / radix) ↔ modulus ≤ rem := by
    have div₀ : (low + correction + radix * mid) / radix =
        mid + (low + correction) / radix := by
      rw [Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
    have div₁ : (rem + correction) / (radix ^ 2) =
        top + (mid + (low + correction) / radix) / radix := by
      unfold rem radixValue
      change (low + radix * mid + radix ^ 2 * top + correction) / radix ^ 2 = _
      rw [show low + radix * mid + radix ^ 2 * top + correction =
          (low + correction + radix * mid) + radix ^ 2 * top by ring,
        Nat.add_mul_div_left _ _ (by decide), pow_two, ← Nat.div_div_eq_div_mul, div₀, Nat.add_comm]
    rw [← div₁, Nat.le_div_iff_mul_le (by decide)]
    have hb : high * radix ^ 2 = modulus + correction := by decide
    rw [hb]
    omega
  change (if high ≤ top + (mid + (low + correction) / radix) / radix then rem - modulus else rem) =
    radixValue (lo, mid, hi) % modulus
  rw [hid, Nat.add_mul_mod_self_right]
  split_ifs with h
  · have hge := test.mp h
    have heq : rem = rem - modulus + modulus := by omega
    conv_rhs => rw [heq]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by have hlt := mt test.mpr h; omega)).symm


/-- Increment a bit-reversed index. The count includes the final
zero-mask iteration when the carry runs past the last bit. -/
def reverseAdvance : Nat → Nat → Nat × Nat
  | 0, r => (r, 1)
  | m + 1, r =>
    if r < 2 ^ m then (r + 2 ^ m, 1)
    else let v := reverseAdvance m (r - 2 ^ m); (v.1, v.2 + 1)

theorem reverseIndex_lt (m i : Nat) : CosetNTT.reverseIndex m i < 2 ^ m := by
  induction m generalizing i with
  | zero => change 0 < 1; decide
  | succ m ih =>
    rw [CosetNTT.reverseIndex, pow_succ]
    have h := ih (i / 2)
    have hbit : i % 2 = 0 ∨ i % 2 = 1 := by omega
    rcases hbit with he | he <;> rw [he] <;> omega

/-- The cursor order used by the machine is the reverse permutation
expected by the scalar DIT passes. -/
theorem reverseAdvance_index (m i : Nat) (hi : i < 2 ^ m) :
    (reverseAdvance m (CosetNTT.reverseIndex m i)).1 =
      CosetNTT.reverseIndex m ((i + 1) % 2 ^ m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    have hj : i / 2 < 2 ^ m := by rw [hpow] at hi; omega
    have hr := reverseIndex_lt m (i / 2)
    rw [CosetNTT.reverseIndex, hpow, reverseAdvance]
    by_cases h : i % 2 = 0
    · have hlt : i + 1 < 2 * 2 ^ m := by rw [hpow] at hi; omega
      rw [h, zero_mul, zero_add, if_pos hr, Nat.mod_eq_of_lt hlt, CosetNTT.reverseIndex,
        show (i + 1) % 2 = 1 by omega, one_mul, show (i + 1) / 2 = i / 2 by omega, Nat.add_comm]
    · have he : i % 2 = 1 := by omega
      rw [he, one_mul, if_neg (by omega), show 2 ^ m + CosetNTT.reverseIndex m (i / 2) - 2 ^ m =
        CosetNTT.reverseIndex m (i / 2) by omega]
      change (reverseAdvance m (CosetNTT.reverseIndex m (i / 2))).1 = _
      rw [ih _ hj, show i + 1 = 2 * (i / 2 + 1) by omega, Nat.mul_mod_mul_left,
        CosetNTT.reverseIndex, Nat.mul_mod_right, zero_mul, zero_add,
        Nat.mul_div_cancel_left _ (by decide)]

private theorem reverse_toggle {m r : Nat} (hr : r < 2 ^ (m + 1)) :
    let b := 2 ^ m
    (r ^^^ b) = (if r < b then r + b else r - b) ∧
      ((r ^^^ b) &&& b) = (if r < b then b else 0) := by
  let b := 2 ^ m
  have hb : 0 < b := by positivity
  have hr' : r < 2 * b := by simpa only [b, pow_succ, mul_comm] using hr
  let z := r ^^^ b
  have hzmod : z % b = r % b := by
    dsimp only [z, b]
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have hzdiv : z / b = r / b ^^^ 1 := by
    dsimp only [z, b]
    rw [Nat.xor_div_two_pow, Nat.div_self (by positivity)]
  have ha (v : Nat) : (v &&& b) = b * ((v / b) &&& 1) := by
    have em : (v &&& b) % b = 0 := by
      dsimp only [b]
      rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
    have ed : (v &&& b) / b = (v / b) &&& 1 := by
      dsimp only [b]
      rw [Nat.and_div_two_pow, Nat.div_self (by positivity)]
    have e := Nat.mod_add_div (v &&& b) b
    simpa only [em, ed, zero_add] using e.symm
  have hsum := Nat.mod_add_div z b
  by_cases h : r < b
  · have hd : r / b = 0 := Nat.div_eq_of_lt h
    rw [hd, show 0 ^^^ 1 = 1 by decide] at hzdiv
    rw [hzmod, hzdiv, Nat.mod_eq_of_lt h, mul_one] at hsum
    change z = (if r < b then r + b else r - b) ∧
      (z &&& b) = (if r < b then b else 0)
    rw [if_pos h, if_pos h, ha, hzdiv]
    exact ⟨hsum.symm, by simp⟩
  · have hd : r / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hd, show 1 ^^^ 1 = 0 by decide] at hzdiv
    have e := Nat.mod_add_div r b
    rw [hd, mul_one] at e
    rw [hzmod, hzdiv, mul_zero, Nat.add_zero] at hsum
    change z = (if r < b then r + b else r - b) ∧
      (z &&& b) = (if r < b then b else 0)
    rw [if_neg h, if_neg h, ha, hzdiv]
    exact ⟨by omega, by simp⟩


private def reverseCode := (code.drop 64).take 4

shrincs_block reverseBlock := symRun {} reverseCode 0x1000#64 4

private theorem reverse_step {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 256#64) :
    let k := (s.getReg .x30).toNat / 2
    let r := (s.getReg .x29).toNat ^^^ k
    ∃ t, Steps image s 4 4 t ∧
      t.pc = (if r &&& k < k then entry + 256#64 else entry + 272#64) ∧
      RegsPreserved [.x12, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x29).toNat = r ∧ (t.getReg .x30).toNat = k := by
  have hcode : CodeAt image (entry + 256#64) reverseCode :=
    CodeAt.sub hc 64 4 (by rw [code_length]; decide)
  have shr : ((s.getReg .x30) >>> 1).toNat = (s.getReg .x30).toNat / 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  refine ⟨_, symRun_reloc reverseBlock rfl hcode s hpc trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_⟩
  · rw [SymState.toState_pc]
    simp only [reverseBlock.res, E.eval, BinOp.eval, show (1#64 : Word).toNat % 64 = 1 by rfl,
      CmpOp.eval, BitVec.ult, decide_eq_true_eq, BitVec.toNat_and, BitVec.toNat_xor, shr]
    split_ifs
    · exact bv_reloc_off entry 256#64 4096#64 256#64 rfl
    · exact bv_reloc_off entry 256#64 4112#64 272#64 rfl
  · simp only [SymState.toState_getReg, reverseBlock.res, RegFile.get, E.eval, BinOp.eval,
      show (1#64 : Word).toNat % 64 = 1 by rfl, BitVec.toNat_xor, shr]
  · exact shr

/-- All passes of the reverse-carry loop, with the exact instruction count. -/
theorem reverse_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (m r : Nat) (hr : r < 2 ^ m) (s : MachineState) (hpc : s.pc = entry + 256#64)
    (hi : (s.getReg .x29).toNat = r) (hk : (s.getReg .x30).toNat = 2 ^ m) :
    let v := reverseAdvance m r
    ∃ t, Steps image s (4 * v.2) (4 * v.2) t ∧ t.pc = entry + 272#64 ∧
      RegsPreserved [.x12, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x29).toNat = v.1 := by
  induction m generalizing r s with
  | zero =>
    obtain ⟨t, st, tp, tr, tm, ti, -⟩ := reverse_step hc s hpc
    simp only [reverseAdvance, hi, hk, pow_zero, show (1 / 2 : Nat) = 0 by decide,
      Nat.xor_zero, Nat.and_zero, lt_self_iff_false, if_false] at tp ti ⊢
    exact ⟨t, st, tp, tr, tm, ti⟩
  | succ m ih =>
    obtain ⟨u, su, up, ur, um, ui, uk⟩ := reverse_step hc s hpc
    have e : 2 ^ (m + 1) / 2 = 2 ^ m := by rw [pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [hk, e] at up ui uk
    rw [hi] at up ui
    obtain ⟨hx, ha⟩ := reverse_toggle hr
    by_cases h : r < 2 ^ m
    · rw [hx, if_pos h] at ui
      rw [ha, if_pos h, if_neg (Nat.lt_irrefl _)] at up
      simpa only [reverseAdvance, if_pos h] using
        (show ∃ t, Steps image s 4 4 t ∧ t.pc = entry + 272#64 ∧
          RegsPreserved [.x12, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
          (t.getReg .x29).toNat = r + 2 ^ m from ⟨u, su, up, ur, um, ui⟩)
    · rw [hx, if_neg h] at ui
      rw [ha, if_neg h, if_pos (by positivity : 0 < 2 ^ m)] at up
      have hb : r - 2 ^ m < 2 ^ m := by rw [pow_succ] at hr; omega
      obtain ⟨t, st, tp, tr, tm, ti⟩ := ih _ hb u up ui uk
      simp only [reverseAdvance, if_neg h]
      refine ⟨t, (su.trans st).of_eq (by omega) (by omega), tp,
        ur.trans tr (fun _ x => x) (fun _ x => x), fun a => (tm a).trans (um a), ti⟩

private def advanceCode := (code.drop 63).take 1
private def reverseDoneCode := (code.drop 68).take 1

shrincs_block advanceBlock := symRun {} advanceCode 0x1000#64 1
shrincs_block reverseDoneBlock := symRun {} reverseDoneCode 0x1000#64 1

/-- After a preparation cell, advance to the next bit-reversed index or
fall through to the transform stage setup when the permutation wraps. -/
theorem advance_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (m i : Nat) (hi : i < 2 ^ m) (s : MachineState) (hpc : s.pc = entry + 252#64)
    (hn : (s.getReg .x23).toNat = 2 ^ m)
    (hidx : (s.getReg .x29).toNat = CosetNTT.reverseIndex m i) :
    let count := (reverseAdvance m (CosetNTT.reverseIndex m i)).2
    let idx := CosetNTT.reverseIndex m ((i + 1) % 2 ^ m)
    ∃ t, Steps image s (4 * count + 2) (4 * count + 2) t ∧
      t.pc = (if idx = 0 then entry + 276#64 else entry + 52#64) ∧
      RegsPreserved [.x12, .x29, .x30] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x29).toNat = idx := by
  have hstart : CodeAt image (entry + 252#64) advanceCode :=
    CodeAt.sub hc 63 1 (by rw [code_length]; decide)
  have su := symRun_reloc advanceBlock rfl hstart s hpc trivial
  let u := advanceBlock.res.st.toState s (advanceBlock.res.pc.eval s + (entry + 252#64 - 0x1000#64))
  change Steps image s 1 1 u at su
  have up : u.pc = entry + 256#64 := bv_reloc_off entry 252#64 4100#64 256#64 rfl
  have ui : (u.getReg .x29).toNat = CosetNTT.reverseIndex m i := hidx
  have uk : (u.getReg .x30).toNat = 2 ^ m := hn
  obtain ⟨v, uv, vp, vr, vm, vi⟩ :=
    reverse_run hc m _ (reverseIndex_lt _ _) u up ui uk
  rw [reverseAdvance_index m i hi] at vi
  have hdone : CodeAt image (entry + 272#64) reverseDoneCode :=
    CodeAt.sub hc 68 1 (by rw [code_length]; decide)
  have vt := symRun_reloc reverseDoneBlock rfl hdone v vp trivial
  let t := reverseDoneBlock.res.st.toState v
    (reverseDoneBlock.res.pc.eval v + (entry + 272#64 - 0x1000#64))
  change Steps image v 1 1 t at vt
  have ur : RegsPreserved [.x12, .x29, .x30] s u := SymState.regsPreserved rfl s _
  have tr : RegsPreserved [.x12, .x29, .x30] v t := SymState.regsPreserved rfl v _
  refine ⟨t, (su.trans (uv.trans vt)).of_eq (by omega) (by omega),
    ?_, ur.trans (vr.trans tr (fun _ x => x) (fun _ x => x)) (fun _ x => x) (fun _ x => x),
    fun a => (SymState.memEq_of_nil rfl v _ a).trans
      ((vm a).trans (SymState.memEq_of_nil rfl s _ a)), vi⟩
  dsimp only [t, SymState.toState_pc]
  have ez : v.getReg .x29 = 0#64 ↔ CosetNTT.reverseIndex m ((i + 1) % 2 ^ m) = 0 := by
    rw [← BitVec.toNat_inj, vi]
    rfl
  simp only [reverseDoneBlock.res, E.eval, CmpOp.eval, bne_iff_ne, ne_eq, ez]
  split_ifs
  · exact bv_reloc_off entry 272#64 4100#64 276#64 rfl
  · exact bv_reloc_off entry 272#64 3876#64 52#64 rfl

/-- Propagate the two radix carries before reduction, preserving the
represented integer even when the incoming limbs are loose. -/
def carryLimbs (w : Words) : Words :=
  let mid := w.2.1 + w.1 / radix
  (w.1 % radix, mid % radix, w.2.2 + mid / radix)

theorem carryLimbs_value (w : Words) : radixValue (carryLimbs w) = radixValue w := by
  let mid := w.2.1 + w.1 / radix
  have hm := Nat.mod_add_div mid radix
  have hl := Nat.mod_add_div w.1 radix
  change w.1 % radix + radix * (mid % radix) + radix ^ 2 * (w.2.2 + mid / radix) =
    w.1 + radix * w.2.1 + radix ^ 2 * w.2.2
  calc
    _ = w.1 % radix + radix * (mid % radix + radix * (mid / radix)) +
        radix ^ 2 * w.2.2 := by ring
    _ = _ := by
      rw [hm]
      simp only [mid, mul_add]
      rw [← Nat.add_assoc, add_right_comm (w.1 % radix) (radix * w.2.1), hl]

private theorem word_shr_nat (x : Word) (k : Nat) : (x >>> k).toNat = x.toNat / 2 ^ k :=
  (BitVec.toNat_ushiftRight x k).trans (Nat.shiftRight_eq_div_pow ..)

private theorem carry_words (a b c mask : Word) (hm : mask = BitVec.ofNat 64 (radix - 1))
    (ha : a.toNat < 128 * radix) (hb : b.toNat < 128 * radix) (hc : c.toNat < 128 * radix) :
    let m := b + (a >>> 43)
    let w := carryLimbs (a.toNat, b.toNat, c.toNat)
    (a &&& mask).toNat = w.1 ∧ (m &&& mask).toNat = w.2.1 ∧
      (c + (m >>> 43)).toNat = w.2.2 ∧ w.2.2 < 129 * radix := by
  let mid := b.toNat + a.toNat / radix
  let top := c.toNat + mid / radix
  have hmid : mid < 129 * radix := by
    change b.toNat + a.toNat / 8796093022208 < 129 * 8796093022208
    change a.toNat < 128 * 8796093022208 at ha
    change b.toNat < 128 * 8796093022208 at hb
    omega
  have htop : top < 129 * radix := by
    change c.toNat + mid / 8796093022208 < 129 * 8796093022208
    change mid < 129 * 8796093022208 at hmid
    change c.toNat < 128 * 8796093022208 at hc
    omega
  have hcap : 129 * radix < 2 ^ 64 := by decide
  have em : (b + (a >>> 43)).toNat = mid := by
    rw [BitVec.toNat_add, word_shr_nat, Nat.mod_eq_of_lt (hmid.trans hcap)]
  have eh : (c + ((b + (a >>> 43)) >>> 43)).toNat = top := by
    rw [BitVec.toNat_add, word_shr_nat, em, Nat.mod_eq_of_lt (htop.trans hcap)]
  have masked (x : Word) : (x &&& mask).toNat = x.toNat % radix := by
    rw [hm, BitVec.toNat_and, bv_ofNat_toNat_of_lt (by decide), Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨masked a, (masked _).trans (congrArg (· % radix) em), eh, htop⟩

private def normalizeCarryCode := (code.drop normalizeWord).take 11

shrincs_block normalizeCarryBlock := symRun {} normalizeCarryCode 0x1000#64 11

/-- Load a loose cell, execute both carries and compute its exact first
reduction quotient with the rounded-up reciprocal. This ends before the
two quotient products and the conditional subtraction. -/
theorem normalize_carry_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 376#64) {addr : Nat}
    (haddr : s.getReg .x28 = BitVec.ofNat 64 addr) (ha : addr % 8 = 0)
    (hb : addr + 24 ≤ MEMORY_BYTES)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hr : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135 + 1))
    (hl : (cellLimbs s (s.getReg .x28)).1 < 128 * radix)
    (hmid : (cellLimbs s (s.getReg .x28)).2.1 < 128 * radix)
    (hh : (cellLimbs s (s.getReg .x28)).2.2 < 128 * radix) :
    let w := carryLimbs (cellLimbs s (s.getReg .x28))
    ∃ t, Steps image s 11 14 t ∧ t.pc = entry + 420#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x12).toNat = w.1 ∧ (t.getReg .x13).toNat = w.2.1 ∧
      (t.getReg .x14).toNat = w.2.2 ∧ (t.getReg .x15).toNat = w.2.2 / high ∧
      w.2.2 < 129 * radix := by
  have hcode : CodeAt image (entry + 376#64) normalizeCarryCode :=
    CodeAt.sub hc 94 11 (by rw [code_length]; decide)
  have run := symRun_reloc normalizeCarryBlock rfl hcode s hpc (by
    simp only [Result.obligs, normalizeCarryBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, haddr]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega)
  let a := s.getMem (s.getReg .x28)
  let b := s.getMem (s.getReg .x28 + 8#64)
  let c := s.getMem (s.getReg .x28 + 16#64)
  let w := carryLimbs (a.toNat, b.toNat, c.toNat)
  obtain ⟨e₀, e₁, e₂, hw⟩ := carry_words a b c (s.getReg .x3) hm hl hmid hh
  let pc := normalizeCarryBlock.res.pc.eval s + (entry + 376#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 376#64 4140#64 420#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, e₀, e₁, e₂, ?_, hw⟩
  change (rv64_mulhu ((c + ((b + (a >>> 43)) >>> 43)) >>> 35) (s.getReg .x4)).toNat = w.2.2 / high
  rw [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat, word_shr_nat, e₂, hr,
    bv_ofNat_toNat_of_lt (by decide), normalize_quotient hw]

/-- The high limb of the tentative subtraction includes the carries from
adding the low correction. -/
def subtractTest (lo mid top : Nat) : Prop :=
  high ≤ top + (mid + (lo + correction) / radix) / radix

instance (lo mid top : Nat) : Decidable (subtractTest lo mid top) :=
  inferInstanceAs (Decidable (high ≤ top + (mid + (lo + correction) / radix) / radix))

def reducedLimbs (lo mid top : Nat) : Words :=
  let w := carryLimbs (lo + (if subtractTest lo mid top then correction else 0), mid, top)
  (w.1, w.2.1, w.2.2 - (if subtractTest lo mid top then high else 0))

private theorem afterQuotient_bounds {lo hi : Nat} (hl : lo < radix) (hh : hi < 129 * radix) :
    lo + hi / high * correction + correction < 2 * radix ∧ hi - hi / high * high < high := by
  constructor
  · norm_num [radix, high, correction] at hl hh ⊢
    omega
  · rw [mul_comm (hi / high) high, ← Nat.mod_eq_sub_mul_div]
    exact Nat.mod_lt _ (by decide)

theorem reducedLimbs_value {lo mid hi : Nat}
    (hl : lo < radix) (hm : mid < radix) (hh : hi < 129 * radix) :
    let low := lo + hi / high * correction
    let top := hi - hi / high * high
    radixValue (reducedLimbs low mid top) = radixValue (lo, mid, hi) % modulus := by
  dsimp only
  have hr := normalize_reduce hl hm hh
  dsimp only at hr
  rw [normalize_quotient hh] at hr
  rw [← hr]
  generalize lo + hi / high * correction = low
  generalize hi - hi / high * high = top
  by_cases h : subtractTest low mid top
  · have hc : high ≤ (carryLimbs (low + correction, mid, top)).2.2 := h
    have he := carryLimbs_value (low + correction, mid, top)
    rw [reducedLimbs, if_pos h, if_pos h, if_pos (show high ≤ _ from h)]
    generalize carryLimbs (low + correction, mid, top) = w at he hc ⊢
    rcases w with ⟨a, b, c⟩
    simp only [radixValue] at he ⊢
    change high ≤ c at hc
    norm_num [radix, high, correction, modulus] at he hc ⊢
    omega
  · rw [reducedLimbs, if_neg h, if_neg h, if_neg (show ¬ high ≤ _ from h), Nat.add_zero, Nat.sub_zero]
    exact carryLimbs_value (low, mid, top)

private def normalizeTestCode := (code.drop 105).take 11

shrincs_block normalizeTestBlock := symRun {} normalizeTestCode 0x1000#64 11

private theorem word_add_nat (a b : Word) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem word_mul_nat (a b : Word) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

private theorem word_sub_nat (a b : Word) (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub, show 2 ^ 64 - b.toNat + a.toNat = 2 ^ 64 + (a.toNat - b.toNat) by
    have := b.isLt
    omega, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) a.isLt)]

/-- Apply the first quotient and compute the all-ones mask for the
conditional subtraction. All tested arithmetic fits in a machine word. -/
theorem normalize_test_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 420#64)
    (hp : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    {lo mid hi : Nat} (hl : lo < radix) (hm : mid < radix) (hh : hi < 129 * radix)
    (hlo : (s.getReg .x12).toNat = lo) (hmid : (s.getReg .x13).toNat = mid)
    (hhi : (s.getReg .x14).toNat = hi) (hq : (s.getReg .x15).toNat = hi / high) :
    let low := lo + hi / high * correction
    let top := hi - hi / high * high
    ∃ t, Steps image s 11 17 t ∧ t.pc = entry + 464#64 ∧
      RegsPreserved [.x12, .x14, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x12).toNat = low ∧ (t.getReg .x14).toNat = top ∧
      t.getReg .x16 = (if subtractTest low mid top then 0xffffffffffffffff#64 else 0#64) := by
  let q := s.getReg .x15
  let a := s.getReg .x12 + q * s.getReg .x6
  let c := s.getReg .x14 - q * s.getReg .x5
  let d := (((a + s.getReg .x6) >>> 43) + s.getReg .x13) >>> 43
  have eh : (s.getReg .x5).toNat = high := by rw [hp, bv_ofNat_toNat_of_lt (by decide)]
  have ec : (s.getReg .x6).toNat = correction := by rw [hcorr, bv_ofNat_toNat_of_lt (by decide)]
  have hqh : hi / high * high ≤ hi := by rw [mul_comm]; exact Nat.mul_div_le ..
  have emh : (q * s.getReg .x5).toNat = hi / high * high := by
    rw [word_mul_nat, hq, eh]
    rw [hq, eh]
    exact hqh.trans_lt (hh.trans (by decide))
  obtain ⟨hal, hcl⟩ := afterQuotient_bounds hl hh
  have emc : (q * s.getReg .x6).toNat = hi / high * correction := by
    rw [word_mul_nat, hq, ec]
    rw [hq, ec]
    exact (Nat.le_add_left _ _).trans_lt ((Nat.le_add_right _ _).trans_lt (hal.trans (by decide)))
  have ea : a.toNat = lo + hi / high * correction := by
    dsimp only [a]
    rw [word_add_nat, hlo, emc]
    rw [hlo, emc]
    exact (Nat.le_add_right _ _).trans_lt (hal.trans (by decide))
  have et : c.toNat = hi - hi / high * high := by
    dsimp only [c]
    rw [word_sub_nat, hhi, emh]
    rw [emh, hhi]
    exact hqh
  have es : (a + s.getReg .x6).toNat = lo + hi / high * correction + correction := by
    rw [word_add_nat, ea, ec]
    rw [ea, ec]
    exact hal.trans (by decide)
  have ed : d.toNat = (mid + (lo + hi / high * correction + correction) / radix) / radix := by
    dsimp only [d]
    rw [word_shr_nat, word_add_nat, word_shr_nat, es, hmid, Nat.add_comm]
    rw [word_shr_nat, es, hmid]
    change lo + hi / high * correction + correction < 17592186044416 at hal
    change mid < 8796093022208 at hm
    change (lo + hi / high * correction + correction) / 8796093022208 + mid < 18446744073709551616
    omega
  have ef : (d + c).toNat =
      hi - hi / high * high + (mid + (lo + hi / high * correction + correction) / radix) / radix := by
    rw [word_add_nat, ed, et, Nat.add_comm]
    rw [ed, et]
    change lo + hi / high * correction + correction < 17592186044416 at hal
    change hi - hi / high * high < 4638564679680 at hcl
    change mid < 8796093022208 at hm
    change (mid + (lo + hi / high * correction + correction) / 8796093022208) /
      8796093022208 + (hi - hi / high * high) < 18446744073709551616
    omega
  have hcode : CodeAt image (entry + 420#64) normalizeTestCode :=
    CodeAt.sub hc 105 11 (by rw [code_length]; decide)
  have run := symRun_reloc normalizeTestBlock rfl hcode s hpc trivial
  let pc := normalizeTestBlock.res.pc.eval s + (entry + 420#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 420#64 4140#64 464#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, ea, et, ?_⟩
  change (if (d + c).ult (s.getReg .x5) then (1#64) else 0) + 0xffffffffffffffff#64 = _
  have e : (d + c).ult (s.getReg .x5) =
      decide (hi - hi / high * high + (mid + (lo + hi / high * correction + correction) / radix) / radix < high) := by
    change decide ((d + c).toNat < (s.getReg .x5).toNat) = _
    rw [ef, eh]
  simp only [e, decide_eq_true_eq]
  by_cases hs : subtractTest (lo + hi / high * correction) mid (hi - hi / high * high)
  · rw [if_neg (not_lt_of_ge (show high ≤ _ from hs)), if_pos hs]
    rfl
  · rw [if_pos (lt_of_not_ge (show ¬ high ≤ _ from hs)), if_neg hs]
    rfl

private def normalizeFinishCode := (code.drop 116).take 10

shrincs_block normalizeFinishBlock := symRun {} normalizeFinishCode 0x1000#64 10

private theorem mask_select (p : Prop) [Decidable p] (x : Word) :
    ((if p then 0xffffffffffffffff#64 else 0#64) &&& x).toNat = if p then x.toNat else 0 := by
  by_cases h : p
  · rw [if_pos h, if_pos h, BitVec.toNat_and]
    change (2 ^ 64 - 1) &&& x.toNat = x.toNat
    rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]
  · simp [h]

/-- Finish the masked subtraction and propagate the carries. The machine
subtracts from the top limb before adding its carry, so that intermediate
word can wrap even though the final limb is nonnegative. -/
theorem normalize_finish_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 464#64)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hp : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    {low mid top : Nat} (hl : low + correction < 2 * radix) (hmid : mid < radix) (ht : top < high)
    (hlo : (s.getReg .x12).toNat = low) (hmv : (s.getReg .x13).toNat = mid)
    (hhv : (s.getReg .x14).toNat = top)
    (hmask : s.getReg .x16 = (if subtractTest low mid top then 0xffffffffffffffff#64 else 0#64)) :
    let w := reducedLimbs low mid top
    ∃ t, Steps image s 10 10 t ∧ t.pc = entry + 504#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      ((t.getReg .x12).toNat, (t.getReg .x13).toNat, (t.getReg .x14).toNat) = w := by
  let a := s.getReg .x12 + (s.getReg .x16 &&& s.getReg .x6)
  let b := s.getReg .x13 + (a >>> 43)
  let h := s.getReg .x16 &&& s.getReg .x5
  let δ := if subtractTest low mid top then correction else 0
  let π := if subtractTest low mid top then high else 0
  have hd : (s.getReg .x16 &&& s.getReg .x6).toNat = δ := by
    rw [hmask, mask_select, hcorr, bv_ofNat_toNat_of_lt (by decide)]
  have eh : h.toNat = π := by
    dsimp only [h, π]
    rw [hmask, mask_select, hp, bv_ofNat_toNat_of_lt (by decide)]
  have hδ : δ ≤ correction := by dsimp only [δ]; split <;> omega
  have hlow : low + δ < 2 * radix := by omega
  have ea : a.toNat = low + δ := by
    dsimp only [a]
    rw [word_add_nat, hlo, hd]
    rw [hlo, hd]
    exact hlow.trans (by decide)
  have ebnd : mid + (low + δ) / radix < 2 * radix := by
    change mid < 8796093022208 at hmid
    change low + δ < 17592186044416 at hlow
    change mid + (low + δ) / 8796093022208 < 17592186044416
    omega
  have eb : b.toNat = mid + (low + δ) / radix := by
    dsimp only [b]
    rw [word_add_nat, hmv, word_shr_nat, ea]
    rw [hmv, word_shr_nat, ea]
    exact ebnd.trans (by decide)
  have htop : top + (mid + (low + δ) / radix) / radix < 2 ^ 64 := by
    change mid + (low + δ) / radix < 2 * 8796093022208 at ebnd
    change top < 4638564679680 at ht
    change top + (mid + (low + δ) / radix) / 8796093022208 < 18446744073709551616
    omega
  have ec : (s.getReg .x14 + (b >>> 43)).toNat = top + (mid + (low + δ) / radix) / radix := by
    rw [word_add_nat, hhv, word_shr_nat, eb]
    rwa [hhv, word_shr_nat, eb]
  have hle : π ≤ top + (mid + (low + δ) / radix) / radix := by
    dsimp only [π, δ]
    split_ifs with hs
    · exact hs
    · exact Nat.zero_le _
  have hcode : CodeAt image (entry + 464#64) normalizeFinishCode :=
    CodeAt.sub hc 116 10 (by rw [code_length]; decide)
  have run := symRun_reloc normalizeFinishBlock rfl hcode s hpc trivial
  let pc := normalizeFinishBlock.res.pc.eval s + (entry + 464#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 464#64 4136#64 504#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, ?_⟩
  change ((a &&& s.getReg .x3).toNat, (b &&& s.getReg .x3).toNat,
    ((s.getReg .x14 - h) + (b >>> 43)).toNat) = _
  rw [hm, ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.bv_and_mask_toNat a 43 (by decide),
    ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.bv_and_mask_toNat b 43 (by decide),
    ea, eb, sub_add_eq_add_sub, word_sub_nat, ec, eh]
  · rfl
  · rwa [ec, eh]

theorem word_join_nat (x y : Word) (k : Nat) (hk : k ≤ 64) (hy : y.toNat < 2 ^ k) :
    ((x <<< k) ||| y).toNat = x.toNat % 2 ^ (64 - k) * 2 ^ k + y.toNat := by
  have ho := nat_lor_eq_add_of_shift (b := x.toNat % 2 ^ (64 - k)) hy
  rw [Nat.shiftLeft_eq] at ho
  have hm : (x.toNat * 2 ^ k) % 2 ^ 64 = x.toNat % 2 ^ (64 - k) * 2 ^ k := by
    have e : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [e, Nat.mul_mod_mul_right]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hm, Nat.or_comm, ho, Nat.add_comm]

/-- Convert the three carried radix limbs to consecutive little-endian
64-bit memory words. -/
theorem radix_pack (lo mid top : Word) (hl : lo.toNat < radix) (hm : mid.toNat < radix) :
    (((mid <<< 43) ||| lo).toNat, ((top <<< 22) ||| (mid >>> 21)).toNat, (top >>> 42).toNat) =
      packedWords (radixValue (lo.toNat, mid.toNat, top.toNat)) := by
  have hmid : (mid >>> 21).toNat < 2 ^ 22 := by
    rw [word_shr_nat]
    exact (Nat.div_lt_iff_lt_mul (by decide)).2 hm
  rw [word_join_nat mid lo 43 (by decide) hl, word_join_nat top (mid >>> 21) 22 (by decide) hmid,
    word_shr_nat, word_shr_nat]
  rcases lo with ⟨⟨a, ha⟩⟩
  rcases mid with ⟨⟨b, hb⟩⟩
  rcases top with ⟨⟨c, hc⟩⟩
  change a < 8796093022208 at hl
  change b < 8796093022208 at hm
  norm_num [BitVec.toNat, packedWords, radixValue, radix]
  omega

private def normalizePackCode := (code.drop 126).take 10

shrincs_block normalizePackBlock := symRun {} normalizePackCode 0x1000#64 10

/-- Pack and store one output and advance the normalizer's cursor by 24 bytes. -/
theorem normalize_pack_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 504#64) {addr : Nat}
    (haddr : s.getReg .x28 = BitVec.ofNat 64 addr) (ha : addr % 8 = 0)
    (hb : addr + 24 ≤ MEMORY_BYTES)
    (hl : (s.getReg .x12).toNat < radix) (hm : (s.getReg .x13).toNat < radix) :
    let w := ((s.getReg .x12).toNat, (s.getReg .x13).toNat, (s.getReg .x14).toNat)
    ∃ t, Steps image s 10 10 t ∧ t.pc = entry + 544#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x16, .x28] s t ∧
      MemEqOutside [(addr, addr + 24)] s t ∧
      cellLimbs t (BitVec.ofNat 64 addr) = packedWords (radixValue w) ∧
      t.getReg .x28 = BitVec.ofNat 64 (addr + 24) := by
  have hcode : CodeAt image (entry + 504#64) normalizePackCode :=
    CodeAt.sub hc 126 10 (by rw [code_length]; decide)
  have run := symRun_reloc normalizePackBlock rfl hcode s hpc (by
    simp only [Result.obligs, normalizePackBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, haddr]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega)
  let pc := normalizePackBlock.res.pc.eval s + (entry + 504#64 - 0x1000#64)
  let t := normalizePackBlock.res.st.toState s pc
  refine ⟨t, run, bv_reloc_off entry 504#64 4136#64 544#64 rfl, SymState.regsPreserved rfl s pc, ?_, ?_, ?_⟩
  · apply cell_frame s pc .x28 haddr hb
    intro kv hk
    simp only [normalizePackBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨16, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨0, by decide, rfl⟩
  · have read₀ := read_cell_word (cfg := {}) normalizePackBlock.res.st s pc .x28 0#64
      (v := .bin .or (.reg .x12) (.bin .sll (.reg .x13) (.c 43#64))) rfl
    have read₁ := read_cell_word (cfg := {}) normalizePackBlock.res.st s pc .x28 8#64
      (v := .bin .or (.bin .srl (.reg .x13) (.c 21#64)) (.bin .sll (.reg .x14) (.c 22#64))) rfl
    have read₂ := read_cell_word (cfg := {}) normalizePackBlock.res.st s pc .x28 16#64
      (v := .bin .srl (.reg .x14) (.c 42#64)) rfl
    simp only [E.eval, BinOp.eval, BitVec.add_zero] at read₀ read₁ read₂
    rw [← haddr]
    unfold cellLimbs cell
    rw [read₀, read₁, read₂]
    change (((s.getReg .x12) ||| (s.getReg .x13 <<< 43)).toNat,
      ((s.getReg .x13 >>> 21) ||| (s.getReg .x14 <<< 22)).toNat, (s.getReg .x14 >>> 42).toNat) = _
    rw [BitVec.or_comm (s.getReg .x12), BitVec.or_comm (s.getReg .x13 >>> 21)]
    exact radix_pack _ _ _ hl hm
  · change s.getReg .x28 + 24#64 = _
    rw [haddr, bv_ofNat_add]

/-- Normalize one loose work cell and store its canonical packed residue.
The next instruction is the loop branch. -/
theorem normalize_cell_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 376#64) {addr : Nat}
    (haddr : s.getReg .x28 = BitVec.ofNat 64 addr) (ha : addr % 8 = 0)
    (hb : addr + 24 ≤ MEMORY_BYTES)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hr : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135 + 1))
    (hp : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    (hl : (cellLimbs s (BitVec.ofNat 64 addr)).1 < 128 * radix)
    (hmid : (cellLimbs s (BitVec.ofNat 64 addr)).2.1 < 128 * radix)
    (hh : (cellLimbs s (BitVec.ofNat 64 addr)).2.2 < 128 * radix) :
    ∃ t, Steps image s 42 51 t ∧ t.pc = entry + 544#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧
      MemEqOutside [(addr, addr + 24)] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (addr + 24) ∧
      cellLimbs t (BitVec.ofNat 64 addr) =
        packedWords (radixValue (cellLimbs s (BitVec.ofNat 64 addr)) % modulus) := by
  let w := carryLimbs (cellLimbs s (s.getReg .x28))
  have hlw : w.1 < radix := Nat.mod_lt _ (by decide)
  have hmw : w.2.1 < radix := Nat.mod_lt _ (by decide)
  obtain ⟨u, hsu, hu, ru, mu, au, bu, cu, qu, wc⟩ :=
    normalize_carry_run hc s hpc haddr ha hb hm hr
      (haddr.symm ▸ hl) (haddr.symm ▸ hmid) (haddr.symm ▸ hh)
  let lo := w.1 + w.2.2 / high * correction
  let top := w.2.2 - w.2.2 / high * high
  obtain ⟨v, huv, hv, rv, mv, av, cv, mask⟩ :=
    normalize_test_run hc u hu ((ru .x5 (by decide)).trans hp) ((ru .x6 (by decide)).trans hcorr)
      hlw hmw wc au bu cu qu
  obtain ⟨hlo, htop⟩ := afterQuotient_bounds hlw wc
  obtain ⟨z, hvz, hz, rz, mz, limb⟩ :=
    normalize_finish_run hc v hv ((rv .x3 (by decide)).trans ((ru .x3 (by decide)).trans hm))
      ((rv .x5 (by decide)).trans ((ru .x5 (by decide)).trans hp))
      ((rv .x6 (by decide)).trans ((ru .x6 (by decide)).trans hcorr))
      hlo hmw htop av ((congrArg BitVec.toNat (rv .x13 (by decide))).trans bu) cv mask
  have ze : z.getReg .x28 = BitVec.ofNat 64 addr :=
    (rz .x28 (by decide)).trans ((rv .x28 (by decide)).trans ((ru .x28 (by decide)).trans haddr))
  have f₀ : (z.getReg .x12).toNat < radix := by
    rw [show (z.getReg .x12).toNat = (reducedLimbs lo w.2.1 top).1 from congrArg Prod.fst limb]
    exact Nat.mod_lt _ (by decide)
  have f₁ : (z.getReg .x13).toNat < radix := by
    rw [show (z.getReg .x13).toNat = (reducedLimbs lo w.2.1 top).2.1 from congrArg (·.2.1) limb]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨t, hzt, ht, rt, mt, packed, next⟩ := normalize_pack_run hc z hz ze ha hb f₀ f₁
  have regs : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x28] s t := by
    intro r h
    rw [rt r, rz r, rv r, ru r] <;> (intro he; apply h; simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢; tauto)
  refine ⟨t, ((hsu.trans huv).trans hvz).trans hzt, ht, regs, ?_, next, ?_⟩
  · intro a ha'
    rw [mt a ha', mz a, mv a, mu a]
  · rw [packed, limb, reducedLimbs_value hlw hmw wc]
    change packedWords (radixValue (carryLimbs (cellLimbs s (s.getReg .x28))) % modulus) = _
    rw [carryLimbs_value, haddr]

private def normalizeBranchCode := (code.drop 136).take 1

shrincs_block normalizeBranchBlock := symRun {} normalizeBranchCode 0x1000#64 1

theorem normalize_branch_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 544#64) {cur stop : Nat}
    (hcur : s.getReg .x28 = BitVec.ofNat 64 cur) (hstop : s.getReg .x25 = BitVec.ofNat 64 stop)
    (hb : cur ≤ stop) (hs : stop ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 1 1 t ∧
      t.pc = (if cur < stop then entry + 376#64 else entry + 548#64) ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hcode : CodeAt image (entry + 544#64) normalizeBranchCode :=
    CodeAt.sub hc 136 1 (by rw [code_length]; decide)
  have run := symRun_reloc normalizeBranchBlock rfl hcode s hpc trivial
  let pc := normalizeBranchBlock.res.pc.eval s + (entry + 544#64 - 0x1000#64)
  refine ⟨_, run, ?_, SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc⟩
  have lc : cur < 2 ^ 64 := hb.trans_lt (hs.trans_lt (by decide))
  have ls : stop < 2 ^ 64 := hs.trans_lt (by decide)
  rw [SymState.toState_pc]
  simp only [normalizeBranchBlock.res, E.eval, CmpOp.eval, hcur, hstop, BitVec.ult,
    bv_ofNat_toNat_of_lt lc, bv_ofNat_toNat_of_lt ls, decide_eq_true_eq]
  split_ifs
  · exact bv_reloc_off entry 544#64 3928#64 376#64 rfl
  · exact bv_reloc_off entry 544#64 4100#64 548#64 rfl

private theorem cellLimbs_preserved {ranges : List (Nat × Nat)} {s t : MachineState}
    {addr : Nat} (ha : addr + 24 ≤ MEMORY_BYTES) (hf : MemEqOutside ranges s t)
    (hout : ∀ p ∈ ranges, addr + 24 ≤ p.1 ∨ p.2 ≤ addr) :
    cellLimbs t (BitVec.ofNat 64 addr) = cellLimbs s (BitVec.ofNat 64 addr) := by
  simp only [cellLimbs, cell_preserved ha hf hout]

/-- Normalize a nonempty interval of work cells. The loop performs 43
instructions and charges 52 cycles per cell, through the final branch. -/
theorem normalize_loop_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (n : Nat) (s : MachineState) (hpc : s.pc = entry + 376#64) {addr : Nat}
    (haddr : s.getReg .x28 = BitVec.ofNat 64 addr)
    (hend : s.getReg .x25 = BitVec.ofNat 64 (addr + 24 * (n + 1)))
    (ha : addr % 8 = 0) (hb : addr + 24 * (n + 1) ≤ MEMORY_BYTES)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hr : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135 + 1))
    (hp : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    (hloose : ∀ i < n + 1,
      let w := cellLimbs s (BitVec.ofNat 64 (addr + 24 * i))
      w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix) :
    ∃ t, Steps image s (43 * (n + 1)) (52 * (n + 1)) t ∧ t.pc = entry + 548#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧
      MemEqOutside [(addr, addr + 24 * (n + 1))] s t ∧
      t.getReg .x28 = BitVec.ofNat 64 (addr + 24 * (n + 1)) ∧
      ∀ i < n + 1, let a := BitVec.ofNat 64 (addr + 24 * i)
        cellLimbs t a = packedWords (radixValue (cellLimbs s a) % modulus) := by
  induction n generalizing s addr with
  | zero =>
    obtain ⟨hl, hm', hh⟩ := hloose 0 (by decide)
    obtain ⟨u, hsu, hu, ru, mu, au, packed⟩ :=
      normalize_cell_run hc s hpc haddr ha hb hm hr hp hcorr hl hm' hh
    obtain ⟨t, hut, ht, rt, mt⟩ := normalize_branch_run hc u hu au
      ((ru .x25 (by decide)).trans hend) (by omega) hb
    refine ⟨t, hsu.trans hut, ?_, ru.trans rt (fun _ e => e) (by simp),
      fun a ho => (mt a).trans (mu a ho), (rt .x28 (by decide)).trans au, ?_⟩
    · simpa only [Nat.mul_one, lt_self_iff_false, if_false] using ht
    · intro i hi
      have ei : i = 0 := by omega
      subst i
      simpa only [cellLimbs, cell, mt, Nat.mul_zero, Nat.add_zero] using packed
  | succ n ih =>
    obtain ⟨hl, hm', hh⟩ := hloose 0 (by omega)
    have hfirst : addr + 24 ≤ MEMORY_BYTES := by omega
    obtain ⟨u, hsu, hu, ru, mu, au, packed⟩ :=
      normalize_cell_run hc s hpc haddr ha hfirst hm hr hp hcorr hl hm' hh
    obtain ⟨v, huv, hv, rv, mv⟩ := normalize_branch_run hc u hu au
      ((ru .x25 (by decide)).trans hend) (by omega) hb
    have hpv : v.pc = entry + 376#64 := by rw [hv, if_pos (by omega)]
    have hsuv := hsu.trans huv
    have rsv := ru.trans rv (fun _ e => e) (by simp)
    have msv : MemEqOutside [(addr, addr + 24)] s v := fun a ho => (mv a).trans (mu a ho)
    have e : addr + 24 + 24 * (n + 1) = addr + 24 * (n + 1 + 1) := by omega
    have frame (i : Nat) (hi : i < n + 1) :
        cellLimbs v (BitVec.ofNat 64 (addr + 24 + 24 * i)) =
          cellLimbs s (BitVec.ofNat 64 (addr + 24 + 24 * i)) := by
      apply cellLimbs_preserved (by omega) msv
      simp
    have hlv (i : Nat) (hi : i < n + 1) :
        let w := cellLimbs v (BitVec.ofNat 64 (addr + 24 + 24 * i))
        w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix := by
      dsimp only
      rw [frame i hi, show addr + 24 + 24 * i = addr + 24 * (i + 1) by omega]
      exact hloose (i + 1) (by omega)
    obtain ⟨t, hvt, ht, rvt, mvt, at', packed'⟩ :=
      ih v hpv ((rv .x28 (by decide)).trans au)
        ((rsv .x25 (by decide)).trans (by rw [e]; exact hend))
        (by omega) (by omega) ((rsv .x3 (by decide)).trans hm) ((rsv .x4 (by decide)).trans hr)
        ((rsv .x5 (by decide)).trans hp) ((rsv .x6 (by decide)).trans hcorr) hlv
    refine ⟨t, (hsuv.trans hvt).of_eq (by omega) (by omega), ht,
      rsv.trans rvt (fun _ h => h) (fun _ h => h), ?_, by rwa [e] at at', ?_⟩
    · intro a ho
      have hout := ho _ (List.mem_cons_self ..)
      rw [mvt a (by simp only [List.mem_singleton, forall_eq]; omega),
        msv a (by simp only [List.mem_singleton, forall_eq]; omega)]
    · intro i hi
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        rw [cellLimbs_preserved hfirst mvt (by simp)]
        simpa only [cellLimbs, cell, mv] using packed
      | succ i =>
        have hi' : i < n + 1 := by omega
        dsimp only
        rw [show addr + 24 * (i + 1) = addr + 24 + 24 * i by omega, packed' i hi', frame i hi']

private def unityQuotient (hi : Nat) : Nat := hi / 2 ^ 35 * (2 ^ 64 / 135) / 2 ^ 64

private theorem unity_quotient_bounds {hi : Nat} (h : hi < 129 * radix) :
    unityQuotient hi ≤ hi / high ∧ hi / high ≤ unityQuotient hi + 1 := by
  norm_num [unityQuotient, high, radix] at h ⊢
  omega

def unityLimbs (w : Words) : Words :=
  let v := carryLimbs w
  let q := unityQuotient v.2.2
  (v.1 + q * correction, v.2.1, v.2.2 - q * high)

/-- In the unity butterfly the downward rounding can leave another copy
of the modulus. The result remains in the loose limb range. -/
theorem unityLimbs_spec (w : Words) (h : (carryLimbs w).2.2 < 129 * radix) :
    let u := unityLimbs w
    radixValue u + unityQuotient (carryLimbs w).2.2 * modulus = radixValue w ∧
      u.1 < 2 * radix ∧ u.2.1 < radix ∧ u.2.2 < 2 * high := by
  let v := carryLimbs w
  let q := unityQuotient v.2.2
  have hl : v.1 < radix := Nat.mod_lt _ (by decide)
  have hm : v.2.1 < radix := Nat.mod_lt _ (by decide)
  obtain ⟨eq₀, eq₁⟩ := unity_quotient_bounds h
  change q ≤ v.2.2 / high at eq₀
  change v.2.2 / high ≤ q + 1 at eq₁
  change v.2.2 < 129 * radix at h
  rw [← carryLimbs_value w]
  change radixValue (v.1 + q * correction, v.2.1, v.2.2 - q * high) + q * modulus = radixValue v ∧
    v.1 + q * correction < 2 * radix ∧ v.2.1 < radix ∧ v.2.2 - q * high < 2 * high
  refine ⟨?_, ?_, hm, ?_⟩ <;>
    norm_num [radixValue, modulus, radix, high, correction] at eq₀ eq₁ h hl ⊢ <;> omega

private def unityCode := (code.drop unityWord).take 16

shrincs_block unityBlock := symRun {} unityCode 0x1000#64 16

/-- The unit-twiddle path supplies a reduced right operand to the shared
butterfly stores. It reads only the right cell and preserves memory. -/
theorem unity_reduce_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 552#64) {addr : Nat}
    (haddr : s.getReg .x10 = BitVec.ofNat 64 addr) (ha : addr % 8 = 0)
    (hb : addr + 24 ≤ MEMORY_BYTES)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hr : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135))
    (hp : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    (hl : (cellLimbs s (s.getReg .x10)).1 < 128 * radix)
    (hmid : (cellLimbs s (s.getReg .x10)).2.1 < 128 * radix)
    (hh : (cellLimbs s (s.getReg .x10)).2.2 < 128 * radix) :
    let w := unityLimbs (cellLimbs s (s.getReg .x10))
    ∃ t, Steps image s 16 25 t ∧ t.pc = entry + 920#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x18, .x19, .x21, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      ((t.getReg .x21).toNat, (t.getReg .x22).toNat, (t.getReg .x16).toNat) = w ∧
      w.1 < 2 * radix ∧ w.2.1 < radix ∧ w.2.2 < 2 * high := by
  have hcode : CodeAt image (entry + 552#64) unityCode :=
    CodeAt.sub hc 138 16 (by rw [code_length]; decide)
  have run := symRun_reloc unityBlock rfl hcode s hpc (by
    simp only [Result.obligs, unityBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, haddr]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega)
  let a := s.getMem (s.getReg .x10)
  let b := s.getMem (s.getReg .x10 + 8#64)
  let c := s.getMem (s.getReg .x10 + 16#64)
  let m := b + (a >>> 43)
  let h := c + (m >>> 43)
  let q := rv64_mulhu (h >>> 35) (s.getReg .x4)
  let w := (a.toNat, b.toNat, c.toNat)
  let v := carryLimbs w
  obtain ⟨e₀, e₁, e₂, hw⟩ := carry_words a b c (s.getReg .x3) hm hl hmid hh
  have eq : q.toNat = unityQuotient v.2.2 := by
    dsimp only [q, unityQuotient]
    rw [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat, word_shr_nat, e₂, hr,
      bv_ofNat_toNat_of_lt (by decide)]
  have hq : q.toNat * high ≤ v.2.2 := by
    rw [eq]
    exact (Nat.mul_le_mul_right high (unity_quotient_bounds hw).1).trans
      (by rw [mul_comm]; exact Nat.mul_div_le ..)
  have eh : (q * s.getReg .x5).toNat = q.toNat * high := by
    have ep : (s.getReg .x5).toNat = high := by rw [hp, bv_ofNat_toNat_of_lt (by decide)]
    rw [word_mul_nat, ep]
    rw [ep]
    exact hq.trans_lt (hw.trans (by decide))
  have ec : (q * s.getReg .x6).toNat = q.toNat * correction := by
    have ep : (s.getReg .x6).toNat = correction := by rw [hcorr, bv_ofNat_toNat_of_lt (by decide)]
    rw [word_mul_nat, ep]
    rw [ep]
    exact (Nat.mul_le_mul_left _ (by decide : correction ≤ high)).trans_lt (hq.trans_lt (hw.trans (by decide)))
  obtain ⟨_, hl', hm', hh'⟩ := unityLimbs_spec w hw
  let pc := unityBlock.res.pc.eval s + (entry + 552#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 552#64 4464#64 920#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, ?_, hl', hm', hh'⟩
  change (((a &&& s.getReg .x3) + q * s.getReg .x6).toNat,
    (m &&& s.getReg .x3).toNat, (h - q * s.getReg .x5).toNat) = _
  rw [word_add_nat, word_sub_nat, e₀, e₁, e₂, eh, ec, eq]
  · rfl
  · rwa [eh, e₂]
  · rw [e₀, ec, eq]
    exact hl'.trans (by decide)

private def combineCode := (code.drop 230).take 15

shrincs_block combineBlock := symRun { noAlias := true } combineCode 0x1000#64 15

/-- Write the limbwise sum and difference to the butterfly's two cells.
The reduced right operand is held in x21, x22 and x16. -/
theorem butterfly_combine_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 920#64) {left right : Nat}
    (hl : s.getReg .x9 = BitVec.ofNat 64 left) (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (hla : left % 8 = 0) (hra : right % 8 = 0)
    (hlb : left + 24 ≤ MEMORY_BYTES) (hrb : right + 24 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left) :
    let a := cell s (s.getReg .x9)
    let b := (s.getReg .x21, s.getReg .x22, s.getReg .x16)
    ∃ t, Steps image s 15 15 t ∧ t.pc = entry + 980#64 ∧ RegsPreserved [.x12, .x13] s t ∧
      MemEqOutside [(left, left + 24), (right, right + 24)] s t ∧
      cell t (s.getReg .x9) = (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) ∧
      cell t (s.getReg .x10) = (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2) := by
  have apart (i j : Nat) (hi : i < 24) (hj : j < 24) :
      BitVec.ofNat 64 left + BitVec.ofNat 64 i ≠ BitVec.ofNat 64 right + BitVec.ofNat 64 j := by
    apply cells_ne <;> (simp only [MEMORY_BYTES] at hlb hrb; omega)
  have hcode : CodeAt image (entry + 920#64) combineCode :=
    CodeAt.sub hc 230 15 (by rw [code_length]; decide)
  have run := symRun_reloc combineBlock rfl hcode s hpc (by
    simp only [Result.obligs, combineBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hl, hr]
    repeat' first | apply And.intro | apply access_word <;> first | assumption | decide | omega
                  | apply apart <;> decide)
  let pc := combineBlock.res.pc.eval s + (entry + 920#64 - 0x1000#64)
  let t := combineBlock.res.st.toState s pc
  refine ⟨t, run, bv_reloc_off entry 920#64 4156#64 980#64 rfl, SymState.regsPreserved rfl s pc, ?_, ?_, ?_⟩
  · apply SymState.memEqOutside s pc
    intro kv hk a ho
    have hleft := ho _ (List.mem_cons_self ..)
    have hright := ho _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have outside (b i : Nat) (hb : b + 24 ≤ MEMORY_BYTES) (hi : i < 24)
        (ha : a.toNat < b ∨ b + 24 ≤ a.toNat) :
        a ≠ BitVec.ofNat 64 b + BitVec.ofNat 64 i := by
      rintro rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at hb; omega)] at ha
      omega
    simp only [combineBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hl, hr] <;>
      first | exact outside left _ hlb (by decide) hleft | exact outside right _ hrb (by decide) hright
  · have r₀ := read_cell_word (cfg := { noAlias := true }) combineBlock.res.st s pc .x9 0#64
      (v := .bin .add (.ld (.reg .x9)) (.reg .x21)) rfl (by
        simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, hl, hr]
        repeat' first | apply And.intro | apply apart <;> decide)
    have r₁ := read_cell_word (cfg := { noAlias := true }) combineBlock.res.st s pc .x9 8#64
      (v := .bin .add (.ld (.bin .add (.reg .x9) (.c 8#64))) (.reg .x22)) rfl (by
        simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, hl, hr]
        repeat' first | apply And.intro | apply apart <;> decide)
    have r₂ := read_cell_word (cfg := { noAlias := true }) combineBlock.res.st s pc .x9 16#64
      (v := .bin .add (.ld (.bin .add (.reg .x9) (.c 16#64))) (.reg .x16)) rfl (by
        simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, hl, hr]
        repeat' first | apply And.intro | apply apart <;> decide)
    simp only [E.eval, BinOp.eval, BitVec.add_zero] at r₀ r₁ r₂
    unfold cell
    rw [r₀, r₁, r₂]
  · have r₀ := read_cell_word (cfg := { noAlias := true }) combineBlock.res.st s pc .x10 0#64
      (v := .bin .sub (.ld (.reg .x9)) (.reg .x21)) rfl (by
        simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, hl, hr]
        repeat' first | apply And.intro | exact Ne.symm (apart _ _ (by decide) (by decide)))
    have r₁ := read_cell_word (cfg := { noAlias := true }) combineBlock.res.st s pc .x10 8#64
      (v := .bin .sub (.ld (.bin .add (.reg .x9) (.c 8#64))) (.reg .x22)) rfl (by
        simp only [Oblig.all, Oblig.holds, Addr.eval, E.eval, hl, hr]
        repeat' first | apply And.intro | exact Ne.symm (apart _ _ (by decide) (by decide)))
    have r₂ := read_cell_word (cfg := { noAlias := true }) combineBlock.res.st s pc .x10 16#64
      (v := .bin .sub (.ld (.bin .add (.reg .x9) (.c 16#64))) (.reg .x16)) rfl
    simp only [E.eval, BinOp.eval, BitVec.add_zero] at r₀ r₁ r₂
    unfold cell
    rw [r₀, r₁, r₂]

private theorem butterfly_return {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 980#64) :
    Steps image s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hc 245 0x000f8067#32 rfl s hpc]
    rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) =
      some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

/-- Execute the unit-twiddle butterfly through the return, with the two
work-cell stores and all register clobbers accounted for. -/
theorem unity_butterfly_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 552#64) {left right : Nat}
    (hl : s.getReg .x9 = BitVec.ofNat 64 left) (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (hla : left % 8 = 0) (hra : right % 8 = 0)
    (hlb : left + 24 ≤ MEMORY_BYTES) (hrb : right + 24 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hrec : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135))
    (hp : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    (ha : (cellLimbs s (s.getReg .x10)).1 < 128 * radix)
    (hb : (cellLimbs s (s.getReg .x10)).2.1 < 128 * radix)
    (hh : (cellLimbs s (s.getReg .x10)).2.2 < 128 * radix) :
    let a := cell s (s.getReg .x9)
    let w := unityLimbs (cellLimbs s (s.getReg .x10))
    let b := (BitVec.ofNat 64 w.1, BitVec.ofNat 64 w.2.1, BitVec.ofNat 64 w.2.2)
    ∃ t, Steps image s 32 41 t ∧ t.pc = (s.getReg .x31 &&& ~~~1#64) ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x18, .x19, .x21, .x22] s t ∧
      MemEqOutside [(left, left + 24), (right, right + 24)] s t ∧
      cell t (s.getReg .x9) = (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) ∧
      cell t (s.getReg .x10) = (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2) := by
  obtain ⟨u, hsu, hu, ru, mu, eu, _, _, _⟩ :=
    unity_reduce_run hc s hpc hr hra hrb hm hrec hp hcorr ha hb hh
  obtain ⟨v, huv, hv, rv, mv, sum, diff⟩ :=
    butterfly_combine_run hc u hu ((ru .x9 (by decide)).trans hl) ((ru .x10 (by decide)).trans hr)
      hla hra hlb hrb hsep
  let t := v.setPC (v.getReg .x31 &&& ~~~1#64)
  let w := unityLimbs (cellLimbs s (s.getReg .x10))
  have ax : cell u (u.getReg .x9) = cell s (s.getReg .x9) := by
    simp only [cell, ru .x9 (by decide), mu]
  have e₀ : u.getReg .x21 = BitVec.ofNat 64 w.1 := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) (congrArg Prod.fst eu)
  have e₁ : u.getReg .x22 = BitVec.ofNat 64 w.2.1 := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) (congrArg (·.2.1) eu)
  have e₂ : u.getReg .x16 = BitVec.ofNat 64 w.2.2 := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using congrArg (BitVec.ofNat 64) (congrArg (·.2.2) eu)
  refine ⟨t, (hsu.trans huv).trans (butterfly_return hc v hv), ?_, ?_, ?_, ?_, ?_⟩
  · change (v.getReg .x31 &&& ~~~1#64) = _
    rw [rv .x31 (by decide), ru .x31 (by decide)]
  · exact (ru.trans rv (fun _ e => e) (by simp)).trans
      (setPC_regsPreserved [] v _) (fun _ e => e) (by simp)
  · exact fun a hout => (mv a hout).trans (mu a)
  · change cell v (s.getReg .x9) = _
    rwa [ax, ru .x9 (by decide), e₀, e₁, e₂] at sum
  · change cell v (s.getReg .x10) = _
    rwa [ax, ru .x10 (by decide), e₀, e₁, e₂] at diff

/-- Downward fixed-point approximation to one product's share of the quotient. -/
def matrixQuotient (x z : Nat) : Nat := x * (z * 2 ^ 64 / modulus) / 2 ^ 64

private theorem matrixQuotient_bounds {x z : Nat} (hz : z < modulus) :
    matrixQuotient x z ≤ x ∧ matrixQuotient x z * modulus ≤ x * z ∧
      (x * z) * 2 ^ 64 <
        (matrixQuotient x z + 1) * modulus * 2 ^ 64 + x * modulus := by
  let k := z * 2 ^ 64 / modulus
  let q := matrixQuotient x z
  have h₀ : k * modulus ≤ z * 2 ^ 64 := by
    dsimp [k]
    exact Nat.div_mul_le_self ..
  have h₁ : z * 2 ^ 64 < (k + 1) * modulus := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < modulus)).mp (Nat.lt_succ_self k)
  have hk : k < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    simpa [mul_comm] using Nat.mul_lt_mul_of_pos_right hz (by decide : 0 < (2 : Nat)^64)
  have h₂ : q * 2 ^ 64 ≤ x * k := Nat.div_mul_le_self ..
  have h₃ : x * k < (q + 1) * 2 ^ 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < (2 : Nat)^64)).mp (Nat.lt_succ_self q)
  have h₄ : q ≤ x := Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm (2 ^ 64) x]
    exact Nat.mul_le_mul_left x hk.le)
  refine ⟨h₄, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right (c := 2 ^ 64)
    · calc
        q * modulus * 2 ^ 64 = q * 2 ^ 64 * modulus := by ac_rfl
        _ ≤ x * k * modulus := Nat.mul_le_mul_right _ h₂
        _ = x * (k * modulus) := by rw [Nat.mul_assoc]
        _ ≤ x * (z * 2 ^ 64) := Nat.mul_le_mul_left x h₀
        _ = x * z * 2 ^ 64 := by rw [Nat.mul_assoc]
    · decide
  · calc
      x * z * 2 ^ 64 = x * (z * 2 ^ 64) := by rw [Nat.mul_assoc]
      _ ≤ x * ((k + 1) * modulus) := Nat.mul_le_mul_left x h₁.le
      _ = x * k * modulus + x * modulus := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, one_mul]
      _ < (q + 1) * 2 ^ 64 * modulus + x * modulus :=
        Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h₃ (by decide)) _
      _ = (q + 1) * modulus * 2 ^ 64 + x * modulus := by rw [Nat.mul_right_comm (q + 1)]

def matrixProduct (x z : Words) : Nat :=
  x.1 * z.1 + x.2.1 * z.2.1 + x.2.2 * z.2.2

def matrixEstimate (x z : Words) : Nat :=
  matrixQuotient x.1 z.1 + matrixQuotient x.2.1 z.2.1 + matrixQuotient x.2.2 z.2.2

set_option maxRecDepth 4096 in
/-- All three reciprocal products round down. Together their error is
less than four copies of the modulus on the loose input limbs. -/
theorem matrixEstimate_bounds (x z : Words)
    (hx : x.1 < 128 * radix ∧ x.2.1 < 128 * radix ∧ x.2.2 < 128 * radix)
    (hz : z.1 < modulus ∧ z.2.1 < modulus ∧ z.2.2 < modulus) :
    let q := matrixEstimate x z
    let w := matrixProduct x z
    q < 384 * radix ∧ q * modulus ≤ w ∧ w < (q + 4) * modulus := by
  obtain ⟨h₀, l₀, u₀⟩ := matrixQuotient_bounds (x := x.1) hz.1
  obtain ⟨h₁, l₁, u₁⟩ := matrixQuotient_bounds (x := x.2.1) hz.2.1
  obtain ⟨h₂, l₂, u₂⟩ := matrixQuotient_bounds (x := x.2.2) hz.2.2
  have hs : x.1 + x.2.1 + x.2.2 ≤ 2 ^ 64 := by
    norm_num [radix] at hx ⊢
    omega
  intro q w
  refine ⟨?_, ?_, ?_⟩
  · dsimp [q, matrixEstimate]
    norm_num [radix] at hx ⊢
    omega
  · dsimp [q, w, matrixEstimate, matrixProduct]
    rw [Nat.add_mul, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add l₀ l₁) l₂
  · apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ 64)
    have u := Nat.add_lt_add (Nat.add_lt_add u₀ u₁) u₂
    have ub : w * 2 ^ 64 < (q + 3) * modulus * 2 ^ 64 + (x.1 + x.2.1 + x.2.2) * modulus := by
      convert u using 1 <;> (dsimp [q, w, matrixProduct, matrixEstimate]; ring)
    refine ub.trans_le ?_
    calc
      _ ≤ (q + 3) * modulus * 2 ^ 64 + (2 ^ 64) * modulus :=
        Nat.add_le_add_left (Nat.mul_le_mul_right modulus hs) _
      _ = (q + 4) * modulus * 2 ^ 64 := by ring

/-- Signed values of the three corrections, before encoding in machine words. -/
def matrixRemainder (lo mid top q : Nat) : Int × Int × Int :=
  ((lo : Int) + Int.ofNat (q * 2 ^ 21 % radix) - Int.ofNat (q % radix),
   (mid : Int) + Int.ofNat (q / 2 ^ 22) - Int.ofNat (q / radix),
   (top : Int) - (q : Int) * high)

theorem matrixRemainder_value (lo mid top q : Nat) :
    let t := matrixRemainder lo mid top q
    t.1 + radix * t.2.1 + radix ^ 2 * t.2.2 =
      (radixValue (lo, mid, top) : Int) - (q : Int) * modulus := by
  have d₀ := Nat.mod_add_div q radix
  have d₁ := Nat.mod_add_div (q * 2 ^ 21) radix
  have e : q * 2 ^ 21 / radix = q / 2 ^ 22 := by
    rw [show radix = 2 ^ 22 * 2 ^ 21 by decide, Nat.mul_div_mul_right _ _ (by decide)]
  rw [e] at d₁
  push_cast at d₀ d₁
  dsimp [matrixRemainder, radixValue]
  norm_num [radix, high, modulus, correction] at d₀ d₁ ⊢
  omega

/-- A negative top correction can only be −1. The low and middle
corrections may also be negative before the biased butterfly stores. -/
theorem matrixRemainder_bounds {lo mid top q w : Nat}
    (hl : lo < radix) (hm : mid < radix) (hv : radixValue (lo, mid, top) = w)
    (hq : q < 384 * radix) (h₀ : q * modulus ≤ w) (h₁ : w < (q + 4) * modulus) :
    let t := matrixRemainder lo mid top q
    (-(radix : Int)) < t.1 ∧ t.1 < 2 * radix ∧
      -(radix : Int) < t.2.1 ∧ t.2.1 < 2 * radix ∧
      (-1 : Int) ≤ t.2.2 ∧ t.2.2 < 4 * high := by
  have l₀ := Nat.mod_lt q (by decide : 0 < radix)
  have l₁ := Nat.mod_lt (q * 2 ^ 21) (by decide : 0 < radix)
  norm_num [matrixRemainder, radixValue, radix, high, modulus, correction, Nat.add_mul] at *
  omega

abbrev BitWords := Word × Word × Word

/-- Each column is strided by three words across the table's three rows. -/
def tableColumn (s : MachineState) (a : Word) (j : Nat) : BitWords :=
  (s.getMem (a + BitVec.ofNat 64 (2^64 - 1376 + 8*j)),
   s.getMem (a + BitVec.ofNat 64 (8*j)),
   s.getMem (a + BitVec.ofNat 64 (1376 + 8*j)))

private def wideAdd (lo hi x y : Word) : Word × Word :=
  let v := lo + x
  (v, hi + y + BinOp.sltu.eval v x)

private def columnProducts (x c : BitWords) : Word × Word :=
  let p := wideAdd (c.1 * x.1) (rv64_mulhu c.1 x.1)
    (c.2.1 * x.2.1) (rv64_mulhu c.2.1 x.2.1)
  wideAdd p.1 p.2 (c.2.2 * x.2.2) (rv64_mulhu c.2.2 x.2.2)

private def addColumnCarry (p : Word × Word) (carry : Word) : Word × Word :=
  let v := p.1 + carry
  (v, p.2 + BinOp.sltu.eval v carry)

private theorem addColumnCarry_eq (p : Word × Word) (c : Word) :
    addColumnCarry p c = wideAdd p.1 p.2 c 0#64 := by
  simp only [addColumnCarry, wideAdd, BitVec.add_zero]

private def radixColumn (lo hi mask : Word) : Word × Word :=
  (lo &&& mask, (lo >>> 43) ||| (hi <<< 21))

private def correctColumns (lo mid top q mask hi : Word) : BitWords :=
  (lo + ((q <<< 21) &&& mask) - (q &&& mask),
   mid + (q >>> 22) - (q >>> 43),
   top - q * hi)

private def finishMatrix (x c₂ rec : BitWords) (lo mid carry mask hi : Word) : BitWords :=
  let top := c₂.1 * x.1 + c₂.2.1 * x.2.1 + c₂.2.2 * x.2.2 + carry
  let q := rv64_mulhu rec.1 x.1 + rv64_mulhu rec.2.1 x.2.1 + rv64_mulhu rec.2.2 x.2.2
  correctColumns lo mid top q mask hi

private def matrixReduceWords (x c₀ c₁ c₂ rec : BitWords) (mask hi : Word) : BitWords :=
  let p₀ := columnProducts x c₀
  let r₀ := radixColumn p₀.1 p₀.2 mask
  let p₁ := columnProducts x c₁
  let p₁' := addColumnCarry p₁ r₀.2
  let r₁ := radixColumn p₁'.1 p₁'.2 mask
  finishMatrix x c₂ rec r₀.1 r₁.1 r₁.2 mask hi

/-- The arithmetic registers at the general butterfly's store boundary.
The top column and the final signed corrections use modular word arithmetic. -/
def matrixReduction (s : MachineState) : BitWords :=
  let a := s.getReg .x11
  matrixReduceWords (cell s (s.getReg .x10))
    (tableColumn s a 0) (tableColumn s a 1) (tableColumn s a 2) (tableColumn s a 3)
    (s.getReg .x3) (s.getReg .x5)


private def matrixLowCode := (code.drop butterflyWord).take 24
private def matrixMidCode := (code.drop 178).take 24
private def matrixTopCode := (code.drop 202).take 28

shrincs_block matrixLowBlock := symRun {} matrixLowCode 0x1000#64 24
shrincs_block matrixMidBlock := symRun {} matrixMidCode 0x1000#64 24
shrincs_block matrixTopBlock := symRun {} matrixTopCode 0x1000#64 28

private def operandRegs (s : MachineState) : BitWords :=
  (s.getReg .x12, s.getReg .x13, s.getReg .x14)

private theorem matrix_low_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 616#64) {right table : Nat}
    (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hra : right % 8 = 0) (hta : table % 8 = 0)
    (hrb : right + 24 ≤ MEMORY_BYTES) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES) :
    let x := cell s (s.getReg .x10)
    let p := columnProducts x (tableColumn s (s.getReg .x11) 0)
    ∃ t, Steps image s 24 42 t ∧ t.pc = entry + 712#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ operandRegs t = x ∧
      (t.getReg .x21, t.getReg .x20) = radixColumn p.1 p.2 (s.getReg .x3) := by
  have hcode : CodeAt image (entry + 616#64) matrixLowCode :=
    CodeAt.sub hc 154 24 (by rw [code_length]; decide)
  have run := symRun_reloc matrixLowBlock rfl hcode s hpc (by
    simp only [Result.obligs, matrixLowBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hr, ht]
    repeat' first | apply And.intro | apply access_center <;> first | assumption | decide | omega)
  let pc := matrixLowBlock.res.pc.eval s + (entry + 616#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 616#64 4192#64 712#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, rfl, ?_⟩
  simp only [SymState.toState_getReg, matrixLowBlock.res, RegFile.get,
    E.eval, tableColumn, cell, radixColumn, columnProducts, wideAdd, BinOp.eval, Prod.mk.injEq,
    show BitVec.ofNat 64 (2^64 - 1376 + 8*0) = 18446744073709550240#64 by rfl,
    show BitVec.ofNat 64 (8*0) = 0#64 by rfl,
    show BitVec.ofNat 64 (1376 + 8*0) = 1376#64 by rfl,
    BitVec.add_zero, BitVec.reduceToNat, Nat.reduceMod]
  exact ⟨True.intro, rfl⟩

set_option maxHeartbeats 600000 in
private theorem matrix_mid_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 712#64) {table : Nat}
    (ht : s.getReg .x11 = BitVec.ofNat 64 table) (hta : table % 8 = 0) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES) :
    let a := columnProducts (operandRegs s) (tableColumn s (s.getReg .x11) 1)
    let p := addColumnCarry a (s.getReg .x20)
    ∃ t, Steps image s 24 42 t ∧ t.pc = entry + 808#64 ∧
      RegsPreserved [.x15, .x16, .x17, .x18, .x19, .x20, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x22, t.getReg .x20) = radixColumn p.1 p.2 (s.getReg .x3) := by
  have hcode : CodeAt image (entry + 712#64) matrixMidCode :=
    CodeAt.sub hc 178 24 (by rw [code_length]; decide)
  have run := symRun_reloc matrixMidBlock rfl hcode s hpc (by
    simp only [Result.obligs, matrixMidBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht]
    repeat' first | apply And.intro | apply access_center <;> first | assumption | decide | omega)
  let pc := matrixMidBlock.res.pc.eval s + (entry + 712#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 712#64 4192#64 808#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, ?_⟩
  simp only [SymState.toState_getReg, matrixMidBlock.res, RegFile.get, E.eval,
    operandRegs, tableColumn, radixColumn, columnProducts, addColumnCarry, wideAdd, BinOp.eval,
    show BitVec.ofNat 64 (2^64 - 1376 + 8*1) = 18446744073709550248#64 by rfl,
    show BitVec.ofNat 64 (8*1) = 8#64 by rfl,
    show BitVec.ofNat 64 (1376 + 8*1) = 1384#64 by rfl,
    BitVec.reduceToNat, Nat.reduceMod, Prod.mk.injEq]
  exact ⟨True.intro, rfl⟩

private theorem matrix_top_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 808#64) {table : Nat}
    (ht : s.getReg .x11 = BitVec.ofNat 64 table) (hta : table % 8 = 0) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES) :
    let a := s.getReg .x11
    ∃ t, Steps image s 28 49 t ∧ t.pc = entry + 920#64 ∧
      RegsPreserved [.x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x21, t.getReg .x22, t.getReg .x16) =
        finishMatrix (operandRegs s) (tableColumn s a 2) (tableColumn s a 3)
          (s.getReg .x21) (s.getReg .x22) (s.getReg .x20) (s.getReg .x3) (s.getReg .x5) := by
  have hcode : CodeAt image (entry + 808#64) matrixTopCode :=
    CodeAt.sub hc 202 28 (by rw [code_length]; decide)
  have run := symRun_reloc matrixTopBlock rfl hcode s hpc (by
    simp only [Result.obligs, matrixTopBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, ht]
    repeat' first | apply And.intro | apply access_center <;> first | assumption | decide | omega)
  let pc := matrixTopBlock.res.pc.eval s + (entry + 808#64 - 0x1000#64)
  refine ⟨_, run, bv_reloc_off entry 808#64 4208#64 920#64 rfl,
    SymState.regsPreserved rfl s pc, SymState.memEq_of_nil rfl s pc, ?_⟩
  simp only [SymState.toState_getReg, matrixTopBlock.res, RegFile.get, E.eval,
    tableColumn, operandRegs, finishMatrix, correctColumns, BinOp.eval,
    show BitVec.ofNat 64 (2^64 - 1376 + 8*2) = 18446744073709550256#64 by rfl,
    show BitVec.ofNat 64 (8*2) = 16#64 by rfl,
    show BitVec.ofNat 64 (1376 + 8*2) = 1392#64 by rfl,
    show BitVec.ofNat 64 (2^64 - 1376 + 8*3) = 18446744073709550264#64 by rfl,
    show BitVec.ofNat 64 (8*3) = 24#64 by rfl,
    show BitVec.ofNat 64 (1376 + 8*3) = 1400#64 by rfl,
    BitVec.add_assoc, BitVec.reduceToNat, Nat.reduceMod]

/-- Execute the three product columns, reciprocal products and signed corrections
for a general twiddle. The reads can overlap because the block writes no memory. -/
theorem matrix_reduce_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 616#64) {right table : Nat}
    (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hra : right % 8 = 0) (hta : table % 8 = 0)
    (hrb : right + 24 ≤ MEMORY_BYTES) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 76 133 t ∧ t.pc = entry + 920#64 ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      (t.getReg .x21, t.getReg .x22, t.getReg .x16) = matrixReduction s := by
  obtain ⟨u, hsu, hu, ru, mu, xu, eu⟩ := matrix_low_run hc s hpc hr ht hra hta hrb htb
  obtain ⟨v, huv, hv, rv, mv, ev⟩ :=
    matrix_mid_run hc u hu ((ru .x11 (by decide)).trans ht) hta htb
  obtain ⟨t, hvt, hpc', rt, mt, et⟩ :=
    matrix_top_run hc v hv ((rv .x11 (by decide)).trans ((ru .x11 (by decide)).trans ht)) hta htb
  refine ⟨t, (hsu.trans huv).trans hvt, hpc', ?_, fun a => ((mt a).trans (mv a)).trans (mu a), ?_⟩
  · intro r h
    exact (rt r (fun e => h (by simp_all))).trans
      ((rv r (fun e => h (by simp_all))).trans (ru r (fun e => h (by simp_all))))
  · have xv : operandRegs v = operandRegs u := by
      simp only [operandRegs, rv .x12 (by decide), rv .x13 (by decide), rv .x14 (by decide)]
    have eu₀ : u.getReg .x21 = _ := congrArg Prod.fst eu
    have eu₁ : u.getReg .x20 = _ := congrArg Prod.snd eu
    rw [xu, ru .x11 (by decide), ru .x3 (by decide), eu₁] at ev
    simp only [tableColumn, mu] at ev
    have ev₀ : v.getReg .x22 = _ := congrArg Prod.fst ev
    have ev₁ : v.getReg .x20 = _ := congrArg Prod.snd ev
    rw [xv, xu, rv .x11 (by decide), ru .x11 (by decide),
      rv .x3 (by decide), ru .x3 (by decide), rv .x5 (by decide), ru .x5 (by decide),
      rv .x21 (by decide), eu₀, ev₀, ev₁] at et
    simp only [tableColumn, cell, mv, mu] at et
    exact et

/-- Execute the general butterfly through the return, with only the two
work cells changed. At a later-coset twist the left cell is seeded with the bias. -/
theorem matrix_butterfly_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 616#64) {left right table : Nat}
    (hl : s.getReg .x9 = BitVec.ofNat 64 left) (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hla : left % 8 = 0) (hra : right % 8 = 0) (hta : table % 8 = 0)
    (hlb : left + 24 ≤ MEMORY_BYTES) (hrb : right + 24 ≤ MEMORY_BYTES) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left) :
    let a := cell s (s.getReg .x9)
    let b := matrixReduction s
    ∃ t, Steps image s 92 149 t ∧ t.pc = (s.getReg .x31 &&& ~~~1#64) ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22] s t ∧
      MemEqOutside [(left, left + 24), (right, right + 24)] s t ∧
      cell t (s.getReg .x9) = (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) ∧
      cell t (s.getReg .x10) = (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2) := by
  obtain ⟨u, hsu, hu, ru, mu, eu⟩ := matrix_reduce_run hc s hpc hr ht hra hta hrb htb
  obtain ⟨v, huv, hv, rv, mv, sum, diff⟩ :=
    butterfly_combine_run hc u hu ((ru .x9 (by decide)).trans hl) ((ru .x10 (by decide)).trans hr)
      hla hra hlb hrb hsep
  let t := v.setPC (v.getReg .x31 &&& ~~~1#64)
  have ax : cell u (u.getReg .x9) = cell s (s.getReg .x9) := by
    simp only [cell, ru .x9 (by decide), mu]
  refine ⟨t, (hsu.trans huv).trans (butterfly_return hc v hv), ?_, ?_, ?_, ?_, ?_⟩
  · change (v.getReg .x31 &&& ~~~1#64) = _
    rw [rv .x31 (by decide), ru .x31 (by decide)]
  · exact (ru.trans rv (fun _ e => e) (by simp)).trans
      (setPC_regsPreserved [] v _) (fun _ e => e) (by simp)
  · exact fun a hout => (mv a hout).trans (mu a)
  · change cell v (s.getReg .x9) = _
    rwa [ax, ru .x9 (by decide), congrArg Prod.fst eu, congrArg (·.2.1) eu, congrArg (·.2.2) eu] at sum
  · change cell v (s.getReg .x10) = _
    rwa [ax, ru .x10 (by decide), congrArg Prod.fst eu, congrArg (·.2.1) eu, congrArg (·.2.2) eu] at diff

private def wideValue (p : Word × Word) : Nat := p.1.toNat + 2 ^ 64 * p.2.toNat

private theorem wideAdd_value (lo hi x y : Word)
    (h : wideValue (lo, hi) + wideValue (x, y) < 2 ^ 128) :
    wideValue (wideAdd lo hi x y) = wideValue (lo, hi) + wideValue (x, y) := by
  let c := BinOp.sltu.eval (lo + x) x
  have hcarry : (lo + x).toNat + 2 ^ 64 * c.toNat = lo.toNat + x.toNat ∧ c.toNat ≤ 1 := by
    have := lo.isLt
    have := x.isLt
    simp only [c, BinOp.eval, BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
    split_ifs <;> simp only [BitVec.reduceToNat] <;> omega
  change (lo + x).toNat + 2 ^ 64 * (hi + y + c).toNat = _
  simp only [wideValue] at h ⊢
  simp only [BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (by omega : hi.toNat + y.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : hi.toNat + y.toNat + c.toNat < 2 ^ 64)]
  rw [BitVec.toNat_add] at hcarry
  omega

private theorem product_wide (a b : Word) :
    wideValue (a * b, rv64_mulhu a b) = a.toNat * b.toNat := by
  unfold wideValue
  simp only [BitVec.toNat_mul, ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat]
  exact Nat.mod_add_div _ _

private def wordNats (x : BitWords) : Words := (x.1.toNat, x.2.1.toNat, x.2.2.toNat)

private theorem columnProducts_value (x c : BitWords)
    (h : matrixProduct (wordNats x) (wordNats c) < 2 ^ 128) :
    wideValue (columnProducts x c) = matrixProduct (wordNats x) (wordNats c) := by
  have hp := product_wide c.1 x.1
  have hq := product_wide c.2.1 x.2.1
  have hr := product_wide c.2.2 x.2.2
  simp only [matrixProduct, wordNats, Nat.mul_comm x.1.toNat, Nat.mul_comm x.2.1.toNat,
    Nat.mul_comm x.2.2.toNat] at h ⊢
  let p := wideAdd (c.1 * x.1) (rv64_mulhu c.1 x.1)
    (c.2.1 * x.2.1) (rv64_mulhu c.2.1 x.2.1)
  have ep : wideValue p = c.1.toNat * x.1.toNat + c.2.1.toNat * x.2.1.toNat := by
    dsimp only [p]
    rw [wideAdd_value, hp, hq]
    rw [hp, hq]
    omega
  change wideValue (wideAdd p.1 p.2 (c.2.2 * x.2.2) (rv64_mulhu c.2.2 x.2.2)) = _
  rw [wideAdd_value, show (p.1, p.2) = p from Prod.mk.eta, ep, hr]
  rw [show (p.1, p.2) = p from Prod.mk.eta, ep, hr]
  exact h

private theorem radixColumn_value (p : Word × Word) (mask : Word)
    (hm : mask = BitVec.ofNat 64 (radix - 1)) (h : wideValue p < 2 ^ 107) :
    let r := radixColumn p.1 p.2 mask
    r.1.toNat = wideValue p % radix ∧ r.2.toNat = wideValue p / radix := by
  have hs : (p.1 >>> 43).toNat < 2 ^ 21 := by
    rw [word_shr_nat]
    have := p.1.isLt
    omega
  have hi : p.2.toNat < 2 ^ 43 := by unfold wideValue at h; omega
  have hm' := ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.bv_and_mask_toNat p.1 43 (by decide)
  unfold wideValue
  intro r
  constructor
  · change (p.1 &&& mask).toNat = _
    rw [hm, hm']
    change p.1.toNat % radix = _
    norm_num [radix]
    omega
  · change ((p.1 >>> 43) ||| (p.2 <<< 21)).toNat = _
    rw [BitVec.or_comm, word_join_nat _ _ 21 (by decide) hs, word_shr_nat,
      show 64 - 21 = 43 by decide, Nat.mod_eq_of_lt hi]
    norm_num [radix]
    omega

private theorem matrixProduct_bound (x c : Words)
    (hx : x.1 < 128 * radix ∧ x.2.1 < 128 * radix ∧ x.2.2 < 128 * radix)
    (hc : c.1 < radix ∧ c.2.1 < radix ∧ c.2.2 < radix) :
    matrixProduct x c < 3 * 128 * radix ^ 2 := by
  have product (a b : Nat) (ha : a < 128 * radix) (hb : b < radix) :
      a * b < 128 * radix * radix := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have h₀ := product _ _ hx.1 hc.1
  have h₁ := product _ _ hx.2.1 hc.2.1
  have h₂ := product _ _ hx.2.2 hc.2.2
  unfold matrixProduct
  norm_num [radix] at h₀ h₁ h₂ ⊢
  omega

private theorem matrixDigits (x c₀ c₁ c₂ : BitWords) (mask : Word)
    (hx : (wordNats x).1 < 128 * radix ∧
      (wordNats x).2.1 < 128 * radix ∧ (wordNats x).2.2 < 128 * radix)
    (hc₀ : (wordNats c₀).1 < radix ∧ (wordNats c₀).2.1 < radix ∧ (wordNats c₀).2.2 < radix)
    (hc₁ : (wordNats c₁).1 < radix ∧ (wordNats c₁).2.1 < radix ∧ (wordNats c₁).2.2 < radix)
    (hm : mask = BitVec.ofNat 64 (radix - 1)) :
    let a := matrixProduct (wordNats x) (wordNats c₀)
    let b := matrixProduct (wordNats x) (wordNats c₁) + a / radix
    let top := matrixProduct (wordNats x) (wordNats c₂) + b / radix
    let p₀ := columnProducts x c₀
    let r₀ := radixColumn p₀.1 p₀.2 mask
    let p₁ := columnProducts x c₁
    let p₁' := addColumnCarry p₁ r₀.2
    let r₁ := radixColumn p₁'.1 p₁'.2 mask
    r₀.1.toNat = a % radix ∧ r₁.1.toNat = b % radix ∧
      (c₂.1 * x.1 + c₂.2.1 * x.2.1 + c₂.2.2 * x.2.2 + r₁.2) = BitVec.ofNat 64 top := by
  intro a b top p₀ r₀ p₁ p₁' r₁
  have ha : a < 3 * 128 * radix ^ 2 := matrixProduct_bound _ _ hx hc₀
  have hb₀ := matrixProduct_bound _ _ hx hc₁
  have hb : b < 2 ^ 107 := by
    dsimp only [b]
    norm_num [radix] at ha hb₀ ⊢
    omega
  have e₀ : wideValue p₀ = a := columnProducts_value _ _ (ha.trans (by decide))
  have er₀ : r₀.1.toNat = a % radix ∧ r₀.2.toNat = a / radix := by
    simpa only [e₀] using radixColumn_value p₀ mask hm (e₀ ▸ ha.trans (by decide))
  have e₁ : wideValue p₁ = matrixProduct (wordNats x) (wordNats c₁) :=
    columnProducts_value _ _ (hb₀.trans (by decide))
  have ec : wideValue (r₀.2, 0#64) = a / radix := by
    simp [wideValue, er₀.2]
  have e₁' : wideValue p₁' = b := by
    dsimp only [p₁']
    rw [addColumnCarry_eq, wideAdd_value, show (p₁.1, p₁.2) = p₁ from Prod.mk.eta, e₁, ec]
    rw [show (p₁.1, p₁.2) = p₁ from Prod.mk.eta, e₁, ec]
    exact hb.trans (by decide)
  have er₁ : r₁.1.toNat = b % radix ∧ r₁.2.toNat = b / radix := by
    simpa only [e₁'] using radixColumn_value p₁' mask hm (e₁' ▸ hb)
  refine ⟨er₀.1, er₁.1, ?_⟩
  have e₂ := congrArg (BitVec.ofNat 64) er₁.2
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at e₂
  rw [e₂]
  dsimp only [top, matrixProduct, wordNats]
  rw [Nat.mul_comm x.1.toNat, Nat.mul_comm x.2.1.toNat, Nat.mul_comm x.2.2.toNat]
  simp only [← bv_ofNat_add, ← ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.bv_ofNat_mul,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem matrixQuotient_word (a r : Word) (z : Nat)
    (hr : r.toNat = z * 2 ^ 64 / modulus) :
    (rv64_mulhu r a).toNat = matrixQuotient a.toNat z := by
  rw [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat, hr,
    Nat.mul_comm, matrixQuotient]

private theorem matrixEstimate_word (x r : BitWords) (z : Words)
    (hx : (wordNats x).1 < 128 * radix ∧
      (wordNats x).2.1 < 128 * radix ∧ (wordNats x).2.2 < 128 * radix)
    (hz : z.1 < modulus ∧ z.2.1 < modulus ∧ z.2.2 < modulus)
    (hr : wordNats r = (z.1 * 2 ^ 64 / modulus, z.2.1 * 2 ^ 64 / modulus, z.2.2 * 2 ^ 64 / modulus)) :
    (rv64_mulhu r.1 x.1 + rv64_mulhu r.2.1 x.2.1 + rv64_mulhu r.2.2 x.2.2).toNat =
      matrixEstimate (wordNats x) z := by
  have h₀ := matrixQuotient_word x.1 r.1 z.1 (congrArg Prod.fst hr)
  have h₁ := matrixQuotient_word x.2.1 r.2.1 z.2.1 (congrArg (·.2.1) hr)
  have h₂ := matrixQuotient_word x.2.2 r.2.2 z.2.2 (congrArg (·.2.2) hr)
  have hq : matrixEstimate (wordNats x) z < 2 ^ 64 :=
    (matrixEstimate_bounds _ _ hx hz).1.trans (by decide)
  rw [word_add_nat, word_add_nat, h₀, h₁, h₂]
  · rfl
  · rw [h₀, h₁]
    exact (Nat.le_add_right ..).trans_lt hq
  · simp only [BitVec.toNat_add, h₀, h₁, h₂]
    exact (Nat.add_le_add_right (Nat.mod_le ..) _).trans_lt hq

/-- A loaded multiplication matrix with its three field residues and fixed-point reciprocals. -/
structure MatrixAt (s : MachineState) (a : Word) (z : Words) : Prop where
  low : wordNats (tableColumn s a 0) = ((radixWords z.1).1, (radixWords z.2.1).1, (radixWords z.2.2).1)
  mid : wordNats (tableColumn s a 1) = ((radixWords z.1).2.1, (radixWords z.2.1).2.1, (radixWords z.2.2).2.1)
  high : wordNats (tableColumn s a 2) = ((radixWords z.1).2.2, (radixWords z.2.1).2.2, (radixWords z.2.2).2.2)
  recip : wordNats (tableColumn s a 3) =
    (z.1 * 2 ^ 64 / modulus, z.2.1 * 2 ^ 64 / modulus, z.2.2 * 2 ^ 64 / modulus)

private theorem unpackRadix (n : Nat) : radixValue (radixWords n) = n := by
  have h₀ := Nat.mod_add_div n radix
  have h₁ := Nat.mod_add_div (n / radix) radix
  rw [Nat.div_div_eq_div_mul] at h₁
  norm_num [radix, radixValue, radixWords] at h₀ h₁ ⊢
  omega

private theorem product_columns (x z : Words) :
    let a := matrixProduct x ((radixWords z.1).1, (radixWords z.2.1).1, (radixWords z.2.2).1)
    let b := matrixProduct x ((radixWords z.1).2.1, (radixWords z.2.1).2.1, (radixWords z.2.2).2.1)
    let c := matrixProduct x ((radixWords z.1).2.2, (radixWords z.2.1).2.2, (radixWords z.2.2).2.2)
    radixValue (a % radix, (b + a / radix) % radix, c + (b + a / radix) / radix) =
      matrixProduct x z := by
  intro a b c
  rw [show (a % radix, (b + a / radix) % radix, c + (b + a / radix) / radix) =
    carryLimbs (a,b,c) from rfl, carryLimbs_value]
  calc
    _ = matrixProduct x (radixValue (radixWords z.1), radixValue (radixWords z.2.1),
      radixValue (radixWords z.2.2)) := by dsimp [radixValue, matrixProduct, a, b, c]; ring
    _ = _ := by simp only [unpackRadix]

private theorem word_for_nat (w : Word) {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem matrixCorrection_word (lo mid q : Word) (top : Nat) :
    let mask := BitVec.ofNat 64 (radix - 1)
    let w := matrixRemainder lo.toNat mid.toNat top q.toNat
    (lo + ((q <<< 21) &&& mask) - (q &&& mask),
     mid + (q >>> 22) - (q >>> 43),
     BitVec.ofNat 64 top - q * BitVec.ofNat 64 high) =
      (BitVec.ofInt 64 w.1, BitVec.ofInt 64 w.2.1, BitVec.ofInt 64 w.2.2) := by
  intro mask w
  have hm (x : Word) : (x &&& mask).toNat = x.toNat % radix :=
    ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.bv_and_mask_toNat x 43 (by decide)
  have hs : ((q <<< 21) &&& mask).toNat = q.toNat * 2 ^ 21 % radix := by
    rw [hm, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_mod_of_dvd _ (by decide)]
  simp only [w, matrixRemainder, sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
    BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    show ∀ n : Nat, BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n from fun _ => rfl]
  rw [← word_for_nat _ hs, ← word_for_nat _ (hm q), ← word_for_nat _ (word_shr_nat q 22),
    ← word_for_nat _ (word_shr_nat q 43)]

/-- Interpret the overflowing register computations as three signed limbs.
The three bounds include all possible loose inputs, even when a correction
is negative and represented by a word near 2^64. -/
theorem matrixReduction_spec (s : MachineState) (z : Words)
    (ht : MatrixAt s (s.getReg .x11) z)
    (hx : let x := cellLimbs s (s.getReg .x10)
      x.1 < 128 * radix ∧ x.2.1 < 128 * radix ∧ x.2.2 < 128 * radix)
    (hz : z.1 < modulus ∧ z.2.1 < modulus ∧ z.2.2 < modulus)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hh : s.getReg .x5 = BitVec.ofNat 64 high) :
    let x := cellLimbs s (s.getReg .x10)
    ∃ t : Int × Int × Int,
      matrixReduction s = (BitVec.ofInt 64 t.1, BitVec.ofInt 64 t.2.1, BitVec.ofInt 64 t.2.2) ∧
      t.1 + radix * t.2.1 + radix ^ 2 * t.2.2 =
        (matrixProduct x z : Int) - (matrixEstimate x z : Int) * modulus ∧
      (-(radix : Int)) < t.1 ∧ t.1 < 2 * radix ∧
      (-(radix : Int)) < t.2.1 ∧ t.2.1 < 2 * radix ∧ (-1 : Int) ≤ t.2.2 ∧ t.2.2 < 4 * high := by
  let x := cell s (s.getReg .x10)
  let c₀ := tableColumn s (s.getReg .x11) 0
  let c₁ := tableColumn s (s.getReg .x11) 1
  let c₂ := tableColumn s (s.getReg .x11) 2
  let reciprocals := tableColumn s (s.getReg .x11) 3
  have hr : 0 < radix := by decide
  have hc₀ : (wordNats c₀).1 < radix ∧ (wordNats c₀).2.1 < radix ∧ (wordNats c₀).2.2 < radix := by
    rw [ht.low]
    exact ⟨Nat.mod_lt _ hr, Nat.mod_lt _ hr, Nat.mod_lt _ hr⟩
  have hc₁ : (wordNats c₁).1 < radix ∧ (wordNats c₁).2.1 < radix ∧ (wordNats c₁).2.2 < radix := by
    rw [ht.mid]
    exact ⟨Nat.mod_lt _ hr, Nat.mod_lt _ hr, Nat.mod_lt _ hr⟩
  obtain ⟨e₀, e₁, e₂⟩ := matrixDigits x c₀ c₁ c₂ (s.getReg .x3) hx hc₀ hc₁ hm
  let a := matrixProduct (wordNats x) (wordNats c₀)
  let b := matrixProduct (wordNats x) (wordNats c₁) + a / radix
  let top := matrixProduct (wordNats x) (wordNats c₂) + b / radix
  let q := matrixEstimate (wordNats x) z
  have eq := matrixEstimate_word x reciprocals z hx hz ht.recip
  have ev : radixValue (a % radix, b % radix, top) = matrixProduct (wordNats x) z := by
    dsimp only [top, b, a]
    rw [ht.low, ht.mid, ht.high]
    exact product_columns _ _
  obtain ⟨hq, h₀, h₁⟩ := matrixEstimate_bounds (wordNats x) z hx hz
  let t := matrixRemainder (a % radix) (b % radix) top q
  refine ⟨t, ?_, ?_, matrixRemainder_bounds (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) ev hq h₀ h₁⟩
  · let p₀ := columnProducts x c₀
    let r₀ := radixColumn p₀.1 p₀.2 (s.getReg .x3)
    let p₁ := columnProducts x c₁
    let p₁' := addColumnCarry p₁ r₀.2
    let r₁ := radixColumn p₁'.1 p₁'.2 (s.getReg .x3)
    let qw := rv64_mulhu reciprocals.1 x.1 + rv64_mulhu reciprocals.2.1 x.2.1 +
      rv64_mulhu reciprocals.2.2 x.2.2
    change r₀.1.toNat = a % radix at e₀
    change r₁.1.toNat = b % radix at e₁
    change qw.toNat = q at eq
    have link := matrixCorrection_word r₀.1 r₁.1 qw top
    dsimp only at link
    rw [e₀, e₁, eq] at link
    change correctColumns r₀.1 r₁.1
      (c₂.1 * x.1 + c₂.2.1 * x.2.1 + c₂.2.2 * x.2.2 + r₁.2) qw
      (s.getReg .x3) (s.getReg .x5) = _
    have etop : c₂.1 * x.1 + c₂.2.1 * x.2.1 + c₂.2.2 * x.2.2 + r₁.2 = BitVec.ofNat 64 top := e₂
    rw [etop, hm, hh]
    exact link
  · rw [matrixRemainder_value, ev]
    rfl

/-- Read the matrix in the same row-major order as its embedded words. -/
def matrixReadWords (s : MachineState) (a : Word) : List Nat :=
  let lo := wordNats (tableColumn s a 0)
  let mid := wordNats (tableColumn s a 1)
  let hi := wordNats (tableColumn s a 2)
  let recip := wordNats (tableColumn s a 3)
  [lo.1, mid.1, hi.1, lo.2.1, mid.2.1, hi.2.1, lo.2.2, mid.2.2, hi.2.2,
    recip.1, recip.2.1, recip.2.2]

private theorem wordBytes_read (n : Nat) : bytesToWordLE (wordBytes n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have j : i / 8 < 8 := by omega
  have h := congrArg (fun w : Byte => w.getLsbD (i % 8))
    (extractByte_bytesToWordLE (wordBytes n) (i / 8) j)
  rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at h
  rw [h, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  rw [wordBytes, List.getElem?_eq_getElem (by simpa using j), Option.getD_some,
    List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat, decide_eq_true (by omega),
    Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  congr 1
  omega

private theorem matrix_word_bound (weight : Nat) : ∀ w ∈ matrixWords weight, w < 2 ^ 64 := by
  have hm : 0 < modulus := by decide
  have cap : modulus < radix ^ 3 := by decide
  have small : radix < 2 ^ 64 := by decide
  have digit {n : Nat} (h : n < modulus) :
      (radixWords n).1 < 2 ^ 64 ∧ (radixWords n).2.1 < 2 ^ 64 ∧ (radixWords n).2.2 < 2 ^ 64 ∧
      n * 2 ^ 64 / modulus < 2 ^ 64 := by
    refine ⟨(Nat.mod_lt _ (by decide : 0 < radix)).trans small,
      (Nat.mod_lt _ (by decide : 0 < radix)).trans small, ?_, ?_⟩
    · apply Nat.lt_trans _ small
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix ^ 2)).2
      exact h.trans (cap.trans_eq (by decide))
    · apply (Nat.div_lt_iff_lt_mul hm).2
      rw [mul_comm (2 ^ 64)]
      exact Nat.mul_lt_mul_of_pos_right h (by decide)
  have a := digit (Nat.mod_lt weight hm)
  have b := digit (Nat.mod_lt (weight * radix) hm)
  have c := digit (Nat.mod_lt (weight * radix ^ 2) hm)
  intro w hw
  simp only [matrixWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a.1, a.2.1, a.2.2.1, b.1, b.2.1, b.2.2.1, c.1, c.2.1, c.2.2.1, a.2.2.2, b.2.2.2, c.2.2.2]

private theorem word_slice (ws : List Nat) (j : Nat) (hj : j < ws.length) :
    ((ws.flatMap wordBytes).drop (8*j)).take 8 = wordBytes ws[j] := by
  have len : ((ws.take j).flatMap wordBytes).length = 8*j := by
    rw [flatMap_length _ 8 wordBytes_length, List.length_take, Nat.min_eq_left hj.le, Nat.mul_comm]
  conv_lhs => rw [← List.take_append_drop j ws, List.drop_eq_getElem_cons hj]
  rw [List.flatMap_append, List.flatMap_cons, ← len, List.drop_append_length,
    ← wordBytes_length ws[j], List.take_append_length]

theorem header_read (i : Nat) (hi : i < 7) :
    bytesToWordLE ((data.drop (8*i)).take 8) = BitVec.ofNat 64 (headerWords[i]'hi) := by
  have hdr : (headerWords.flatMap wordBytes).length = 56 := by rfl
  unfold data
  rw [List.append_assoc, List.drop_append_of_le_length (by omega : 8*i ≤ (headerWords.flatMap wordBytes).length),
    List.take_append_of_le_length (by simp only [List.length_drop]; omega),
    word_slice _ _ hi, wordBytes_read]

private theorem matrixReadWords_ofFn (s : MachineState) (a : Word) :
    matrixReadWords s a = List.ofFn (fun j : Fin 12 => (s.getMem (a + cellDelta j)).toNat) := by
  simp only [matrixReadWords, wordNats, tableColumn, List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem record_projection (v : Nat → Words) (r : Nat → Nat) (j : Nat) (hj : j < 12) :
    [(v (lane j)).1, (v (lane j)).2.1, (v (lane j)).2.2, r (lane j)][part j]'(by
      change part j < 4
      unfold part; split <;> omega) =
    [(v 0).1, (v 0).2.1, (v 0).2.2, (v 1).1, (v 1).2.1, (v 1).2.2,
      (v 2).1, (v 2).2.1, (v 2).2.2, r 0, r 1, r 2][j]'hj := by
  interval_cases j <;> rfl

private theorem record_slot (w j : Nat) (hj : j < 12)
    (hs : part j < (recordWords (w * radix ^ lane j % modulus)).length)
    (hw : j < (matrixWords w).length) :
    (recordWords (w * radix ^ lane j % modulus))[part j] =
    (matrixWords w)[j] := by
  let z := fun d => w * radix ^ d % modulus
  have key := record_projection (fun d => radixWords (z d)) (fun d => z d * 2^64 / modulus) j hj
  simpa only [z, recordWords, matrixWords, pow_zero, pow_one, Nat.mul_one] using key

/-- Reassemble the logical matrix in the same order used by the field
proof, reading four words from each of three nonadjacent records. -/
private theorem matrix_read_at (s : MachineState) (a : Word) (base weight : Nat)
    (row : ∀ d < 3, (data.drop (base + 1376*d)).take 32 =
      (recordWords (weight * radix ^ d % modulus)).flatMap wordBytes)
    (loaded : ∀ j < 12, s.getMem (a + cellDelta j) =
      bytesToWordLE ((data.drop (base + 8*cellIndex j)).take 8)) :
    matrixReadWords s a = matrixWords weight := by
  rw [matrixReadWords_ofFn]
  apply List.ext_getElem (by rw [List.length_ofFn]; rfl)
  intro j hj bound
  have small : j < 12 := by simpa only [List.length_ofFn] using hj
  have hl : lane j < 3 := by unfold lane; split <;> omega
  have hp : part j < 4 := by unfold part; split <;> omega
  have lim : part j < (recordWords (weight * radix ^ lane j % modulus)).length := hp
  have slice : (data.drop (base + 8*cellIndex j)).take 8 =
      ((((data.drop (base + 1376*lane j)).take 32).drop (8*part j)).take 8) := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega : 8 ≤ 32 - 8*part j),
      List.drop_drop, show base + 8*cellIndex j = base + 1376*lane j + 8*part j by unfold cellIndex; omega]
  rw [List.getElem_ofFn, loaded j small, slice, row _ hl, word_slice _ _ lim,
    record_slot weight j small lim bound, wordBytes_read]
  exact bv_ofNat_toNat_of_lt (matrix_word_bound _ _ (List.getElem_mem _))

theorem twist_matrix_read (s : MachineState) (a : Word) {i : Nat} (hi : i < 627)
    (loaded : ∀ j < 12, s.getMem (a + cellDelta j) =
      bytesToWordLE ((data.drop (56 + 32*i + 8*cellIndex j)).take 8)) :
    matrixReadWords s a = matrixWords (2 ^ i % modulus) :=
  matrix_read_at s a (56 + 32*i) _ (twist_data_row i hi) loaded

theorem twiddle_matrix_read (s : MachineState) (a : Word) {i : Nat} (pos : 0 < i) (hi : i < 512)
    (loaded : ∀ j < 12, s.getMem (a + cellDelta j) =
      bytesToWordLE ((data.drop (22776 + 96*i + 8*cellIndex j)).take 8)) :
    matrixReadWords s a = matrixWords (root1024 ^ i % modulus) :=
  matrix_read_at s a (22776 + 96*i) _ (twiddle_data_row i pos hi) loaded

/-- Lift the twelve loaded words of a generated row to the column view. -/
theorem matrixAt_words (s : MachineState) (a : Word) (weight : Nat)
    (h : matrixReadWords s a = matrixWords weight) :
    MatrixAt s a (weight % modulus, weight * radix % modulus, weight * radix ^ 2 % modulus) := by
  simp only [matrixReadWords, matrixWords, List.cons.injEq, and_true] at h
  obtain ⟨l₀, m₀, h₀, l₁, m₁, h₁, l₂, m₂, h₂, r₀, r₁, r₂⟩ := h
  exact ⟨Prod.ext l₀ (Prod.ext l₁ l₂), Prod.ext m₀ (Prod.ext m₁ m₂),
    Prod.ext h₀ (Prod.ext h₁ h₂), Prod.ext r₀ (Prod.ext r₁ r₂)⟩

/-- The signed limbs of a generated matrix represent multiplication by its weight. -/
theorem matrixReduction_weight (s : MachineState) (weight : Nat)
    (ht : matrixReadWords s (s.getReg .x11) = matrixWords weight)
    (hx : let x := cellLimbs s (s.getReg .x10)
      x.1 < 128 * radix ∧ x.2.1 < 128 * radix ∧ x.2.2 < 128 * radix)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hh : s.getReg .x5 = BitVec.ofNat 64 high) :
    let x := cellLimbs s (s.getReg .x10)
    ∃ t : Int × Int × Int,
      matrixReduction s = (BitVec.ofInt 64 t.1, BitVec.ofInt 64 t.2.1, BitVec.ofInt 64 t.2.2) ∧
      ((t.1 + radix * t.2.1 + radix ^ 2 * t.2.2 : Int) : ZMod modulus) =
        (radixValue x : ZMod modulus) * (weight : ZMod modulus) ∧
      (-(radix : Int)) < t.1 ∧ t.1 < 2 * radix ∧
      (-(radix : Int)) < t.2.1 ∧ t.2.1 < 2 * radix ∧ (-1 : Int) ≤ t.2.2 ∧ t.2.2 < 4 * high := by
  let z := (weight % modulus, weight * radix % modulus, weight * radix ^ 2 % modulus)
  have hp : 0 < modulus := by decide
  obtain ⟨t, hbits, hvalue, hb⟩ := matrixReduction_spec s z (matrixAt_words s _ _ ht) hx
    ⟨Nat.mod_lt _ hp, Nat.mod_lt _ hp, Nat.mod_lt _ hp⟩ hm hh
  refine ⟨t, hbits, ?_, hb⟩
  rw [hvalue]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero]
  simp only [matrixProduct, radixValue, z, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_mod]
  ring

private theorem twist_call {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 100#64) :
    Steps image s 1 1 ((s.setReg .x31 (entry + 104#64)).setPC (entry + 616#64)) := by
  have hf : fetch image s = some (.base (.JAL .x31 516#21)) := by
    rw [CodeAt.fetch_at hc 25 0x20400fef#32 rfl s hpc]
    rfl
  have hs : ordinaryStep s (.base (.JAL .x31 516#21)) =
      some ((s.setReg .x31 (entry + 104#64)).setPC (entry + 616#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hpc, signExtend21, BitVec.add_assoc]
  exact Steps.step hf hs (Steps.refl _)

private theorem twist_jump {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 104#64) :
    Steps image s 1 1 (s.setPC (entry + 188#64)) := by
  have hf : fetch image s = some (.base (.JAL .x0 84#21)) := by
    rw [CodeAt.fetch_at hc 26 0x0540006f#32 rfl s hpc]
    rfl
  have hs : ordinaryStep s (.base (.JAL .x0 84#21)) = some (s.setPC (entry + 188#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hpc,
      signExtend21, BitVec.add_assoc]
  exact Steps.step hf hs (Steps.refl _)

private theorem core_return_address {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (off : Nat) (he : off % 2 = 0) (hb : off ≤ 984) :
    (entry + BitVec.ofNat 64 off) &&& ~~~1#64 = entry + BitVec.ofNat 64 off := by
  let a := entry + BitVec.ofNat 64 off
  have ha : a.toNat % 2 = 0 := by
    have h := hc.2.2.1
    rw [code_length] at h
    have halign := hc.2.1
    dsimp only [a]
    rw [BitVec.toNat_add]
    rw [bv_ofNat_toNat_of_lt (by omega : off < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : entry.toNat + off < 2 ^ 64)]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hi]
  by_cases e : i = 0
  · subst i
    have hzero : a.getLsbD 0 = false := (Nat.mod_two_eq_zero_iff_testBit_zero).mp ha
    change (a.getLsbD 0 && (true && !(1#64).getLsbD 0)) = a.getLsbD 0
    simp only [hzero, Bool.false_and]
  · have ho : (1#64).getLsbD i = false := by
      change Nat.testBit 1 i = false
      cases hbit : Nat.testBit 1 i
      · rfl
      · exact (e (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit)).elim
    simp only [ho, Bool.not_false, Bool.and_true]

/-- At the later-coset call site, the work cell already holds the bias.
This call, return and copyback leave both cells equal to bias plus the product. -/
theorem twist_copyback_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hpc : s.pc = entry + 100#64) {left right table : Nat}
    (hl : s.getReg .x9 = BitVec.ofNat 64 left) (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hla : left % 8 = 0) (hra : right % 8 = 0) (hta : table % 8 = 0)
    (hlb : left + 24 ≤ MEMORY_BYTES) (hrb : right + 24 ≤ MEMORY_BYTES) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left) :
    let a := cell s (s.getReg .x9)
    let b := matrixReduction s
    let out := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    ∃ t, Steps image s 104 161 t ∧ t.pc = entry + 252#64 ∧
      RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22, .x24, .x31] s t ∧
      MemEqOutside [(left, left + 24), (right, right + 24)] s t ∧
      cell t (s.getReg .x9) = out ∧ cell t (s.getReg .x10) = out ∧
      t.getReg .x10 = s.getReg .x10 + 24#64 ∧
      t.getReg .x11 = s.getReg .x11 + 32#64 ∧ t.getReg .x24 = s.getReg .x24 - 1#64 := by
  let u := (s.setReg .x31 (entry + 104#64)).setPC (entry + 616#64)
  have ru : RegsPreserved [.x31] s u := by
    intro r h
    change ((s.setReg .x31 (entry + 104#64)).setPC (entry + 616#64)).getReg r = _
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x31 r _ (fun e => h (List.mem_singleton.mpr e.symm))
  obtain ⟨v, uv, vp, rv, mv, vsum, _⟩ :=
    matrix_butterfly_run hc u rfl ((ru .x9 (by decide)).trans hl) ((ru .x10 (by decide)).trans hr)
      ((ru .x11 (by decide)).trans ht) hla hra hta hlb hrb htb hsep
  have vp' : v.pc = entry + 104#64 := by
    have ur : u.getReg .x31 = entry + 104#64 := by
      dsimp only [u]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
    rw [vp, ur]
    exact core_return_address hc 104 (by decide) (by decide)
  let w := v.setPC (entry + 188#64)
  have rw' := setPC_regsPreserved [] v (entry + 188#64)
  have r₀ := (rw' .x9 (by simp)).trans ((rv .x9 (by decide)).trans (ru .x9 (by decide)))
  have r₁ := (rw' .x10 (by simp)).trans ((rv .x10 (by decide)).trans (ru .x10 (by decide)))
  obtain ⟨t, wt, tp, rt, tc, mt, t₁, t₂, t₃⟩ :=
    copyback hc w rfl (r₀.trans hl) (r₁.trans hr) hla hra hlb hrb (hsep.elim Or.inr Or.inl)
  have hb : matrixReduction u = matrixReduction s := by
    simp only [matrixReduction, ru .x10 (by decide), ru .x11 (by decide), ru .x3 (by decide),
      ru .x5 (by decide), tableColumn, cell]
    rfl
  have vsum' : cell v (s.getReg .x9) =
      let a := cell s (s.getReg .x9)
      let b := matrixReduction s
      (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2) := by
    rw [ru .x9 (by decide), hb] at vsum
    exact vsum
  refine ⟨t, ((twist_call hc s hpc).trans uv).trans ((twist_jump hc v vp').trans wt),
    tp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r h
    exact (rt r (fun e => h (by simp_all))).trans
      ((rw' r (by simp)).trans ((rv r (fun e => h (by simp_all))).trans (ru r (fun e => h (by simp_all)))))
  · intro a ha
    exact (mt a (fun p hp => ha p (List.mem_cons_of_mem _ hp))).trans (mv a ha)
  · have hc' : cell t (BitVec.ofNat 64 left) = cell w (BitVec.ofNat 64 left) :=
      cell_preserved hlb mt (fun p hp => by rw [List.mem_singleton.mp hp]; exact hsep)
    rw [hl, hc', ← hl]
    exact vsum'
  · rw [r₁, r₀] at tc
    exact tc.trans vsum'
  · exact t₁.trans (congrArg (· + 24#64) r₁)
  · exact t₂.trans (congrArg (· + 32#64)
      ((rw' .x11 (by simp)).trans ((rv .x11 (by decide)).trans (ru .x11 (by decide)))))
  · exact t₃.trans (congrArg (· - 1#64)
      ((rw' .x24 (by simp)).trans ((rv .x24 (by decide)).trans (ru .x24 (by decide)))))

private theorem add_signed_limb (b : Nat) (z : Int) (lo : 0 ≤ (b : Int) + z)
    (hi : (b : Int) + z < (2 ^ 64 : Nat)) :
    ((BitVec.ofNat 64 b + BitVec.ofInt 64 z).toNat : Int) = (b : Int) + z := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, BitVec.toNat_ofInt,
    Int.emod_eq_of_lt lo hi, Int.toNat_of_nonneg lo]

/-- The loose signed limbs from a twist fit in unsigned words after adding
64 times the field modulus, including when a signed limb is negative. -/
theorem twist_bias_value (z : Int × Int × Int)
    (a : -(radix : Int) < z.1 ∧ z.1 < 2 * radix)
    (b : -(radix : Int) < z.2.1 ∧ z.2.1 < 2 * radix)
    (c : (-1 : Int) ≤ z.2.2 ∧ z.2.2 < 4 * high) :
    let out := wordNats (BitVec.ofNat 64 biasWords.1 + BitVec.ofInt 64 z.1,
      BitVec.ofNat 64 biasWords.2.1 + BitVec.ofInt 64 z.2.1,
      BitVec.ofNat 64 biasWords.2.2 + BitVec.ofInt 64 z.2.2)
    ((radixValue out : Nat) : Int) = 64 * modulus + z.1 + radix*z.2.1 + radix^2*z.2.2 ∧
      out.1 < 128 * radix ∧ out.2.1 < 128 * radix ∧ out.2.2 < 128 * radix := by
  let d := biasWords
  have p := add_signed_limb d.1 z.1 (by norm_num [d, biasWords, radix, correction] at a ⊢; omega)
    (by norm_num [d, biasWords, radix, correction] at a ⊢; omega)
  have q := add_signed_limb d.2.1 z.2.1 (by norm_num [d, biasWords, radix] at b ⊢; omega)
    (by norm_num [d, biasWords, radix] at b ⊢; omega)
  have r := add_signed_limb d.2.2 z.2.2 (by norm_num [d, biasWords, high] at c ⊢; omega)
    (by norm_num [d, biasWords, high] at c ⊢; omega)
  have bias : radixValue d = 64 * modulus := bias_value
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [wordNats, radixValue, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    rw [p, q, r, show (64 : Int) * modulus = (radixValue d : Int) by exact_mod_cast bias.symm]
    simp only [radixValue, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    ring
  · change (BitVec.ofNat 64 d.1 + BitVec.ofInt 64 z.1).toNat < _
    norm_num [d, biasWords, radix, correction] at a p ⊢
    omega
  · change (BitVec.ofNat 64 d.2.1 + BitVec.ofInt 64 z.2.1).toNat < _
    norm_num [d, biasWords, radix] at b q ⊢
    omega
  · change (BitVec.ofNat 64 d.2.2 + BitVec.ofInt 64 z.2.2).toNat < _
    norm_num [d, biasWords, radix, high] at c r ⊢
    omega

/-- Each cell starts near the bias. One pass can change the low and middle
limbs by less than two radix units and the top by less than four high units. -/
def LimbBand (level : Nat) (w : Words) : Prop :=
  |(w.1 : Int) - biasWords.1| ≤ (level + 1) * (2 * radix) ∧
  |(w.2.1 : Int) - biasWords.2.1| ≤ (level + 1) * (2 * radix) ∧
  |(w.2.2 : Int) - biasWords.2.2| ≤ (level + 1) * (4 * high)

theorem limb_band_loose {level : Nat} {w : Words} (hl : level ≤ 10) (hw : LimbBand level w) :
    w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix := by
  obtain ⟨ha, hb, hc⟩ := hw
  rw [abs_le] at ha hb hc
  norm_num [biasWords, radix, correction, high] at ha hb hc ⊢
  omega

private def signedWords (z : Int × Int × Int) : BitWords :=
  (BitVec.ofInt 64 z.1, BitVec.ofInt 64 z.2.1, BitVec.ofInt 64 z.2.2)

private def signedValue (z : Int × Int × Int) : Int :=
  z.1 + radix * z.2.1 + radix ^ 2 * z.2.2

/-- The signed output of initial twisting can be biased into the range
required by the first DIT pass. This also covers zero padding. -/
theorem biased_limb_band (z : Int × Int × Int)
    (lo : |z.1| ≤ 2 * (radix : Int)) (mid : |z.2.1| ≤ 2 * (radix : Int))
    (top : |z.2.2| ≤ 4 * (high : Int)) :
    LimbBand 0 (wordNats (BitVec.ofNat 64 biasWords.1 + (signedWords z).1,
      BitVec.ofNat 64 biasWords.2.1 + (signedWords z).2.1,
      BitVec.ofNat 64 biasWords.2.2 + (signedWords z).2.2)) := by
  have fit (b : Nat) (k v : Int) (h : |v| ≤ k) (lb : k ≤ b) (ub : (b : Int) + k < (2 ^ 64 : Nat)) :
      |((BitVec.ofNat 64 b + BitVec.ofInt 64 v).toNat : Int) - b| ≤ k := by
    have bounds := abs_le.mp h
    rw [add_signed_limb b v (by omega) (by omega), add_sub_cancel_left]
    exact h
  refine ⟨?_, ?_, ?_⟩
  · exact fit biasWords.1 _ _ lo (by decide) (by decide)
  · exact fit biasWords.2.1 _ _ mid (by decide) (by decide)
  · exact fit biasWords.2.2 _ _ top (by decide) (by decide)

/-- Seed the bit-reversed work cell, apply the loaded twist matrix, then
copy the resulting loose limbs back to the coefficient buffer for the next coset. -/
theorem twist_band_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 76#64) {left right ro table : Nat} (weight : Nat)
    (hro : s.getReg .x8 = BitVec.ofNat 64 ro) (hl : s.getReg .x9 = BitVec.ofNat 64 left)
    (hr : s.getReg .x10 = BitVec.ofNat 64 right) (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hal : left % 8 = 0) (har : right % 8 = 0) (hao : ro % 8 = 0) (hat : table % 8 = 0)
    (hbr : right + 24 ≤ MEMORY_BYTES) (hbo : ro + 56 ≤ MEMORY_BYTES) (hbt : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left) (hnear : left + 24 ≤ ro) (hfar : ro + 1376 ≤ table)
    (seed : cell s (s.getReg .x8 + 32#64) = (BitVec.ofNat 64 biasWords.1,
      BitVec.ofNat 64 biasWords.2.1, BitVec.ofNat 64 biasWords.2.2))
    (loaded : matrixReadWords s (s.getReg .x11) = matrixWords weight)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1)) (hh : s.getReg .x5 = BitVec.ofNat 64 high)
    (hx : let x := cellLimbs s (s.getReg .x10)
      x.1 < 128 * radix ∧ x.2.1 < 128 * radix ∧ x.2.2 < 128 * radix) :
    let x := cellLimbs s (s.getReg .x10)
    ∃ t, Steps image s 110 167 t ∧ t.pc = entry + 252#64 ∧
      RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x24,.x31] s t ∧
      MemEqOutside [(left,left+24),(right,right+24)] s t ∧
      cellLimbs t (s.getReg .x9) = cellLimbs t (s.getReg .x10) ∧
      (let w := cellLimbs t (s.getReg .x9)
       (radixValue w : ZMod modulus) = (radixValue x : ZMod modulus) * (weight : ZMod modulus) ∧
       w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix) ∧
      LimbBand 0 (cellLimbs t (s.getReg .x9)) ∧
      t.getReg .x10 = s.getReg .x10 + 24#64 ∧ t.getReg .x11 = s.getReg .x11 + 32#64 ∧
      t.getReg .x24 = s.getReg .x24 - 1#64 := by
  have hbl : left + 24 ≤ MEMORY_BYTES := by omega
  obtain ⟨u,run,pu,g,seeded,f⟩ := seed_bias hc s 19 (Or.inl rfl) hp hro hl hao hal hbo hbl (Or.inl (by omega))
  have keep (r : Reg) (h : r ∉ [.x12]) := g r h
  have r₀ := keep .x9 (by decide)
  have r₁ := keep .x10 (by decide)
  have r₂ := keep .x11 (by decide)
  have same : cellLimbs u (u.getReg .x10) = cellLimbs s (s.getReg .x10) := by
    rw [r₁, hr, cellLimbs_preserved hbr f (fun p h => by rw [List.mem_singleton.mp h]; exact hsep.elim Or.inr Or.inl)]
  have table_same : matrixReadWords u (u.getReg .x11) = matrixReadWords s (s.getReg .x11) := by
    rw [r₂, ht, matrixReadWords_ofFn, matrixReadWords_ofFn]
    apply congrArg List.ofFn
    funext j
    have bound := cellIndex_lt j j.isLt
    have mem : MEMORY_BYTES = 2^24 := rfl
    rw [centerAddr hbt.1, f]
    intro p h
    rw [List.mem_singleton.mp h, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Or.inr (by omega)
  obtain ⟨z,hz,hval,za,za',zb,zb',zc,zc'⟩ := matrixReduction_weight u weight (table_same.trans loaded)
    (by simpa only [same] using hx) ((keep .x3 (by decide)).trans hm) ((keep .x5 (by decide)).trans hh)
  obtain ⟨t,rest,pt,gt,mt,lt,rt,a,b,c⟩ := twist_copyback_run hc u pu
    (r₀.trans hl) (r₁.trans hr) (r₂.trans ht) hal har hat hbl hbr hbt hsep
  simp only [r₀, r₁, seeded, seed, hz] at lt rt
  have fval := twist_bias_value z ⟨za,za'⟩ ⟨zb,zb'⟩ ⟨zc,zc'⟩
  have bits : cellLimbs t (s.getReg .x9) = wordNats (BitVec.ofNat 64 biasWords.1 + BitVec.ofInt 64 z.1,
      BitVec.ofNat 64 biasWords.2.1 + BitVec.ofInt 64 z.2.1,
      BitVec.ofNat 64 biasWords.2.2 + BitVec.ofInt 64 z.2.2) := congrArg wordNats lt
  refine ⟨t,run.trans rest,pt,g.trans gt (by decide) (by decide),?_,congrArg wordNats (lt.trans rt.symm),?_,?_,
    a.trans (congrArg (· + 24#64) r₁), b.trans (congrArg (· + 32#64) r₂),
    c.trans (congrArg (· - 1#64) (keep .x24 (by decide)))⟩
  · intro p out
    exact (mt p out).trans (f p fun q h => out q (by simp only [List.mem_singleton] at h; simp [h]))
  · rw [bits]
    refine ⟨?_, fval.2⟩
    rw [same] at hval
    have cast := congrArg (fun z : Int => (z : ZMod modulus)) fval.1
    have zcast : (radixValue (wordNats (BitVec.ofNat 64 biasWords.1 + BitVec.ofInt 64 z.1,
        BitVec.ofNat 64 biasWords.2.1 + BitVec.ofInt 64 z.2.1,
        BitVec.ofNat 64 biasWords.2.2 + BitVec.ofInt 64 z.2.2)) : ZMod modulus) =
        ((z.1 + radix*z.2.1 + radix^2*z.2.2 : Int) : ZMod modulus) := by
      simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow,
        ZMod.natCast_self, mul_zero, zero_add] using cast
    exact zcast.trans hval

  · rw [bits]
    exact biased_limb_band z (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      (by rw [abs_le]; norm_num [high] at zc zc' ⊢; omega)

theorem twist_seeded_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 76#64) {left right ro table : Nat} (weight : Nat)
    (hro : s.getReg .x8 = BitVec.ofNat 64 ro) (hl : s.getReg .x9 = BitVec.ofNat 64 left)
    (hr : s.getReg .x10 = BitVec.ofNat 64 right) (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hal : left % 8 = 0) (har : right % 8 = 0) (hao : ro % 8 = 0) (hat : table % 8 = 0)
    (hbr : right + 24 ≤ MEMORY_BYTES) (hbo : ro + 56 ≤ MEMORY_BYTES) (hbt : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left) (hnear : left + 24 ≤ ro) (hfar : ro + 1376 ≤ table)
    (seed : cell s (s.getReg .x8 + 32#64) = (BitVec.ofNat 64 biasWords.1,
      BitVec.ofNat 64 biasWords.2.1, BitVec.ofNat 64 biasWords.2.2))
    (loaded : matrixReadWords s (s.getReg .x11) = matrixWords weight)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1)) (hh : s.getReg .x5 = BitVec.ofNat 64 high)
    (hx : let x := cellLimbs s (s.getReg .x10)
      x.1 < 128 * radix ∧ x.2.1 < 128 * radix ∧ x.2.2 < 128 * radix) :
    let x := cellLimbs s (s.getReg .x10)
    ∃ t, Steps image s 110 167 t ∧ t.pc = entry + 252#64 ∧
      RegsPreserved [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x24,.x31] s t ∧
      MemEqOutside [(left,left+24),(right,right+24)] s t ∧
      cellLimbs t (s.getReg .x9) = cellLimbs t (s.getReg .x10) ∧
      (let w := cellLimbs t (s.getReg .x9)
       (radixValue w : ZMod modulus) = (radixValue x : ZMod modulus) * (weight : ZMod modulus) ∧
       w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix) ∧
      t.getReg .x10 = s.getReg .x10 + 24#64 ∧ t.getReg .x11 = s.getReg .x11 + 32#64 ∧
      t.getReg .x24 = s.getReg .x24 - 1#64 := by
  obtain ⟨t, run, pc, r, m, same, value, _, a, b, c⟩ :=
    twist_band_run hc s hp weight hro hl hr ht hal har hao hat hbr hbo hbt hsep hnear hfar seed loaded hm hh hx
  exact ⟨t, run, pc, r, m, same, value, a, b, c⟩

private theorem reverseIndex_high (m i b : Nat) (hi : i < 2 ^ m) (hb : b < 2) :
    CosetNTT.reverseIndex (m + 1) (i + b * 2 ^ m) =
      2 * CosetNTT.reverseIndex m i + b := by
  induction m generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [CosetNTT.reverseIndex, this, Nat.mod_eq_of_lt hb]
  | succ m ih =>
    have hdiv : i / 2 < 2 ^ m := by rw [pow_succ] at hi; omega
    have e : i + b * 2 ^ (m + 1) = 2 * (b * 2 ^ m) + i := by rw [pow_succ]; ring
    have hd : (i + b * 2 ^ (m + 1)) / 2 = i / 2 + b * 2 ^ m := by
      rw [e, Nat.mul_add_div (by decide : 0 < 2), Nat.add_comm]
    have hm : (i + b * 2 ^ (m + 1)) % 2 = i % 2 := by rw [e, Nat.mul_add_mod]
    rw [CosetNTT.reverseIndex, hm, hd, ih _ hdiv, CosetNTT.reverseIndex, pow_succ]
    ring

/-- The preparer reads coefficients in increasing order and stores them
at reversed indices. Scalar DIT reads the same permutation in reverse. -/
theorem reverse_index_involutive (m i : Nat) (hi : i < 2 ^ m) :
    CosetNTT.reverseIndex m (CosetNTT.reverseIndex m i) = i := by
  induction m generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simpa [CosetNTT.reverseIndex] using this.symm
  | succ m ih =>
    have hdiv : i / 2 < 2 ^ m := by rw [pow_succ] at hi; omega
    conv_lhs => arg 2; rw [CosetNTT.reverseIndex, Nat.add_comm]
    rw [reverseIndex_high m _ _ (reverseIndex_lt m _) (Nat.mod_lt _ (by decide)), ih _ hdiv]
    omega

private def stageSetupCode := (code.drop 69).take 8
private def groupStartCode := (code.drop 77).take 3
private def unityResumeCode := (code.drop 81).take 1
private def pairAdvanceCode := (code.drop 83).take 4
private def groupAdvanceCode := (code.drop 87).take 2
private def stageAdvanceCode := (code.drop 89).take 4
private def normalizeSetupCode := (code.drop 93).take 1

shrincs_block stageSetupBlock := symRun {} stageSetupCode 0x1000#64 8
shrincs_block groupStartBlock := symRun {} groupStartCode 0x1000#64 3
shrincs_block unityResumeBlock := symRun {} unityResumeCode 0x1000#64 1
shrincs_block pairAdvanceBlock := symRun {} pairAdvanceCode 0x1000#64 4
shrincs_block groupAdvanceBlock := symRun {} groupAdvanceCode 0x1000#64 2
shrincs_block stageAdvanceBlock := symRun {} stageAdvanceCode 0x1000#64 4
shrincs_block normalizeSetupBlock := symRun {} normalizeSetupCode 0x1000#64 1

/-- After bit reversal wraps, enter the first DIT group with one cell in each
half and a matrix stride of 512 rows. -/
theorem stage_setup_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 276) {n : Nat}
    (hn : s.getReg .x23 = BitVec.ofNat 64 n) :
    ∃ t, Steps image s 8 8 t ∧ t.pc = entry + 308 ∧
      RegsPreserved [.x9, .x24, .x25, .x27] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x9 = s.getReg .x28 ∧ t.getReg .x24 = 24 ∧
      t.getReg .x25 = s.getReg .x28 + BitVec.ofNat 64 (24 * n) ∧ t.getReg .x27 = 96 * 512 := by
  have hcode : CodeAt image (entry + 276) stageSetupCode :=
    CodeAt.sub hc 69 8 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc stageSetupBlock rfl hcode s hp trivial,
    bv_reloc_off entry 276 4128 308 rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl, rfl, ?_, rfl⟩
  simp only [SymState.toState_getReg, stageSetupBlock.res, RegFile.get, E.eval, BinOp.eval, hn,
    show (3#64 : Word).toNat % 64 = 3 by rfl,
    show (1#64 : Word).toNat % 64 = 1 by rfl]
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 n * BitVec.ofNat 64 8 +
    BitVec.ofNat 64 n * BitVec.ofNat 64 8 * BitVec.ofNat 64 2 + _ = _
  rw [BitVec.ofNat_mul_ofNat, BitVec.ofNat_mul_ofNat, BitVec.ofNat_add_ofNat, BitVec.add_comm]
  congr 2
  omega

private theorem butterfly_call {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x31 off)))
    (hp : s.pc = entry + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x31 (s.pc + 4)).setPC (s.pc + signExtend21 off)) := by
  have hf := (CodeAt.fetch_at hc idx w hw s hp).trans hd
  have hs : ordinaryStep s (.base (.JAL .x31 off)) =
      some ((s.setReg .x31 (s.pc + 4)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private def stageResetCode := (code.drop 76).take 1

shrincs_block stageResetBlock := symRun {} stageResetCode 0x1000#64 1

theorem stage_reset_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 304) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 308 ∧
      RegsPreserved [.x9] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x9 = s.getReg .x28 := by
  have hcode : CodeAt image (entry + 304) stageResetCode :=
    CodeAt.sub hc 76 1 (by rw [code_length]; decide)
  exact ⟨_, symRun_reloc stageResetBlock rfl hcode s hp trivial,
    bv_reloc_off entry 304 4100 308 rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, rfl⟩

/-- Set the right cursor, left-half limit and initial matrix pointer, then
call the unity butterfly. x31 holds the address of the continuation. -/
theorem group_start_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 308) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = entry + 552 ∧
      RegsPreserved [.x10, .x11, .x29, .x31] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getReg .x9 + s.getReg .x24 ∧
      t.getReg .x29 = t.getReg .x10 ∧ t.getReg .x11 = s.getReg .x26 ∧
      t.getReg .x31 = entry + 324 := by
  have hcode : CodeAt image (entry + 308) groupStartCode :=
    CodeAt.sub hc 77 3 (by rw [code_length]; decide)
  let u := groupStartBlock.res.st.toState s
    (groupStartBlock.res.pc.eval s + (entry + 308 - 0x1000#64))
  have su : Steps image s 3 3 u := symRun_reloc groupStartBlock rfl hcode s hp trivial
  have up : u.pc = entry + 320 := bv_reloc_off entry 308 4108 320 rfl
  have uv := butterfly_call hc u 80 0x0e800fef#32 232#21 rfl rfl up
  rw [up, BitVec.add_assoc entry, BitVec.add_assoc entry] at uv
  let t := (u.setReg .x31 (entry + 324)).setPC (entry + 552)
  refine ⟨t, su.trans uv, rfl, ?_, (fun a => SymState.memEq_of_nil rfl s (u.pc) a), ?_, ?_, ?_, ?_⟩
  · have g : RegsPreserved [.x10,.x11,.x29] s u := SymState.regsPreserved rfl s _
    have gt : RegsPreserved [.x31] u t :=
      (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ x => x) (by simp)
    exact g.trans gt (by simp) (by simp)
  · rfl
  · rfl
  · rfl

  · change ((u.setReg .x31 (entry + 324)).setPC (entry + 552)).getReg .x31 = entry + 324
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

theorem unity_resume_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 324) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 332 ∧
      RegsPreserved [] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hcode : CodeAt image (entry + 324) unityResumeCode :=
    CodeAt.sub hc 81 1 (by rw [code_length]; decide)
  exact ⟨_, symRun_reloc unityResumeBlock rfl hcode s hp trivial,
    bv_reloc_off entry 324 4104 332 rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩

theorem matrix_call_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 328) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 616 ∧
      RegsPreserved [.x31] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x31 = entry + 332 := by
  have run := butterfly_call hc s 82 0x12000fef#32 288#21 rfl rfl hp
  rw [hp, BitVec.add_assoc entry, BitVec.add_assoc entry] at run
  let t := (s.setReg .x31 (entry + 332)).setPC (entry + 616)
  refine ⟨t, run, rfl, ?_, fun _ => rfl, ?_⟩
  · exact (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _)
      (fun _ x => x) (by simp)

  · change ((s.setReg .x31 (entry + 332)).setPC (entry + 616)).getReg .x31 = entry + 332
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

/-- Both cell cursors and the matrix pointer advance together. The
matrix branch is taken exactly while the left half is unfinished. -/
theorem pair_advance_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 332) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = (if (s.getReg .x9 + 24#64).toNat < (s.getReg .x29).toNat
        then entry + 328 else entry + 348) ∧
      RegsPreserved [.x9, .x10, .x11] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x9 = s.getReg .x9 + 24 ∧ t.getReg .x10 = s.getReg .x10 + 24 ∧
      t.getReg .x11 = s.getReg .x11 + s.getReg .x27 := by
  have hcode : CodeAt image (entry + 332) pairAdvanceCode :=
    CodeAt.sub hc 83 4 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc pairAdvanceBlock rfl hcode s hp trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, rfl, rfl⟩
  rw [SymState.toState_pc]
  simp only [pairAdvanceBlock.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult]
  by_cases h : (s.getReg .x9 + 24#64).toNat < (s.getReg .x29).toNat <;> simp only [h, if_true, if_false, decide_true, decide_false, Bool.false_eq_true]
  · exact bv_reloc_off entry 332 4092 328 rfl
  · exact bv_reloc_off entry 332 4112 348 rfl

theorem group_advance_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 348) :
    ∃ t, Steps image s 2 2 t ∧
      t.pc = (if (s.getReg .x10).toNat < (s.getReg .x25).toNat
        then entry + 308 else entry + 356) ∧
      RegsPreserved [.x9] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x9 = s.getReg .x10 := by
  have hcode : CodeAt image (entry + 348) groupAdvanceCode :=
    CodeAt.sub hc 87 2 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc groupAdvanceBlock rfl hcode s hp trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  rw [SymState.toState_pc]
  simp only [groupAdvanceBlock.res, E.eval, CmpOp.eval, BitVec.ult]
  by_cases h : (s.getReg .x10).toNat < (s.getReg .x25).toNat <;> simp only [h, if_true, if_false, decide_true, decide_false, Bool.false_eq_true]
  · exact bv_reloc_off entry 348 4056 308 rfl
  · exact bv_reloc_off entry 348 4104 356 rfl

/-- Double the half-width and halve the matrix stride. Compare the new
half-width with the end of the slab before starting another pass. -/
theorem stage_advance_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 356) :
    ∃ t, Steps image s 4 4 t ∧
      t.pc = (if (s.getReg .x28 + (s.getReg .x24 <<< (1 : Nat))).toNat < (s.getReg .x25).toNat
        then entry + 304 else entry + 372) ∧
      RegsPreserved [.x12, .x24, .x27] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x24 = s.getReg .x24 <<< (1 : Nat) ∧
      t.getReg .x27 = s.getReg .x27 >>> (1 : Nat) := by
  have hcode : CodeAt image (entry + 356) stageAdvanceCode :=
    CodeAt.sub hc 89 4 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc stageAdvanceBlock rfl hcode s hp trivial, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, rfl⟩
  rw [SymState.toState_pc]
  simp only [stageAdvanceBlock.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.ult,
    show (1#64 : Word).toNat % 64 = 1 by rfl]
  by_cases h : (s.getReg .x28 + (s.getReg .x24 <<< (1 : Nat))).toNat < (s.getReg .x25).toNat <;>
    simp only [h, if_true, if_false, decide_true, decide_false, Bool.false_eq_true]
  · exact bv_reloc_off entry 356 4044 304 rfl
  · exact bv_reloc_off entry 356 4112 372 rfl

/-- Switch from the unity quotient approximation to the final normalization
constant. The following loop starts at the same work slab base. -/
theorem normalize_setup_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 372)
    (hrec : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = entry + 376 ∧
      RegsPreserved [.x4] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135 + 1) := by
  have hcode : CodeAt image (entry + 372) normalizeSetupCode :=
    CodeAt.sub hc 93 1 (by rw [code_length]; decide)
  refine ⟨_, symRun_reloc normalizeSetupBlock rfl hcode s hp trivial,
    bv_reloc_off entry 372 4100 376 rfl, SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _, ?_⟩
  change s.getReg .x4 + 1 = _
  rw [hrec]
  rfl

theorem normalize_return_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (s : MachineState) (hp : s.pc = entry + 548) :
    Steps image s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) :=
  Steps.of_ret hc 137 rfl s hp

/-- The table-wide stride is expressed in powers of the 1024th root.
At either FFT size its exponent is the stage exponent in CosetNTT. -/
theorem twiddle_weight (l : Fin 4) {level j : Nat} (h : level < logLength l) :
    (root1024 : ZMod modulus) ^ (j * 2 ^ (9 - level)) =
      (CosetNTT.root l : ZMod modulus) ^ (j * (2 ^ logLength l / (2 * 2 ^ level))) := by
  have hp : (root1024 : ZMod modulus) ^ 2 = (root512 : ZMod modulus) := by decide +kernel
  have divPow (m : Nat) (hm : level < m) :
      2 ^ m / (2 * 2 ^ level) = 2 ^ (m - 1 - level) := by
    have e : m = level + 1 + (m - 1 - level) := by omega
    conv_lhs => rw [e, pow_add, pow_succ, Nat.mul_comm (2 ^ level) 2]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have he (hl : level < 9) : j * 2 ^ (9 - level) = 2 * (j * 2 ^ (8 - level)) := by
    rw [show 9 - level = (8 - level) + 1 by omega, pow_succ]
    ring
  fin_cases l
  · change level < 9 at h
    change _ = (root512 : ZMod modulus) ^ (j * (2 ^ 9 / (2 * 2 ^ level)))
    rw [divPow 9 h, he h, pow_mul, hp]
  · change level < 10 at h
    change _ = (root1024 : ZMod modulus) ^ (j * (2 ^ 10 / (2 * 2 ^ level)))
    rw [divPow 10 h]
  · change level < 9 at h
    change _ = (root512 : ZMod modulus) ^ (j * (2 ^ 9 / (2 * 2 ^ level)))
    rw [divPow 9 h, he h, pow_mul, hp]
  · change level < 9 at h
    change _ = (root512 : ZMod modulus) ^ (j * (2 ^ 9 / (2 * 2 ^ level)))
    rw [divPow 9 h, he h, pow_mul, hp]

private theorem combine_limb (a : Word) (b center unit : Int) (level : Nat)
    (bound : |(a.toNat : Int) - center| ≤ (level + 1) * unit)
    (hb : |b| ≤ unit) (lower : (level + 2) * unit ≤ center)
    (upper : center + (level + 2) * unit < (2 ^ 64 : Nat)) :
    let plus := (a + BitVec.ofInt 64 b).toNat
    let minus := (a - BitVec.ofInt 64 b).toNat
    (plus : Int) = a.toNat + b ∧ (minus : Int) = a.toNat - b ∧
      |(plus : Int) - center| ≤ (level + 2) * unit ∧
      |(minus : Int) - center| ≤ (level + 2) * unit := by
  rw [abs_le] at bound hb
  have tight : (level + 2 : Int) * unit = (level + 1 : Int) * unit + unit := by ring
  rw [tight] at lower upper ⊢
  have plus : ((a + BitVec.ofInt 64 b).toNat : Int) = a.toNat + b := by
    have e := add_signed_limb a.toNat b (by omega) (by omega)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using e
  have minus : ((a - BitVec.ofInt 64 b).toNat : Int) = a.toNat - b := by
    have e := add_signed_limb a.toNat (-b) (by omega) (by omega)
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofInt_neg, sub_eq_add_neg] using e
  refine ⟨plus, minus, ?_, ?_⟩
  · rw [plus, abs_le]
    omega
  · rw [minus, abs_le]
    omega

/-- Interpret the RV64 combine stores without wraparound, even when a
matrix reduction returns a negative signed limb. -/
theorem butterfly_words (level : Nat) (hl : level < 10) (a : BitWords) (z : Int × Int × Int)
    (ha : LimbBand level (wordNats a))
    (hlo : |z.1| ≤ 2 * (radix : Int)) (hmid : |z.2.1| ≤ 2 * (radix : Int))
    (hhi : |z.2.2| ≤ 4 * (high : Int)) :
    let b := signedWords z
    let plus := wordNats (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
    let minus := wordNats (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)
    LimbBand (level + 1) plus ∧ LimbBand (level + 1) minus ∧
      (radixValue plus : ZMod modulus) = (radixValue (wordNats a) : ZMod modulus) + (signedValue z : ZMod modulus) ∧
      (radixValue minus : ZMod modulus) = (radixValue (wordNats a) : ZMod modulus) - (signedValue z : ZMod modulus) := by
  obtain ⟨ap, am, aup, adn⟩ := combine_limb a.1 z.1 biasWords.1 (2 * radix) level ha.1 hlo
    (by norm_num [biasWords, radix, correction]; omega)
    (by norm_num [biasWords, radix, correction]; omega)
  obtain ⟨bp, bm, bup, bdn⟩ := combine_limb a.2.1 z.2.1 biasWords.2.1 (2 * radix) level ha.2.1 hmid
    (by norm_num [biasWords, radix]; omega)
    (by norm_num [biasWords, radix]; omega)
  obtain ⟨cp, cm, cup, cdn⟩ := combine_limb a.2.2 z.2.2 biasWords.2.2 (4 * high) level ha.2.2 hhi
    (by norm_num [biasWords, high]; omega)
    (by norm_num [biasWords, high]; omega)
  refine ⟨⟨aup, bup, cup⟩, ⟨adn, bdn, cdn⟩, ?_, ?_⟩
  · have eq : (radixValue (wordNats (a.1 + BitVec.ofInt 64 z.1,
        a.2.1 + BitVec.ofInt 64 z.2.1, a.2.2 + BitVec.ofInt 64 z.2.2)) : Int) =
        (radixValue (wordNats a) : Int) + signedValue z := by
      simp only [radixValue, signedValue, wordNats, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      rw [ap, bp, cp]
      ring
    have cast := congrArg (fun x : Int => (x : ZMod modulus)) eq
    simpa only [signedWords, Int.cast_add, Int.cast_sub, Int.cast_natCast] using cast
  · have eq : (radixValue (wordNats (a.1 - BitVec.ofInt 64 z.1,
        a.2.1 - BitVec.ofInt 64 z.2.1, a.2.2 - BitVec.ofInt 64 z.2.2)) : Int) =
        (radixValue (wordNats a) : Int) - signedValue z := by
      simp only [radixValue, signedValue, wordNats, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      rw [am, bm, cm]
      ring
    have cast := congrArg (fun x : Int => (x : ZMod modulus)) eq
    simpa only [signedWords, Int.cast_add, Int.cast_sub, Int.cast_natCast] using cast

/-- A loaded matrix row and the machine butterfly implement the weighted
DIT pair, including the range needed by the next pass. -/
theorem matrix_pair_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (level : Nat) (hlevel : level < 10) (s : MachineState) (hpc : s.pc = entry + 616)
    {left right table weight : Nat}
    (hl : s.getReg .x9 = BitVec.ofNat 64 left) (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (ht : s.getReg .x11 = BitVec.ofNat 64 table)
    (hla : left % 8 = 0) (hra : right % 8 = 0) (hta : table % 8 = 0)
    (hlb : left + 24 ≤ MEMORY_BYTES) (hrb : right + 24 ≤ MEMORY_BYTES) (htb : 1376 ≤ table ∧ table + 1408 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hh : s.getReg .x5 = BitVec.ofNat 64 high)
    (hw : matrixReadWords s (s.getReg .x11) = matrixWords weight)
    (ha : LimbBand level (cellLimbs s (s.getReg .x9)))
    (hb : LimbBand level (cellLimbs s (s.getReg .x10))) :
    let a : ZMod modulus := radixValue (cellLimbs s (s.getReg .x9))
    let b : ZMod modulus := radixValue (cellLimbs s (s.getReg .x10))
    ∃ t, Steps image s 92 149 t ∧ t.pc = (s.getReg .x31 &&& ~~~1#64) ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22] s t ∧
      MemEqOutside [(left, left + 24), (right, right + 24)] s t ∧
      LimbBand (level + 1) (cellLimbs t (s.getReg .x9)) ∧
      LimbBand (level + 1) (cellLimbs t (s.getReg .x10)) ∧
      (radixValue (cellLimbs t (s.getReg .x9)) : ZMod modulus) = a + b * (weight : ZMod modulus) ∧
      (radixValue (cellLimbs t (s.getReg .x10)) : ZMod modulus) = a - b * (weight : ZMod modulus) := by
  obtain ⟨z, bits, value, zlo, zlo', zmid, zmid', zhi, zhi'⟩ :=
    matrixReduction_weight s weight hw (limb_band_loose (by omega) hb) hm hh
  have blo : |z.1| ≤ 2 * (radix : Int) := by rw [abs_le]; omega
  have bmid : |z.2.1| ≤ 2 * (radix : Int) := by rw [abs_le]; omega
  have bhi : |z.2.2| ≤ 4 * (high : Int) := by
    rw [abs_le]
    norm_num [high] at zhi zhi' ⊢
    omega
  obtain ⟨t, run, tp, tr, tm, sum, diff⟩ :=
    matrix_butterfly_run hc s hpc hl hr ht hla hra hta hlb hrb htb hsep
  have hsum : cellLimbs t (s.getReg .x9) =
      wordNats ((cell s (s.getReg .x9)).1 + (signedWords z).1,
        (cell s (s.getReg .x9)).2.1 + (signedWords z).2.1,
        (cell s (s.getReg .x9)).2.2 + (signedWords z).2.2) := by
    change wordNats (cell t (s.getReg .x9)) = _
    rw [sum, bits]
    rfl
  have hdiff : cellLimbs t (s.getReg .x10) =
      wordNats ((cell s (s.getReg .x9)).1 - (signedWords z).1,
        (cell s (s.getReg .x9)).2.1 - (signedWords z).2.1,
        (cell s (s.getReg .x9)).2.2 - (signedWords z).2.2) := by
    change wordNats (cell t (s.getReg .x10)) = _
    rw [diff, bits]
    rfl
  refine ⟨t, run, tp, tr, tm, ?_⟩
  rw [hsum, hdiff]
  have result := butterfly_words level hlevel (cell s (s.getReg .x9)) z ha blo bmid bhi
  change (signedValue z : ZMod modulus) = _ at value
  rw [← value]
  exact result

private theorem radix_cast_eq {u w : Words} {q : Nat}
    (eq : radixValue u + q * modulus = radixValue w) :
    (radixValue u : ZMod modulus) = (radixValue w : ZMod modulus) := by
  have cast := congrArg (fun n : Nat => (n : ZMod modulus)) eq
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] using cast

private theorem signedValue_unsigned (w : Words) :
    signedValue (w.1, w.2.1, w.2.2) = (radixValue w : Int) := by
  simp only [signedValue, radixValue, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]

private theorem unity_weight (w : Words)
    (loose : w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix) :
    let u := unityLimbs w
    let z : Int × Int × Int := (u.1, u.2.1, u.2.2)
    (signedValue z : ZMod modulus) = (radixValue w : ZMod modulus) ∧
      |z.1| ≤ 2 * (radix : Int) ∧ |z.2.1| ≤ 2 * (radix : Int) ∧ |z.2.2| ≤ 4 * (high : Int) := by
  let u := unityLimbs w
  have carry : (carryLimbs w).2.2 < 129 * radix := by
    obtain ⟨b₀, b₁, b₂⟩ := loose
    norm_num [carryLimbs, radix] at b₀ b₁ b₂ ⊢
    omega
  obtain ⟨value, zlo, zmid, zhi⟩ := unityLimbs_spec w carry
  have absNat (n bound : Nat) (h : n ≤ bound) : |(n : Int)| ≤ (bound : Int) := by
    rw [abs_of_nonneg (Int.natCast_nonneg n)]
    exact_mod_cast h
  refine ⟨?_, absNat u.1 (2 * radix) (Nat.le_of_lt zlo),
    absNat u.2.1 (2 * radix) (Nat.le_trans (Nat.le_of_lt zmid) (by decide)),
    absNat u.2.2 (4 * high) (Nat.le_trans (Nat.le_of_lt zhi) (by decide))⟩
  change (signedValue (u.1, u.2.1, u.2.2) : ZMod modulus) = _
  rw [signedValue_unsigned, Int.cast_natCast]
  exact radix_cast_eq value

private theorem combine_unsigned (level : Nat) (hl : level < 10) (a : BitWords) (w u : Words)
    (ha : LimbBand level (wordNats a))
    (spec : let z : Int × Int × Int := (u.1, u.2.1, u.2.2)
            (signedValue z : ZMod modulus) = (radixValue w : ZMod modulus) ∧
            |z.1| ≤ 2 * (radix : Int) ∧ |z.2.1| ≤ 2 * (radix : Int) ∧ |z.2.2| ≤ 4 * (high : Int))
    (x y : BitWords)
    (sum : x = (a.1 + BitVec.ofNat 64 u.1, a.2.1 + BitVec.ofNat 64 u.2.1,
      a.2.2 + BitVec.ofNat 64 u.2.2))
    (diff : y = (a.1 - BitVec.ofNat 64 u.1, a.2.1 - BitVec.ofNat 64 u.2.1,
      a.2.2 - BitVec.ofNat 64 u.2.2)) :
    LimbBand (level + 1) (wordNats x) ∧ LimbBand (level + 1) (wordNats y) ∧
      (radixValue (wordNats x) : ZMod modulus) = (radixValue (wordNats a) : ZMod modulus) + (radixValue w : ZMod modulus) ∧
      (radixValue (wordNats y) : ZMod modulus) = (radixValue (wordNats a) : ZMod modulus) - (radixValue w : ZMod modulus) := by
  let z : Int × Int × Int := (u.1, u.2.1, u.2.2)
  obtain ⟨zv, blo, bmid, bhi⟩ := spec
  have result := butterfly_words level hl a z ha blo bmid bhi
  rw [sum, diff, ← zv]
  simpa only [signedWords, z, BitVec.ofInt_natCast] using result

/-- The first pair of each group uses the unit twiddle and the same
field and limb postconditions as the matrix path. -/
theorem unity_pair_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    (level : Nat) (hlevel : level < 10) (s : MachineState) (hpc : s.pc = entry + 552)
    {left right : Nat}
    (hl : s.getReg .x9 = BitVec.ofNat 64 left) (hr : s.getReg .x10 = BitVec.ofNat 64 right)
    (hla : left % 8 = 0) (hra : right % 8 = 0)
    (hlb : left + 24 ≤ MEMORY_BYTES) (hrb : right + 24 ≤ MEMORY_BYTES)
    (hsep : left + 24 ≤ right ∨ right + 24 ≤ left)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hrec : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135))
    (hh : s.getReg .x5 = BitVec.ofNat 64 high)
    (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    (ha : LimbBand level (cellLimbs s (s.getReg .x9)))
    (hb : LimbBand level (cellLimbs s (s.getReg .x10))) :
    let a : ZMod modulus := radixValue (cellLimbs s (s.getReg .x9))
    let b : ZMod modulus := radixValue (cellLimbs s (s.getReg .x10))
    ∃ t, Steps image s 32 41 t ∧ t.pc = (s.getReg .x31 &&& ~~~1#64) ∧
      RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x18, .x19, .x21, .x22] s t ∧
      MemEqOutside [(left, left + 24), (right, right + 24)] s t ∧
      LimbBand (level + 1) (cellLimbs t (s.getReg .x9)) ∧
      LimbBand (level + 1) (cellLimbs t (s.getReg .x10)) ∧
      (radixValue (cellLimbs t (s.getReg .x9)) : ZMod modulus) = a + b ∧
      (radixValue (cellLimbs t (s.getReg .x10)) : ZMod modulus) = a - b := by
  have loose := limb_band_loose (by omega) hb
  obtain ⟨t, run, tp, tr, tm, sum, diff⟩ :=
    unity_butterfly_run hc s hpc hl hr hla hra hlb hrb hsep hm hrec hh hcorr
      loose.1 loose.2.1 loose.2.2
  refine ⟨t, run, tp, tr, tm, ?_⟩
  exact combine_unsigned level hlevel (cell s (s.getReg .x9)) (cellLimbs s (s.getReg .x10))
    (unityLimbs (cellLimbs s (s.getReg .x10))) ha (unity_weight _ loose)
    (cell t (s.getReg .x9)) (cell t (s.getReg .x10)) sum diff

/-- For either transform length, every matrix index selected by a DIT
group lies within the single embedded twiddle table. -/
theorem twiddle_index_lt {level j : Nat} (hl : level ≤ 9) (hj : j < 2 ^ level) :
    j * 2 ^ (9 - level) < 512 := by
  calc
    _ < 2 ^ level * 2 ^ (9 - level) := Nat.mul_lt_mul_of_pos_right hj (by positivity)
    _ = 512 := by rw [← pow_add, Nat.add_sub_of_le hl]; rfl

/-- Connect the bytes reached by the stage's matrix cursor to the
coefficient used by the scalar DIT stage at position j. -/
theorem stage_matrix_read (l : Fin 4) {level j : Nat}
    (hl : level < logLength l) (hj : j < 2 ^ level) (pos : 0 < j * 2 ^ (9-level)) (s : MachineState) (a : Word)
    (loaded : ∀ k < 12, s.getMem (a + cellDelta k) =
      bytesToWordLE ((data.drop (22776 + 96 * (j * 2 ^ (9 - level)) + 8*cellIndex k)).take 8)) :
    let exponent := j * 2 ^ (9 - level)
    let weight := root1024 ^ exponent % modulus
    matrixReadWords s a = matrixWords weight ∧
      (weight : ZMod modulus) =
        (CosetNTT.root l : ZMod modulus) ^ (j * (2 ^ logLength l / (2 * 2 ^ level))) := by
  have maxLevel : logLength l ≤ 10 := by fin_cases l <;> decide
  refine ⟨twiddle_matrix_read s a pos (twiddle_index_lt (by omega) hj) loaded, ?_⟩
  simp only [ZMod.natCast_mod, Nat.cast_pow]
  exact twiddle_weight l hl

/-- The two cursors in one DIT group write the corresponding positions of
the scalar stage. All butterfly operands come from the previous pass. -/
theorem stage_pair {F : Type} [CommRing F] (logN level group j : Nat)
    (hj : j < 2 ^ level) (root : F) (a : Nat → F) :
    let half := 2 ^ level
    let left := group * (2 * half) + j
    let right := left + half
    let weight := root ^ (j * (2 ^ logN / (2 * half)))
    CosetNTT.stage logN root level a left = a left + weight * a right ∧
      CosetNTT.stage logN root level a right = a left - weight * a right := by
  let half := 2 ^ level
  have pos : 0 < 2 * half := by unfold half; positivity
  have hj' : j + half < 2 * half := by omega
  have hdiv (k : Nat) (hk : k < 2 * half) : (group * (2 * half) + k) / (2 * half) = group := by
    rw [Nat.mul_comm group, Nat.mul_add_div pos, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod (k : Nat) (hk : k < 2 * half) : (group * (2 * half) + k) % (2 * half) = k := by
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hk]
  have hoff (k : Nat) : (group * (2 * half) + k) % half = k % half := by
    rw [← Nat.mul_assoc, Nat.mul_add_mod']
  change CosetNTT.stage logN root level a (group * (2 * half) + j) = _ ∧
    CosetNTT.stage logN root level a (group * (2 * half) + j + half) = _
  dsimp only [CosetNTT.stage]
  rw [hdiv j (by omega), hmod j (by omega), hoff, Nat.mod_eq_of_lt hj, if_pos hj]
  rw [Nat.add_assoc (group * (2 * half)) j half, hdiv _ hj', hmod _ hj', hoff,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj, if_neg (by omega)]
  simp only [Nat.add_assoc]
  exact ⟨trivial, rfl⟩

/-- Normalize the result of a DIT pass sequence and return to the caller.
The entry cells satisfy the scalar DIT invariant for this coset, and each
position in the coset is returned in the ideal tree-start representation. -/
theorem normalize_start_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    {l : Fin 4} (a : CosetNTT.Clip.Coef l) (coset : Fin (CosetNTT.cosets l))
    (s : MachineState) (hpc : s.pc = entry + 372) {addr : Nat}
    (haddr : s.getReg .x28 = BitVec.ofNat 64 addr)
    (hend : s.getReg .x25 = BitVec.ofNat 64 (addr + 24 * CosetNTT.size l))
    (halign : addr % 8 = 0) (hbound : addr + 24 * CosetNTT.size l ≤ MEMORY_BYTES)
    (hm : s.getReg .x3 = BitVec.ofNat 64 (radix - 1))
    (hrec : s.getReg .x4 = BitVec.ofNat 64 (2 ^ 64 / 135))
    (hh : s.getReg .x5 = BitVec.ofNat 64 high) (hcorr : s.getReg .x6 = BitVec.ofNat 64 correction)
    (hwork : ∀ i : Fin (CosetNTT.size l),
      let w := cellLimbs s (BitVec.ofNat 64 (addr + 24 * i))
      LimbBand (logLength l) w ∧
      (radixValue w : ZMod CosetNTT.P) = dit (logLength l) (CosetNTT.root l : ZMod CosetNTT.P)
        (fun k => CosetNTT.Clip.twist a coset
          ⟨k % CosetNTT.size l, Nat.mod_lt _ (by rw [size_eq]; positivity)⟩) i) :
    ∃ t, Steps image s (43 * CosetNTT.size l + 2) (52 * CosetNTT.size l + 2) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved [.x4, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧
      MemEqOutside [(addr, addr + 24 * CosetNTT.size l)] s t ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = coset →
        cellLimbs t (BitVec.ofNat 64 (addr + 24 * (CosetNTT.place x).2)) =
          packedWords (CosetNTT.Clip.start a x).val := by
  let n := CosetNTT.size l - 1
  have hn : n + 1 = CosetNTT.size l :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (by rw [size_eq]; positivity))
  have hl : logLength l ≤ 10 := by fin_cases l <;> decide
  obtain ⟨u, su, up, ur, um, rec⟩ := normalize_setup_run hc s hpc hrec
  have loose (i : Nat) (hi : i < n + 1) :
      let w := cellLimbs u (BitVec.ofNat 64 (addr + 24 * i))
      w.1 < 128 * radix ∧ w.2.1 < 128 * radix ∧ w.2.2 < 128 * radix := by
    dsimp only [cellLimbs, cell]
    rw [um, um, um]
    exact limb_band_loose hl (hwork ⟨i, hn ▸ hi⟩).1
  obtain ⟨v, uv, vp, vr, vm, _, cells⟩ :=
    normalize_loop_run hc n u up ((ur .x28 (by decide)).trans haddr)
      (hn.symm ▸ (ur .x25 (by decide)).trans hend) halign (hn.symm ▸ hbound)
      ((ur .x3 (by decide)).trans hm) rec ((ur .x5 (by decide)).trans hh)
      ((ur .x6 (by decide)).trans hcorr) loose
  let t := v.setPC (v.getReg .x1 &&& ~~~1#64)
  have sv := (su.trans uv).trans (normalize_return_run hc v vp)
  have g : RegsPreserved [.x4, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s v :=
    ur.trans vr (by decide) (by decide)
  refine ⟨t, sv.of_eq (by rw [hn]; omega) (by rw [hn]; omega), ?_, g, ?_, ?_⟩
  · change (v.getReg .x1 &&& ~~~1#64) = _
    rw [g .x1 (by decide)]
  · intro p outside
    exact (vm p (by rw [hn]; exact outside)).trans (um p)
  · intro x hx
    let i := (CosetNTT.place x).2
    have read := cells i (hn.symm ▸ i.isLt)
    have work := (hwork i).2
    rw [← hx] at work
    have val := congrArg ZMod.val work
    rw [ZMod.val_natCast, dit_start] at val
    change cellLimbs v (BitVec.ofNat 64 (addr + 24 * i)) = _
    rw [read, ← val]
    simp only [cellLimbs, cell, um, show modulus = CosetNTT.P by decide]

namespace Pass

abbrev ptr (i : Nat) := 0x48000 + 24*i
abbrev w (n : Nat) := BitVec.ofNat 64 n
abbrev slab (l : Fin 4) := [(0x48000, ptr (CosetNTT.size l))]
abbrev rows (b d j : Nat) := b + 96 * (j * 2^(9-d))
abbrev regs : List Reg := [.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,
    .x20,.x21,.x22,.x29,.x31]
abbrev body : List Reg := [.x12,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22]

variable {image : Image} {entry : Word} {s t : MachineState}
  {l : Fin 4} {b d g j : Nat} {a : Nat → ZMod modulus}

theorem size_bound (l : Fin 4) : CosetNTT.size l ≤ 1024 := by fin_cases l <;> decide
theorem log_bound (l : Fin 4) : logLength l ≤ 10 := by fin_cases l <;> decide

theorem ptr_lt {i k : Nat} (hi : i ≤ 1024) (hk : k ≤ 1024) :
    (w (ptr i)).toNat < (w (ptr k)).toNat ↔ i < k := by
  unfold w ptr
  rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  omega

structure Tables (b : Nat) (s : MachineState) : Prop where
  align : b % 8 = 0
  above : 0x4e000 + 1376 ≤ b
  bound : b + 50464 ≤ MEMORY_BYTES
  read : ∀ i, 0 < i → i < 512 → ∀ k < 12, s.getMem (w (b + 96*i) + cellDelta k) =
    bytesToWordLE ((data.drop (22776 + 96*i + 8*cellIndex k)).take 8)

theorem Tables.keep (h : Tables b s) (f : MemEqOutside (slab l) s t) : Tables b t := by
  refine ⟨h.align, h.above, h.bound, ?_⟩
  intro i pos hi k hk
  refine Eq.trans (f _ ?_) (h.read i pos hi k hk)
  have := h.bound
  have := h.above
  have := size_bound l
  have := cellIndex_lt k hk
  rw [centerAddr (a := b+96*i) (by omega)]
  simp only [slab, List.mem_singleton, forall_eq, bv_ofNat_add, ptr]
  rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
  omega

structure Fixed (l : Fin 4) (b : Nat) (s : MachineState) : Prop where
  mask : s.getReg .x3 = w (radix - 1)
  recip : s.getReg .x4 = w (2^64 / 135)
  highReg : s.getReg .x5 = w high
  corr : s.getReg .x6 = w correction
  limit : s.getReg .x25 = w (ptr (CosetNTT.size l))
  table : s.getReg .x26 = w b
  base : s.getReg .x28 = w 0x48000
  loaded : Tables b s

abbrev allRegs : List Reg := .x24 :: .x27 :: regs

theorem Fixed.keep (h : Fixed l b s) (r : RegsPreserved allRegs s t)
    (f : MemEqOutside (slab l) s t) : Fixed l b t :=
  ⟨(r _ (by decide)).trans h.mask, (r _ (by decide)).trans h.recip,
    (r _ (by decide)).trans h.highReg, (r _ (by decide)).trans h.corr,
    (r _ (by decide)).trans h.limit, (r _ (by decide)).trans h.table,
    (r _ (by decide)).trans h.base, h.loaded.keep f⟩

structure Stage (l : Fin 4) (b d : Nat) (s : MachineState) : Prop extends Fixed l b s where
  half : s.getReg .x24 = w (24 * 2^d)
  stride : s.getReg .x27 = w (96 * 2^(9-d))

theorem Stage.keep (h : Stage l b d s) (r : RegsPreserved regs s t)
    (f : MemEqOutside (slab l) s t) : Stage l b d t :=
  ⟨h.toFixed.keep (r.mono (by decide)) f, (r _ (by decide)).trans h.half,
    (r _ (by decide)).trans h.stride⟩

def At (s : MachineState) (d i : Nat) (v : ZMod modulus) : Prop :=
  let x := cellLimbs s (w (ptr i))
  LimbBand d x ∧ (radixValue x : ZMod modulus) = v

abbrev next (l : Fin 4) (d : Nat) (a : Nat → ZMod modulus) :=
  CosetNTT.stage (logLength l) (CosetNTT.root l : ZMod modulus) d a

/-- All earlier groups and the first j pairs of this group have advanced one level. -/
def Work (l : Fin 4) (d start j : Nat) (a : Nat → ZMod modulus) (s : MachineState) : Prop :=
  ∀ i < CosetNTT.size l,
    if i < start + j ∨ start + 2^d ≤ i ∧ i < start + 2^d + j then
      At s (d+1) i (next l d a i)
    else At s d i (a i)

variable {start : Nat}

theorem Work.same (h : Work l d start j a s) (m : ∀ p, t.getMem p = s.getMem p) :
    Work l d start j a t := by
  simpa only [Work, At, cellLimbs, cell, m] using h

abbrev writes (x y : Nat) := [(ptr x, ptr x + 24), (ptr y, ptr y + 24)]

theorem writes_slab {x y : Nat} (hx : x < CosetNTT.size l) (hy : y < CosetNTT.size l)
    (f : MemEqOutside (writes x y) s t) : MemEqOutside (slab l) s t := by
  apply f.mono
  intro p h
  simp [slab, writes, ptr] at h ⊢
  omega

theorem Work.update (h : Work l d start j a s) (hj : j < 2^d)
    (f : MemEqOutside (writes (start+j) (start+j+2^d)) s t)
    (x : At t (d+1) (start+j) (next l d a (start+j)))
    (y : At t (d+1) (start+j+2^d) (next l d a (start+j+2^d))) :
    Work l d start (j+1) a t := by
  intro i hi
  by_cases e : i = start+j
  · rw [if_pos (by omega), e]; exact x
  by_cases e' : i = start+j+2^d
  · rw [if_pos (by omega), e']; exact y
  have := size_bound l
  have keep := cell_preserved (a := ptr i) (by unfold MEMORY_BYTES ptr; omega) f
    (by simp [writes, ptr]; omega)
  have hi' := h i hi
  simp only [At, cellLimbs, w, keep]
  split <;> split at hi' <;> first | omega | exact hi'

theorem Work.inputs (h : Work l d start j a s) (hj : j < 2^d)
    (endLe : start + 2 * 2^d ≤ CosetNTT.size l) :
    At s d (start+j) (a (start+j)) ∧ At s d (start+j+2^d) (a (start+j+2^d)) := by
  have x := h (start+j) (by omega)
  have y := h (start+j+2^d) (by omega)
  rw [if_neg (by omega)] at x y
  exact ⟨x,y⟩

structure Cursor (b d start j : Nat) (s : MachineState) : Prop where
  left : s.getReg .x9 = w (ptr (start+j))
  right : s.getReg .x10 = w (ptr (start+j+2^d))
  row : s.getReg .x11 = w (rows b d j)
  stop : s.getReg .x29 = w (ptr (start+2^d))

theorem Cursor.keep (h : Cursor b d start j s) (r : RegsPreserved body s t) :
    Cursor b d start j t :=
  ⟨(r _ (by decide)).trans h.left, (r _ (by decide)).trans h.right,
    (r _ (by decide)).trans h.row, (r _ (by decide)).trans h.stop⟩

theorem butterfly (hc : CodeAt image entry code) (hd : d < logLength l)
    (hj : j < 2^d) (hg : start = g * (2 * 2^d)) (endLe : start + 2 * 2^d ≤ CosetNTT.size l)
    (st : Stage l b d s) (cur : Cursor b d start j s) (work : Work l d start j a s)
    (pc : s.pc = if j = 0 then entry + 552 else entry + 616)
    (ra : s.getReg .x31 = if j = 0 then entry + 324 else entry + 332) :
    ∃ t, Steps image s (if j = 0 then 33 else 92) (if j = 0 then 42 else 149) t ∧
      t.pc = entry + 332 ∧ RegsPreserved body s t ∧ MemEqOutside (slab l) s t ∧
      Work l d start (j+1) a t := by
  have hd' := hd.trans_le (log_bound l)
  have size := size_bound l
  let x := start + j
  let y := x + 2^d
  have hx : x < CosetNTT.size l := by unfold x; omega
  have hy : y < CosetNTT.size l := by unfold y x; omega
  have sep : ptr x + 24 ≤ ptr y ∨ ptr y + 24 ≤ ptr x := by unfold ptr y; omega
  have align (i : Nat) : ptr i % 8 = 0 := by unfold ptr; omega
  have bound (i : Nat) (hi : i < CosetNTT.size l) : ptr i + 24 ≤ MEMORY_BYTES := by
    unfold ptr MEMORY_BYTES; omega
  have ⟨ax, ay⟩ := work.inputs hj endLe
  change At s d x (a x) at ax
  change At s d y (a y) at ay
  have left : s.getReg .x9 = w (ptr x) := cur.left
  have right : s.getReg .x10 = w (ptr y) := cur.right
  have ab := ax.1
  have bb := ay.1
  rw [← left] at ab
  rw [← right] at bb
  let weight := (CosetNTT.root l : ZMod modulus) ^ (j * (2^logLength l / (2 * 2^d)))
  have values : next l d a x = a x + weight * a y ∧ next l d a y = a x - weight * a y := by
    unfold y x
    rw [hg]
    exact stage_pair _ _ _ _ hj _ _
  have finish (u : MachineState) (f : MemEqOutside (writes x y) s u)
      (la : LimbBand (d+1) (cellLimbs u (s.getReg .x9)))
      (lb : LimbBand (d+1) (cellLimbs u (s.getReg .x10)))
      (va : (radixValue (cellLimbs u (s.getReg .x9)) : ZMod modulus) =
        (radixValue (cellLimbs s (s.getReg .x9)) : ZMod modulus) +
        (radixValue (cellLimbs s (s.getReg .x10)) : ZMod modulus) * weight)
      (vb : (radixValue (cellLimbs u (s.getReg .x10)) : ZMod modulus) =
        (radixValue (cellLimbs s (s.getReg .x9)) : ZMod modulus) -
        (radixValue (cellLimbs s (s.getReg .x10)) : ZMod modulus) * weight) :
      Work l d start (j+1) a u := by
    rw [left] at la
    rw [right] at lb
    rw [left, right, ax.2, ay.2, mul_comm, ← values.1] at va
    rw [left, right, ax.2, ay.2, mul_comm, ← values.2] at vb
    exact work.update hj f ⟨la, va⟩ ⟨lb, vb⟩
  split at pc
  next hz =>
    rw [if_pos hz] at ra
    obtain ⟨u, su, up, ur, um, la, lb, va, vb⟩ :=
      unity_pair_run hc d hd' s pc left right (align x) (align y) (bound x hx) (bound y hy)
        sep st.mask st.recip st.highReg st.corr ab bb
    have ret : (entry + 324) &&& ~~~1#64 = entry + 324 := core_return_address hc 324 (by decide) (by decide)
    rw [ra, ret] at up
    obtain ⟨t, ut, tp, tr, tm⟩ := unity_resume_run hc u up
    have wt := finish u um la lb (by simpa only [weight, hz, zero_mul, pow_zero, mul_one] using va)
      (by simpa only [weight, hz, zero_mul, pow_zero, mul_one] using vb)
    simp only [if_pos hz]
    exact ⟨t, su.trans ut, tp, ur.trans tr (by decide) (by decide),
      (writes_slab hx hy um).trans (fun p _ => tm p), wt.same tm⟩
  next hz =>
    rw [if_neg hz] at ra
    have ix := twiddle_index_lt (by omega : d ≤ 9) hj
    have pos : 0 < j * 2 ^ (9-d) := Nat.mul_pos (by omega) (by positivity)
    have read := stage_matrix_read l hd hj pos s (w (rows b d j)) (st.loaded.read _ pos ix)
    have load := read.1
    rw [← cur.row] at load
    have alignRow : rows b d j % 8 = 0 := by have := st.loaded.align; unfold rows; omega
    have boundRow : 1376 ≤ rows b d j ∧ rows b d j + 1408 ≤ MEMORY_BYTES := by
      have := st.loaded.above
      have := st.loaded.bound
      unfold rows
      omega
    obtain ⟨t, run, tp, tr, tm, la, lb, va, vb⟩ :=
      matrix_pair_run hc d hd' s pc left right cur.row (align x) (align y) alignRow
        (bound x hx) (bound y hy) boundRow sep st.mask st.highReg load ab bb
    have ret : (entry + 332) &&& ~~~1#64 = entry + 332 := core_return_address hc 332 (by decide) (by decide)
    rw [ra, ret] at tp
    rw [read.2] at va vb
    simp only [if_neg hz]
    exact ⟨t, run, tp, tr, writes_slab hx hy tm, finish t tm la lb va vb⟩

theorem launch (hc : CodeAt image entry code) (st : Stage l b d s)
    (pc : s.pc = if j = 0 then entry + 308 else entry + 328)
    (left : s.getReg .x9 = w (ptr (start+j)))
    (more : j ≠ 0 → Cursor b d start j s) :
    ∃ t, Steps image s (if j = 0 then 4 else 1) (if j = 0 then 4 else 1) t ∧
      t.pc = (if j = 0 then entry + 552 else entry + 616) ∧
      t.getReg .x31 = (if j = 0 then entry + 324 else entry + 332) ∧
      Cursor b d start j t ∧ RegsPreserved regs s t ∧ ∀ p, t.getMem p = s.getMem p := by
  by_cases hz : j = 0
  · subst j
    simp only [↓reduceIte] at pc ⊢
    obtain ⟨t, run, tp, tr, tm, right, stop, row, ra⟩ := group_start_run hc s pc
    have r : t.getReg .x10 = w (ptr (start+2^d)) := by
      rw [right, left, st.half]
      simp only [ptr, w, bv_ofNat_add, Nat.mul_add, Nat.add_assoc, Nat.add_zero]
    refine ⟨t, run, tp, ra, ⟨(tr _ (by decide)).trans left, r, ?_, stop.trans r⟩, tr.mono (by decide), tm⟩
    simpa only [rows, zero_mul, mul_zero, Nat.add_zero] using row.trans st.table
  · simp only [if_neg hz] at pc ⊢
    obtain ⟨t, run, tp, tr, tm, ra⟩ := matrix_call_run hc s pc
    have c := more hz
    exact ⟨t, run, tp, ra, ⟨(tr _ (by decide)).trans left, (tr _ (by decide)).trans c.right,
      (tr _ (by decide)).trans c.row, (tr _ (by decide)).trans c.stop⟩, tr.mono (by decide), tm⟩

theorem advance (hc : CodeAt image entry code) (st : Stage l b d s)
    (cur : Cursor b d start j s) (hj : j < 2^d)
    (endLe : start + 2 * 2^d ≤ CosetNTT.size l) (pc : s.pc = entry + 332) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = (if j+1 < 2^d then entry + 328 else entry + 348) ∧
      Cursor b d start (j+1) t ∧ RegsPreserved regs s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨t, run, tp, tr, tm, left, right, row⟩ := pair_advance_run hc s pc
  have add (i : Nat) : w (ptr i) + 24#64 = w (ptr (i+1)) := by
    change w (ptr i) + w 24 = _
    simp only [w, ptr, bv_ofNat_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  have := size_bound l
  rw [cur.left, add, cur.stop, Nat.add_assoc start j 1] at tp
  simp only [ptr_lt (i := start+(j+1)) (k := start+2^d) (by omega) (by omega), Nat.add_lt_add_iff_left] at tp
  refine ⟨t, run, tp, ⟨?_, ?_, ?_, (tr _ (by decide)).trans cur.stop⟩, tr.mono (by decide), tm⟩
  · rw [left, cur.left, show ∀ i, w (ptr i) + 24 = w (ptr (i+1)) from add, Nat.add_assoc]
  · rw [right, cur.right, show ∀ i, w (ptr i) + 24 = w (ptr (i+1)) from add, show start+j+2^d+1 = start+(j+1)+2^d by omega]
  · rw [row, cur.row, st.stride]
    simp only [rows, w, bv_ofNat_add, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.add_assoc]

/-- Run the remaining pairs of one group. Only the first pair uses the short path. -/
theorem pairs (hc : CodeAt image entry code) (hd : d < logLength l)
    (hg : start = g * (2 * 2^d)) (endLe : start + 2 * 2^d ≤ CosetNTT.size l)
    (n : Nat) (hn : j + n + 1 = 2^d)
    (st : Stage l b d s) (work : Work l d start j a s)
    (pc : s.pc = if j = 0 then entry + 308 else entry + 328)
    (left : s.getReg .x9 = w (ptr (start+j)))
    (more : j ≠ 0 → Cursor b d start j s) :
    ∃ t, Steps image s ((if j = 0 then 41 else 97) + 97*n)
        ((if j = 0 then 50 else 154) + 154*n) t ∧
      t.pc = entry + 348 ∧ t.getReg .x10 = w (ptr (start + 2 * 2^d)) ∧
      RegsPreserved regs s t ∧ MemEqOutside (slab l) s t ∧
      Work l d (start + 2 * 2^d) 0 a t := by
  induction n generalizing s j with
  | _ =>
    have hj : j < 2^d := by omega
    obtain ⟨u, su, up, ra, cur, ur, um⟩ := launch hc st pc left more
    have fu : MemEqOutside (slab l) s u := fun p _ => um p
    have stu := st.keep ur fu
    obtain ⟨v, uv, vp, vr, vm, vw⟩ := butterfly hc hd hj hg endLe stu cur (work.same um) up ra
    have rv : RegsPreserved regs s v := ur.trans vr (by decide) (by decide)
    obtain ⟨z, vz, zp, zc, zr, zm⟩ :=
      advance hc (st.keep rv (fu.trans vm)) (cur.keep vr) hj endLe vp
    have rz : RegsPreserved regs s z := rv.trans zr (by decide) (by decide)
    have fz : MemEqOutside (slab l) s z := (fu.trans vm).trans (fun p _ => zm p)
    have run := (su.trans uv).trans vz
    have zw := vw.same zm
    first
    | rename_i n ih
      rw [if_pos (by omega)] at zp
      obtain ⟨t, zt, tp, right, tr, tm, tw⟩ :=
        ih (j := j+1) (by omega) (st.keep rz fz) zw (by simpa using zp) zc.left (fun _ => zc)
      exact ⟨t, (run.trans zt).of_eq (by by_cases e : j = 0 <;> simp [e, Nat.mul_succ, Nat.add_comm])
          (by by_cases e : j = 0 <;> simp [e, Nat.mul_succ, Nat.add_comm]),
        tp, right, rz.trans tr (by decide) (by decide), fz.trans tm, tw⟩
    | rw [if_neg (by omega)] at zp
      refine ⟨z, run.of_eq (by split_ifs <;> omega) (by split_ifs <;> omega), zp, ?_, rz, fz, ?_⟩
      · rw [zc.right, show start+(j+1)+2^d = start+2*2^d by omega]
      · intro i hi
        have h := zw i hi
        split <;> split at h <;> omega

def groupSteps (d : Nat) := 43 + 97 * (2^d - 1)
def groupCycles (d : Nat) := 52 + 154 * (2^d - 1)
def count (l : Fin 4) (d : Nat) := 2 ^ (logLength l - (d+1))

theorem groups (hc : CodeAt image entry code) (hd : d < logLength l)
    (st : Stage l b d s) (pc : s.pc = entry + 308) (left : s.getReg .x9 = w (ptr 0))
    (work : Work l d 0 0 a s) (n : Nat) (hn : n * (2 * 2^d) ≤ CosetNTT.size l) :
    ∃ t, Steps image s (n * groupSteps d) (n * groupCycles d) t ∧
      t.pc = (if n * (2 * 2^d) < CosetNTT.size l then entry + 308 else entry + 356) ∧
      t.getReg .x9 = w (ptr (n * (2 * 2^d))) ∧ RegsPreserved regs s t ∧
      MemEqOutside (slab l) s t ∧ Work l d (n * (2 * 2^d)) 0 a t := by
  induction n with
  | zero =>
    have pos : 0 < CosetNTT.size l := by fin_cases l <;> decide
    simp only [zero_mul, if_pos pos]
    exact ⟨s, Steps.refl s, pc, left, .refl _ _, .refl _ _, work⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    have pos : 0 < 2^d := by positivity
    obtain ⟨u, su, up, ul, ur, um, uw⟩ := ih (by omega)
    rw [if_pos (by omega)] at up
    obtain ⟨v, uv, vp, vr, rv, mv, vw⟩ :=
      pairs hc hd (g := n) rfl hn (2^d - 1) (by omega) (st.keep ur um) uw
        (by simpa using up) ul (by simp)
    obtain ⟨t, vt, tp, tr, tm, tl⟩ := group_advance_run hc v vp
    have r : RegsPreserved regs s v := ur.trans rv (by decide) (by decide)
    have lim := (r .x25 (by decide)).trans st.limit
    have sz := size_bound l
    rw [vr, lim] at tp
    simp only [ptr_lt (hn.trans sz) sz] at tp
    rw [Nat.succ_mul n (2 * 2^d)]
    refine ⟨t, ((su.trans uv).trans vt).of_eq ?_ ?_, tp, tl.trans vr,
      r.trans tr (by decide) (by decide), (um.trans mv).trans (fun p _ => tm p), vw.same tm⟩
    · rw [Nat.succ_mul n]
      simp only [↓reduceIte, groupSteps]
      omega
    · rw [Nat.succ_mul n]
      simp only [↓reduceIte, groupCycles]
      omega

def Cells (l : Fin 4) (d : Nat) (a : Nat → ZMod modulus) (s : MachineState) :=
  ∀ i < CosetNTT.size l, At s d i (a i)

theorem Cells.same (h : Cells l d a s) (m : ∀ p, t.getMem p = s.getMem p) :
    Cells l d a t := by simpa only [Cells, At, cellLimbs, cell, m] using h

theorem stage (hc : CodeAt image entry code) (hd : d < logLength l)
    (st : Stage l b d s) (pc : s.pc = entry + 308) (left : s.getReg .x9 = w (ptr 0))
    (cells : Cells l d a s) :
    ∃ t, Steps image s (count l d * groupSteps d) (count l d * groupCycles d) t ∧
      t.pc = entry + 356 ∧ RegsPreserved regs s t ∧ MemEqOutside (slab l) s t ∧
      Cells l (d+1) (next l d a) t := by
  have eq : count l d * (2 * 2^d) = CosetNTT.size l := by
    have len := size_eq l
    unfold count
    rw [Nat.mul_comm 2, ← pow_succ, ← pow_add, Nat.sub_add_cancel hd, len]
  have work : Work l d 0 0 a s := by
    intro i hi
    rw [if_neg (by omega)]
    exact cells i hi
  obtain ⟨t, run, tp, _, tr, tm, tw⟩ := groups hc hd st pc left work _ eq.le
  rw [eq, if_neg (by omega)] at tp
  rw [eq] at tw
  refine ⟨t, run, tp, tr, tm, ?_⟩
  intro i hi
  have h := tw i hi
  rw [if_pos (by omega)] at h
  exact h

theorem double_half (d : Nat) : w (24 * 2^d) <<< (1 : Nat) = w (24 * 2^(d+1)) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change w (24 * 2^d) * w 2 = _
  rw [BitVec.ofNat_mul_ofNat, pow_succ, Nat.mul_assoc]

theorem halve_stride (hd : d < 9) :
    w (96 * 2^(9-d)) >>> (1 : Nat) = w (96 * 2^(9-(d+1))) := by
  have bound : 2^(9-d) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9-d ≤ 9)
  have he : 9-d = 9-(d+1)+1 := by omega
  apply BitVec.eq_of_toNat_eq
  unfold w
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  rw [he, pow_succ, ← Nat.mul_assoc, pow_one, Nat.mul_div_cancel _ (by decide)]
  rw [he, pow_succ] at bound
  rw [bv_ofNat_toNat_of_lt (by omega)]

def reset (l : Fin 4) (n : Nat) := if n < logLength l then 1 else 0

def Ready (l : Fin 4) (b d : Nat) (entry : Word) (s : MachineState) : Prop :=
  Fixed l b s ∧ (if d < logLength l then
    s.pc = entry + 308 ∧ s.getReg .x9 = w (ptr 0) ∧ Stage l b d s
    else s.pc = entry + 372)

theorem advance_stage (hc : CodeAt image entry code) (hd : d < logLength l)
    (st : Stage l b d s) (pc : s.pc = entry + 356) :
    ∃ t, Steps image s (4 + reset l (d+1)) (4 + reset l (d+1)) t ∧
      Ready l b (d+1) entry t ∧ RegsPreserved allRegs s t ∧ ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨u, su, up, ur, um, half, stride⟩ := stage_advance_run hc s pc
  have ru : RegsPreserved allRegs s u := ur.mono (by decide)
  have fixed := st.toFixed.keep ru (fun p _ => um p)
  rw [st.half, double_half] at half
  have len := size_eq l
  have le : 2^(d+1) ≤ CosetNTT.size l := len.symm ▸ Nat.pow_le_pow_right (by decide) hd
  have nextBase : s.getReg .x28 + (s.getReg .x24 <<< (1 : Nat)) = w (ptr (2^(d+1))) := by
    rw [st.base, st.half, double_half]
    exact bv_ofNat_add _ _
  rw [nextBase, st.limit] at up
  have sz := size_bound l
  have test := ptr_lt (le.trans sz) sz
  by_cases h : d+1 < logLength l
  · have lt : 2^(d+1) < CosetNTT.size l := by
      rw [len]
      exact Nat.pow_lt_pow_right (by decide) h
    rw [if_pos (test.mpr lt)] at up
    obtain ⟨t, ut, tp, tr, tm, left⟩ := stage_reset_run hc u up
    rw [st.stride, halve_stride (by have := log_bound l; omega)] at stride
    have r : RegsPreserved allRegs s t := ru.trans tr (by decide) (by decide)
    have m (p : Word) := (tm p).trans (um p)
    have f := st.toFixed.keep r (fun p _ => m p)
    simp only [reset, Ready, if_pos h]
    exact ⟨t, su.trans ut, ⟨f, tp, left.trans fixed.base,
      f, (tr _ (by decide)).trans half, (tr _ (by decide)).trans stride⟩, r, m⟩
  · have eq : 2^(d+1) = CosetNTT.size l := by rw [len, show d+1 = logLength l by omega]
    rw [if_neg (mt test.mp (by omega))] at up
    simp only [reset, Ready, if_neg h]
    exact ⟨u, su, ⟨fixed, up⟩, ru, um⟩

def cost (l : Fin 4) (price : Nat → Nat) : Nat → Nat
  | 0 => 8
  | n+1 => cost l price n + count l n * price n + (4 + reset l (n+1))

abbrev values (l : Fin 4) (a : Nat → ZMod modulus) :=
  CosetNTT.passes (logLength l) (CosetNTT.root l : ZMod modulus) a

theorem passes (hc : CodeAt image entry code) (pc : s.pc = entry + 276)
    (len : s.getReg .x23 = w (CosetNTT.size l))
    (base : s.getReg .x28 = w 0x48000) (table : s.getReg .x26 = w b) (loaded : Tables b s)
    (mask : s.getReg .x3 = w (radix - 1)) (recip : s.getReg .x4 = w (2^64 / 135))
    (hi : s.getReg .x5 = w high) (corr : s.getReg .x6 = w correction)
    (cells : Cells l 0 (values l a 0) s) (n : Nat) (hn : n ≤ logLength l) :
    ∃ t, Steps image s (cost l groupSteps n) (cost l groupCycles n) t ∧
      Ready l b n entry t ∧ RegsPreserved (.x25 :: allRegs) s t ∧ MemEqOutside (slab l) s t ∧
      Cells l n (values l a n) t := by
  induction n with
  | zero =>
    obtain ⟨t, run, tp, tr, tm, left, half, stop, stride⟩ := stage_setup_run hc s pc len
    have frame : MemEqOutside (slab l) s t := fun p _ => tm p
    have f : Fixed l b t := ⟨(tr _ (by decide)).trans mask, (tr _ (by decide)).trans recip,
      (tr _ (by decide)).trans hi, (tr _ (by decide)).trans corr, by
        rw [stop, base]; exact bv_ofNat_add _ _,
      (tr _ (by decide)).trans table, (tr _ (by decide)).trans base, loaded.keep frame⟩
    have pos : 0 < logLength l := by fin_cases l <;> decide
    simp only [Ready, if_pos pos, cost]
    exact ⟨t, run, ⟨f, tp, left.trans base, f, half, stride⟩, tr.mono (by decide), frame, cells.same tm⟩
  | succ n ih =>
    obtain ⟨u, su, ready, ur, um, cu⟩ := ih (by omega)
    have hd : n < logLength l := hn
    rw [Ready, if_pos hd] at ready
    obtain ⟨_, up, ul, st⟩ := ready
    obtain ⟨v, uv, vp, vr, vm, cv⟩ := stage hc hd st up ul cu
    obtain ⟨t, vt, rt, tr, tm⟩ := advance_stage hc hd (st.keep vr vm) vp
    have rv : RegsPreserved (.x25 :: allRegs) s v := ur.trans vr (by decide) (by decide)
    exact ⟨t, (su.trans uv).trans vt, rt, rv.trans tr (by decide) (by decide),
      (um.trans vm).trans (fun p _ => tm p), cv.same tm⟩

end Pass

abbrev ditSteps (l : Fin 4) :=
  Pass.cost l Pass.groupSteps (logLength l) + (43 * CosetNTT.size l + 2)
abbrev ditCycles (l : Fin 4) :=
  Pass.cost l Pass.groupCycles (logLength l) + (52 * CosetNTT.size l + 2)

def Prepared {l : Fin 4} (a : CosetNTT.Clip.Coef l) (j : Nat) (s : MachineState) : Prop :=
  ∀ k : Fin (CosetNTT.size l), Pass.At s 0 (CosetNTT.reverseIndex (logLength l) k)
    (CosetNTT.Clip.twist a j k)

/-- All nine or ten in-place DIT passes, normalization and return. The
input is in the order written by the bit-reversed preparation loop. -/
theorem dit_run {image : Image} {entry : Word} (hc : CodeAt image entry code)
    {l : Fin 4} (a : CosetNTT.Clip.Coef l) (j : Fin (CosetNTT.cosets l))
    {s : MachineState} {b : Nat} (pc : s.pc = entry + 276)
    (len : s.getReg .x23 = Pass.w (CosetNTT.size l))
    (base : s.getReg .x28 = Pass.w 0x48000) (table : s.getReg .x26 = Pass.w b)
    (loaded : Pass.Tables b s)
    (mask : s.getReg .x3 = Pass.w (radix - 1)) (recip : s.getReg .x4 = Pass.w (2^64 / 135))
    (hi : s.getReg .x5 = Pass.w high) (corr : s.getReg .x6 = Pass.w correction)
    (work : Prepared a j s) :
    ∃ t, Steps image s (ditSteps l) (ditCycles l) t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved (.x4 :: .x28 :: .x25 :: Pass.allRegs) s t ∧
      MemEqOutside (Pass.slab l) s t ∧
      ∀ x : CosetNTT.Pos l, (CosetNTT.place x).1 = j →
        cellLimbs t (Pass.w (Pass.ptr (CosetNTT.place x).2)) =
          packedWords (CosetNTT.Clip.start a x).val := by
  have eq := size_eq l
  let v : Nat → ZMod modulus := fun k => CosetNTT.Clip.twist a j
    ⟨k % CosetNTT.size l, Nat.mod_lt _ (by rw [eq]; positivity)⟩
  have init : Pass.Cells l 0 (Pass.values l v 0) s := by
    intro i hi
    let k := CosetNTT.reverseIndex (logLength l) i
    have hk : k < CosetNTT.size l := by rw [eq]; exact reverseIndex_lt _ _
    have h := work ⟨k, hk⟩
    change Pass.At s 0 (CosetNTT.reverseIndex (logLength l) k) _ at h
    rw [reverse_index_involutive _ _ (eq ▸ hi)] at h
    change Pass.At s 0 i (CosetNTT.Clip.twist a j ⟨k % CosetNTT.size l, _⟩)
    simpa only [Nat.mod_eq_of_lt hk] using h
  obtain ⟨u, su, ready, ur, um, cu⟩ :=
    Pass.passes hc pc len base table loaded mask recip hi corr init (logLength l) le_rfl
  rw [Pass.Ready, if_neg (by omega)] at ready
  obtain ⟨f, up⟩ := ready
  have bound : 0x48000 + 24 * CosetNTT.size l ≤ MEMORY_BYTES := by
    have := Pass.size_bound l
    unfold MEMORY_BYTES
    omega
  obtain ⟨t, ut, tp, tr, tm, out⟩ := normalize_start_run hc a j u up f.base f.limit
    (by decide) bound f.mask f.recip f.highReg f.corr (fun i => cu i i.isLt)
  rw [ur .x1 (by decide)] at tp
  exact ⟨t, su.trans ut, tp, ur.trans tr (by decide) (by decide), um.trans tm, out⟩

end Ntt

end ShrincsGolfCandidate.S2769.Machine
