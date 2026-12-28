import ShrincsGolfCandidate.Match.Machine.NttRun
import ShrincsGolfCandidate.Match.Machine.Defs
import Mathlib.Data.Nat.Bitwise
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.NttGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 8000
def genPre : List (BitVec 32) := [
  0x000122b7#32, 0x38028293#32, 0x40510133#32, 0xfff00e13#32, 0x015e5e13#32, 0x016e5e93#32,
  0x08700293#32, 0xfff00313#32, 0x02535333#32, 0x01c13023#32, 0x00613423#32, 0x02329293#32,
  0x00513823#32, 0x01d13c23#32, 0x405e0f33#32, 0x001f0f13#32, 0x41de0333#32, 0x00130313#32,
  0x00631313#32, 0x02613023#32, 0x006e1313#32, 0x02613423#32, 0xfff28293#32, 0x00629293#32,
  0x02513823#32, 0x03810f93#32, 0x00100513#32, 0x00000593#32, 0x00000613#32, 0x2c900b93#32,
  0x074008ef#32, 0x138000ef#32, 0xfffb8b93#32, 0xfe0b9ae3#32, 0x00100c13#32, 0x00000c93#32,
  0x00000d13#32, 0x000f8413#32, 0x000f8a13#32, 0x00300993#32, 0x000c0513#32, 0x000c8593#32,
  0x000d0613#32, 0x000c8d13#32, 0x000c0c93#32, 0x00000c13#32, 0x21b00b93#32, 0x008fe463#32,
  0x068008ef#32, 0x028008ef#32, 0x040f8f93#32, 0xfffb8b93#32, 0xfe0b96e3#32, 0x020a0a13#32,
  0x000a0f93#32, 0x56040413#32, 0xfff98993#32, 0xfa099ee3#32]
def genPost : List (BitVec 32) := [
  0x00afb023#32, 0x00bfb423#32, 0x00cfb823#32, 0x04000493#32, 0x0b8000ef#32, 0x001b1b13#32,
  0x010b6b33#32, 0xfff48493#32, 0xfe0498e3#32, 0x016fbc23#32, 0x000fb503#32, 0x008fb583#32,
  0x010fb603#32, 0x020f8f93#32, 0x00088067#32, 0x00050a93#32, 0x00058d93#32, 0x00060493#32,
  0x00000513#32, 0x00000593#32, 0x00000613#32, 0xfff0e237#32, 0x3d52021b#32, 0x00c21213#32,
  0xa3b20213#32, 0x01021213#32, 0xcad20213#32, 0x00f21213#32, 0x22c20213#32, 0xfd12fb37#32,
  0x7a5b0b1b#32, 0x00db1b13#32, 0x54fb0b13#32, 0x00cb1b13#32, 0xda7b0b13#32, 0x00cb1b13#32,
  0xdc7b0b13#32, 0x034000ef#32, 0x00025a63#32, 0x000a8693#32, 0x000d8713#32, 0x00048793#32,
  0x02c000ef#32, 0x00121213#32, 0x03fb5293#32, 0x00526233#32, 0x001b1b13#32, 0x016262b3#32,
  0xfc029ae3#32, 0x00088067#32, 0x00050693#32, 0x00058713#32, 0x00060793#32, 0x00d50533#32,
  0x00e585b3#32, 0x00f60633#32, 0x01d502b3#32, 0x02b2d393#32, 0x01c2f2b3#32, 0x00758333#32,
  0x02b35393#32, 0x01c37333#32, 0x007603b3#32, 0x01e383b3#32, 0x02b3d813#32, 0x00080a63#32,
  0x01c3f633#32, 0x00030593#32, 0x00028513#32, 0x00008067#32, 0x02b55393#32, 0x01c57533#32,
  0x007585b3#32, 0x02b5d393#32, 0x01c5f5b3#32, 0x00760633#32, 0x00008067#32]
def genCode (jw : BitVec 32) : List (BitVec 32) := genPre ++ jw :: genPost
def genPreSplit : List (BitVec 32) :=
  genPre.take 30 ++ [0x3d8008ef#32, 0x49c000ef#32] ++
  (genPre.drop 32).take 16 ++ [0x3cc008ef#32, 0x38c008ef#32] ++ genPre.drop 50
theorem genPreSplit_length : genPreSplit.length = 58 := rfl
abbrev w (n : Nat) : Word := BitVec.ofNat 64 n
local notation "R" => (8796093022208 : Nat)
local notation "R2" => (77371252455336267181195264 : Nat)
local notation "P" => (358891558861927285684027906275690938369 : Nat)
local notation "M43" => (8796093022207 : Nat)
local notation "C21" => (2097151 : Nat)
local notation "K2" => (4157528342528 : Nat)
theorem P_eq : TreeField.modulus = P := by decide
theorem limbs_dec (a : Nat) : a = a % R + R * (a / R % R) + R2 * (a / R2) := by
  have h1 := Nat.div_add_mod a R
  have h2 := Nat.div_add_mod (a / R) R
  rw [Nat.div_div_eq_div_mul] at h2
  omega
theorem limbs_uniq {c x y z : Nat} (hx : x < R) (hy : y < R) (h : c = x + R * y + R2 * z) :
    c % R = x ∧ c / R % R = y ∧ c / R2 = z := by
  subst h
  refine ⟨by omega, by omega, by omega⟩
theorem limbs_lt {x : Nat} (hx : x < P) : x % R < R ∧ x / R % R < R ∧ x / R2 < R := by
  refine ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide), ?_⟩
  omega
theorem add_carries (a0 a1 a2 b0 b1 b2 : Nat) (h0 : a0 < R) (h1 : a1 < R)
    (h0' : b0 < R) (h1' : b1 < R)
    (ha : a0 + R * a1 + R2 * a2 < P) (hb : b0 + R * b1 + R2 * b2 < P) :
    let S := a0 + R * a1 + R2 * a2 + (b0 + R * b1 + R2 * b2)
    let T0 := a0 + b0 + C21
    let T1 := a1 + b1 + T0 / R
    let T2 := a2 + b2 + T1 / R + K2
    T2 / R = (if P ≤ S then 1 else 0) ∧
    (P ≤ S → S - P = T0 % R + R * (T1 % R) + R2 * (T2 % R)) ∧
    (S < P → S = (a0 + b0) % R + R * ((a1 + b1 + (a0 + b0) / R) % R) +
        R2 * (a2 + b2 + (a1 + b1 + (a0 + b0) / R) / R)) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · split_ifs <;> omega
  · omega
  · omega
theorem tn_w {n : Nat} (h : n < 2 ^ 64) : (w n).toNat = n := bv_ofNat_toNat_of_lt h
theorem tn_add {x y : Word} {m n : Nat} (hx : x.toNat = m) (hy : y.toNat = n)
    (h : m + n < 2 ^ 64) : (x + y).toNat = m + n := by
  rw [BitVec.toNat_add, hx, hy, Nat.mod_eq_of_lt h]
theorem tn_shr {x : Word} {m : Nat} (hx : x.toNat = m) (k : Nat) :
    (x >>> k).toNat = m / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hx]
theorem tn_and {x : Word} {m : Nat} (hx : x.toNat = m) : (x &&& w M43).toNat = m % R := by
  rw [BitVec.toNat_and, hx, tn_w (by decide)]
  exact Nat.and_two_pow_sub_one_eq_mod m 43
theorem w_of {x : Word} {n : Nat} (hx : x.toNat = n) : x = w n := by
  apply BitVec.eq_of_toNat_eq
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hx ▸ x.isLt)]
theorem add_bits_limbs (a0 a1 a2 b0 b1 b2 : Nat) (a0l : a0 < R) (a1l : a1 < R) (a2l : a2 < R)
    (b0l : b0 < R) (b1l : b1 < R) (b2l : b2 < R)
    (ha : a0 + R * a1 + R2 * a2 < P) (hb : b0 + R * b1 + R2 * b2 < P) :
    let S := a0 + R * a1 + R2 * a2 + (b0 + R * b1 + R2 * b2)
    let t0 := w a0 + w b0 + w C21
    let t1 := w a1 + w b1 + (t0 >>> 43)
    let t2 := w a2 + w b2 + (t1 >>> 43) + w K2
    t2 >>> 43 = w (if P ≤ S then 1 else 0) ∧
    (P ≤ S → t0 &&& w M43 = w (S % P % R) ∧
      t1 &&& w M43 = w (S % P / R % R) ∧ t2 &&& w M43 = w (S % P / R2)) ∧
    (S < P →
      let s0 := w a0 + w b0
      let m := w a1 + w b1 + (s0 >>> 43)
      s0 &&& w M43 = w (S % P % R) ∧ m &&& w M43 = w (S % P / R % R) ∧
      w a2 + w b2 + (m >>> 43) = w (S % P / R2)) := by
  intro S t0 t1 t2
  obtain ⟨cbit, chi, clo⟩ := add_carries a0 a1 a2 b0 b1 b2 a0l a1l b0l b1l ha hb
  have e0 : t0.toNat = a0 + b0 + C21 :=
    tn_add (tn_add (tn_w (by omega)) (tn_w (by omega)) (by omega)) (tn_w (by decide)) (by omega)
  have e1 : t1.toNat = a1 + b1 + (a0 + b0 + C21) / R :=
    tn_add (tn_add (tn_w (by omega)) (tn_w (by omega)) (by omega)) (tn_shr e0 43) (by omega)
  have e2 : t2.toNat = a2 + b2 + (a1 + b1 + (a0 + b0 + C21) / R) / R + K2 :=
    tn_add (tn_add (tn_add (tn_w (by omega)) (tn_w (by omega)) (by omega)) (tn_shr e1 43) (by omega))
      (tn_w (by decide)) (by omega)
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [w_of (tn_shr e2 43)]
    exact congrArg w cbit
  · have m2 : S % P = S - P := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u0, u1, u2⟩ := limbs_uniq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (chi h)
    rw [m2, u0, u1, u2]
    exact ⟨w_of (tn_and e0), w_of (tn_and e1), w_of (tn_and e2)⟩
  · intro s0 m
    have es : s0.toNat = a0 + b0 := tn_add (tn_w (by omega)) (tn_w (by omega)) (by omega)
    have em : m.toNat = a1 + b1 + (a0 + b0) / R :=
      tn_add (tn_add (tn_w (by omega)) (tn_w (by omega)) (by omega)) (tn_shr es 43) (by omega)
    have hx := clo h
    have top : a2 + b2 + (a1 + b1 + (a0 + b0) / R) / R < R := by omega
    obtain ⟨u0, u1, u2⟩ := limbs_uniq (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hx
    rw [Nat.mod_eq_of_lt h, u0, u1, u2]
    refine ⟨w_of (tn_and es), w_of (tn_and em), w_of ?_⟩
    exact tn_add (tn_add (tn_w (by omega)) (tn_w (by omega)) (by omega)) (tn_shr em 43) (by omega)
theorem add_bits (a b : Nat) (ha : a < P) (hb : b < P) :
    let t0 := w (a % R) + w (b % R) + w C21
    let t1 := w (a / R % R) + w (b / R % R) + (t0 >>> 43)
    let t2 := w (a / R2) + w (b / R2) + (t1 >>> 43) + w K2
    t2 >>> 43 = w (if P ≤ a + b then 1 else 0) ∧
    (P ≤ a + b → t0 &&& w M43 = w ((a + b) % P % R) ∧
      t1 &&& w M43 = w ((a + b) % P / R % R) ∧ t2 &&& w M43 = w ((a + b) % P / R2)) ∧
    (a + b < P →
      let s0 := w (a % R) + w (b % R)
      let m := w (a / R % R) + w (b / R % R) + (s0 >>> 43)
      s0 &&& w M43 = w ((a + b) % P % R) ∧ m &&& w M43 = w ((a + b) % P / R % R) ∧
      w (a / R2) + w (b / R2) + (m >>> 43) = w ((a + b) % P / R2)) := by
  obtain ⟨a0l, a1l, a2l⟩ := limbs_lt ha
  obtain ⟨b0l, b1l, b2l⟩ := limbs_lt hb
  have h := add_bits_limbs _ _ _ _ _ _ a0l a1l a2l b0l b1l b2l
    (by rw [← limbs_dec a]; exact ha) (by rw [← limbs_dec b]; exact hb)
  rwa [← limbs_dec a, ← limbs_dec b] at h
section Machine
variable {im : Image} {genPC postPC : Word} {jw : BitVec 32}
theorem genCode_length : (genCode jw).length = 136 := rfl
theorem pre_at (hc : CodeAt im genPC (genCode jw)) : CodeAt im genPC genPre := by
  have h := CodeAt.sub hc 0 58 (by rw [genCode_length]; decide)
  have e : ((genCode jw).drop 0).take 58 = genPre := rfl
  rw [e] at h
  simpa using h
theorem post_at (hc : CodeAt im genPC (genCode jw)) : CodeAt im (genPC + w 236) genPost :=
  CodeAt.sub hc 59 77 (by rw [genCode_length])
theorem pc_add (g : Word) (a b : Nat) : g + w a + w b = g + w (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
theorem blk (hc : CodeAt im (genPC + w 236) genPost) (i len : Nat) (h : i + len ≤ 77) :
    CodeAt im (genPC + w (236 + 4 * i)) ((genPost.drop i).take len) := by
  have e := CodeAt.sub hc i len (by rw [show genPost.length = 77 from rfl]; exact h)
  rwa [pc_add] at e
structure SplitAt (im : Image) (genPC postPC : Word) (jw : BitVec 32) : Prop where
  pre0 : CodeAt im genPC (genPre.take 30)
  j30 : ∃ op off, CodeAt im (genPC + w 120) [op] ∧
    decodeInstruction op = some (.base (.JAL .x17 off)) ∧ genPC + w 120 + signExtend21 off = postPC
  j31 : ∃ op off, CodeAt im (genPC + w 124) [op] ∧
    decodeInstruction op = some (.base (.JAL .x1 off)) ∧ genPC + w 124 + signExtend21 off = postPC + w 200
  pre1 : CodeAt im (genPC + w 128) ((genPre.drop 32).take 16)
  j48 : ∃ op off, CodeAt im (genPC + w 192) [op] ∧
    decodeInstruction op = some (.base (.JAL .x17 off)) ∧ genPC + w 192 + signExtend21 off = postPC + w 60
  j49 : ∃ op off, CodeAt im (genPC + w 196) [op] ∧
    decodeInstruction op = some (.base (.JAL .x17 off)) ∧ genPC + w 196 + signExtend21 off = postPC
  pre2 : CodeAt im (genPC + w 200) (genPre.drop 50)
  jwAt : CodeAt im (genPC + w 232) [jw]
  post : CodeAt im postPC genPost
theorem SplitAt.post_fake (hc : SplitAt im genPC postPC jw) :
    CodeAt im ((postPC - w 236) + w 236) genPost := by
  have h : (postPC - w 236) + w 236 = postPC := by bv_omega
  rw [h]; exact hc.post
theorem SplitAt.blkP1 (hc : SplitAt im genPC postPC jw) (i len : Nat) (hi : 32 ≤ i) (h : i + len ≤ 48) :
    CodeAt im (genPC + w (4 * i)) ((genPre.drop i).take len) := by
  have e := CodeAt.sub hc.pre1 (i - 32) len (by
    rw [show ((genPre.drop 32).take 16).length = 16 from rfl]; omega)
  have hpc : genPC + w 128 + w (4 * (i - 32)) = genPC + w (4 * i) := by
    rw [pc_add]; congr 1; congr 1; omega
  have hsl : (((genPre.drop 32).take 16).drop (i - 32)).take len = (genPre.drop i).take len := by
    rw [List.drop_take, List.drop_drop, List.take_take, show 32 + (i - 32) = i by omega,
      Nat.min_eq_left (by omega)]
  rwa [hpc, hsl] at e
theorem SplitAt.blkP2 (hc : SplitAt im genPC postPC jw) (i len : Nat) (hi : 50 ≤ i) (h : i + len ≤ 58) :
    CodeAt im (genPC + w (4 * i)) ((genPre.drop i).take len) := by
  have e := CodeAt.sub hc.pre2 (i - 50) len (by
    rw [show (genPre.drop 50).length = 8 from rfl]; omega)
  have hpc : genPC + w 200 + w (4 * (i - 50)) = genPC + w (4 * i) := by
    rw [pc_add]; congr 1; congr 1; omega
  have hsl : ((genPre.drop 50).drop (i - 50)).take len = (genPre.drop i).take len := by
    rw [List.drop_drop, show 50 + (i - 50) = i by omega]
  rwa [hpc, hsl] at e
theorem SplitAt.of_contiguous (hc : CodeAt im genPC (genCode jw)) :
    SplitAt im genPC (genPC + w 236) jw := by
  have hp := pre_at hc
  refine ⟨by simpa using CodeAt.sub hp 0 30 (by decide),
    ⟨0x074008ef#32, 116#21, CodeAt.sub hp 30 1 (by decide), rfl, pc_add genPC 120 116⟩,
    ⟨0x138000ef#32, 312#21, CodeAt.sub hp 31 1 (by decide), rfl, by
      change genPC + w 124 + w 312 = genPC + w 236 + w 200; rw [pc_add, pc_add]⟩,
    CodeAt.sub hp 32 16 (by decide),
    ⟨0x068008ef#32, 104#21, CodeAt.sub hp 48 1 (by decide), rfl, by
      change genPC + w 192 + w 104 = genPC + w 236 + w 60; rw [pc_add, pc_add]⟩,
    ⟨0x028008ef#32, 40#21, CodeAt.sub hp 49 1 (by decide), rfl, pc_add genPC 196 40⟩,
    by simpa [List.take_of_length_le (show (genPre.drop 50).length ≤ 8 by decide)] using
      CodeAt.sub hp 50 8 (by decide),
    CodeAt.sub hc 58 1 (by rw [genCode_length]; decide), post_at hc⟩
theorem SplitAt.of_split (hpre : CodeAt im 0x1b40#64 (genPreSplit ++ [jw]))
    (hpost : CodeAt im 0x1f90#64 genPost) : SplitAt im 0x1b40#64 0x1f90#64 jw := by
  have hlen : (genPreSplit ++ [jw]).length = 59 := by rw [List.length_append, genPreSplit_length]; rfl
  have hsubPre : ∀ k m, k + m ≤ 58 →
      ((genPreSplit ++ [jw]).drop k).take m = (genPreSplit.drop k).take m := fun k m hkm => by
    rw [List.drop_append_of_le_length (by rw [genPreSplit_length]; omega),
      List.take_append_of_le_length (by rw [List.length_drop, genPreSplit_length]; omega)]
  refine ⟨by
      have h := CodeAt.sub hpre 0 30 (by rw [hlen] <;> decide)
      have e : ((genPreSplit ++ [jw]).drop 0).take 30 = genPre.take 30 :=
        (hsubPre 0 30 (by decide)).trans (by decide)
      rw [e] at h; simpa using h,
    ⟨0x3d8008ef#32, 984#21, by
      have h := CodeAt.sub hpre 30 1 (by rw [hlen]; decide)
      have e : ((genPreSplit ++ [jw]).drop 30).take 1 = [0x3d8008ef#32] :=
        (hsubPre 30 1 (by decide)).trans (by decide)
      rwa [e] at h, rfl, by decide⟩,
    ⟨0x49c000ef#32, 1180#21, by
      have h := CodeAt.sub hpre 31 1 (by rw [hlen]; decide)
      have e : ((genPreSplit ++ [jw]).drop 31).take 1 = [0x49c000ef#32] :=
        (hsubPre 31 1 (by decide)).trans (by decide)
      rwa [e] at h, rfl, by decide⟩,
    by
      have h := CodeAt.sub hpre 32 16 (by rw [hlen]; decide)
      have e : ((genPreSplit ++ [jw]).drop 32).take 16 = (genPre.drop 32).take 16 :=
        (hsubPre 32 16 (by decide)).trans (by decide)
      rwa [e] at h,
    ⟨0x3cc008ef#32, 972#21, by
      have h := CodeAt.sub hpre 48 1 (by rw [hlen]; decide)
      have e : ((genPreSplit ++ [jw]).drop 48).take 1 = [0x3cc008ef#32] :=
        (hsubPre 48 1 (by decide)).trans (by decide)
      rwa [e] at h, rfl, by decide⟩,
    ⟨0x38c008ef#32, 908#21, by
      have h := CodeAt.sub hpre 49 1 (by rw [hlen]; decide)
      have e : ((genPreSplit ++ [jw]).drop 49).take 1 = [0x38c008ef#32] :=
        (hsubPre 49 1 (by decide)).trans (by decide)
      rwa [e] at h, rfl, by decide⟩,
    by
      have h := CodeAt.sub hpre 50 8 (by rw [hlen]; decide)
      have e : ((genPreSplit ++ [jw]).drop 50).take 8 = genPre.drop 50 :=
        (hsubPre 50 8 (by decide)).trans (by decide)
      rwa [e] at h,
    by
      have h := CodeAt.sub hpre 58 1 (by rw [hlen] <;> decide)
      have e : ((genPreSplit ++ [jw]).drop 58).take 1 = [jw] := by
        rw [List.drop_append_of_le_length (by rw [genPreSplit_length] <;> omega),
          List.drop_eq_nil_of_le (by rw [genPreSplit_length] <;> omega)]
        rfl
      rwa [e] at h,
    hpost⟩
theorem jal_step {p : Word} {op : BitVec 32} {rd : Reg} {off : BitVec 21} (hc : CodeAt im p [op])
    (dec : decodeInstruction op = some (.base (.JAL rd off))) (s : MachineState) (hp : s.pc = p) :
    Steps im s 1 1 ((s.setReg rd (p + 4#64)).setPC (p + signExtend21 off)) := by
  have hf := (CodeAt.fetch_at hc 0 op rfl s (by simpa using hp)).trans dec
  have hs : ordinaryStep s (.base (.JAL rd off)) =
      some ((s.setReg rd (p + 4#64)).setPC (p + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]
  exact Steps.step hf hs (Steps.refl _)
theorem ret_step {p dst : Word} {op : BitVec 32} {rs : Reg} (hc : CodeAt im p [op])
    (dec : decodeInstruction op = some (.base (.JALR .x0 rs 0))) (s : MachineState) (hp : s.pc = p)
    (target : s.getReg rs &&& ~~~1#64 = dst) : Steps im s 1 1 (s.setPC dst) := by
  have hf := (CodeAt.fetch_at hc 0 op rfl s (by simpa using hp)).trans dec
  have hs : ordinaryStep s (.base (.JALR .x0 rs 0)) = some (s.setPC dst) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z]
    exact congrArg s.setPC (by simpa using target)
  exact Steps.step hf hs (Steps.refl _)
structure Consts (s : MachineState) : Prop where
  m : s.getReg .x28 = w M43
  c : s.getReg .x29 = w C21
  k : s.getReg .x30 = w K2
def Holds (s : MachineState) (x : Nat) : Prop :=
  s.getReg .x10 = w (x % R) ∧ s.getReg .x11 = w (x / R % R) ∧ s.getReg .x12 = w (x / R2)
def HoldsB (s : MachineState) (x : Nat) : Prop :=
  s.getReg .x13 = w (x % R) ∧ s.getReg .x14 = w (x / R % R) ∧ s.getReg .x15 = w (x / R2)
theorem Consts.keep {s t : MachineState} {cl : List Reg} (k : Consts s) (h : RegsPreserved cl s t)
    (h28 : .x28 ∉ cl := by decide) (h29 : .x29 ∉ cl := by decide) (h30 : .x30 ∉ cl := by decide) :
    Consts t :=
  ⟨(h _ h28).trans k.m, (h _ h29).trans k.c, (h _ h30).trans k.k⟩
abbrev addClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x16]
abbrev dblClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16]
shrincs_block addTBlock := symRun {} ((genPost.drop 53).take 13) 0x1000#64 13
shrincs_block addHiBlock := symRun {} ((genPost.drop 66).take 3) 0x1000#64 3
shrincs_block addKeepBlock := symRun {} ((genPost.drop 70).take 6) 0x1000#64 6
shrincs_block dblBlock := symRun {} ((genPost.drop 50).take 3) 0x1000#64 3
theorem add_run (hc : CodeAt im (genPC + w 236) genPost) {a b : Nat} (ha : a < P) (hb : b < P)
    (s : MachineState) (hp : s.pc = genPC + w 448) (k : Consts s) (hA : Holds s a)
    (hB : HoldsB s b) (hr : s.getReg .x1 &&& ~~~1#64 = s.getReg .x1) :
    ∃ t n, Steps im s n n t ∧ n ≤ 20 ∧ t.pc = s.getReg .x1 ∧ Holds t ((a + b) % P) ∧
      t.getReg .x16 = w (if P ≤ a + b then 1 else 0) ∧ RegsPreserved addClob s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨bit, hi, lo⟩ := add_bits a b ha hb
  obtain ⟨a0, a1, a2⟩ := hA
  obtain ⟨b0, b1, b2⟩ := hB
  have r1 := symRun_reloc addTBlock rfl (blk hc 53 13 (by decide)) s hp trivial
  generalize hu : addTBlock.res.st.toState s
    (addTBlock.res.pc.eval s + (genPC + w (236 + 4 * 53) - 0x1000#64)) = u at r1
  have u16 : u.getReg .x16 = w (if P ≤ a + b then 1 else 0) := by
    rw [← hu, ← bit]
    change (s.getReg .x12 + s.getReg .x15 + ((s.getReg .x11 + s.getReg .x14 +
      ((s.getReg .x10 + s.getReg .x13 + s.getReg .x29) >>> 43)) >>> 43) + s.getReg .x30) >>> 43 = _
    simp only [a0, a1, a2, b0, b1, b2, k.m, k.c, k.k]
  have upc : u.pc = (if CmpOp.eval .eq (u.getReg .x16) 0#64 then 4164#64 else 4148#64) +
      (genPC + w 448 - 0x1000#64) := by
    rw [← hu]; rfl
  rw [u16] at upc
  have ux1 : u.getReg .x1 = s.getReg .x1 := by rw [← hu]; rfl
  have ur : RegsPreserved addClob s u := hu ▸ SymState.regsPreserved rfl s _
  have um : ∀ q, u.getMem q = s.getMem q := hu ▸ SymState.memEq_of_nil rfl s _
  by_cases hP : P ≤ a + b
  · obtain ⟨h0, h1, h2⟩ := hi hP
    rw [if_pos hP] at upc
    have up : u.pc = genPC + w (236 + 4 * 66) := upc.trans (bv_reloc_off genPC (w 448) _ _ rfl)
    have r2 := symRun_reloc addHiBlock rfl (blk hc 66 3 (by decide)) u up trivial
    generalize hv : addHiBlock.res.st.toState u
      (addHiBlock.res.pc.eval u + (genPC + w (236 + 4 * 66) - 0x1000#64)) = v at r2
    have vp : v.pc = genPC + w (236 + 4 * 69) := by
      rw [← hv]; exact bv_reloc_off genPC (w 500) 4108#64 _ rfl
    have vx1 : v.getReg .x1 = s.getReg .x1 := by rw [← hv, ← ux1]; rfl
    have r3 := ret_step (op := 0x00008067#32) (rs := .x1) (dst := s.getReg .x1)
      (blk hc 69 1 (by decide)) rfl v vp (by rw [vx1]; exact hr)
    refine ⟨_, 17, (r1.trans (r2.trans r3)).of_eq rfl rfl, by decide, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rfl
    · show v.getReg .x10 = _
      rw [← hv, ← h0]
      change u.getReg .x5 = _
      rw [← hu]
      change (s.getReg .x10 + s.getReg .x13 + s.getReg .x29) &&& s.getReg .x28 = _
      simp only [a0, b0, k.m, k.c]
    · show v.getReg .x11 = _
      rw [← hv, ← h1]
      change u.getReg .x6 = _
      rw [← hu]
      change (s.getReg .x11 + s.getReg .x14 +
        ((s.getReg .x10 + s.getReg .x13 + s.getReg .x29) >>> 43)) &&& s.getReg .x28 = _
      simp only [a0, a1, b0, b1, k.m, k.c]
    · show v.getReg .x12 = _
      rw [← hv, ← h2]
      change u.getReg .x7 &&& u.getReg .x28 = _
      rw [← hu]
      change (s.getReg .x12 + s.getReg .x15 + ((s.getReg .x11 + s.getReg .x14 +
        ((s.getReg .x10 + s.getReg .x13 + s.getReg .x29) >>> 43)) >>> 43) + s.getReg .x30) &&&
          s.getReg .x28 = _
      simp only [a0, a1, a2, b0, b1, b2, k.m, k.c, k.k]
    · show v.getReg .x16 = _
      rw [← hv, ← u16]; rfl
    · exact ur.trans ((hv ▸ SymState.regsPreserved rfl u _).trans (setPC_regsPreserved _ v _)
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    · intro q
      show v.getMem q = _
      rw [← hv, SymState.memEq_of_nil rfl u _ q, um]
  · have hl := lo (by omega)
    obtain ⟨h0, h1, h2⟩ := hl
    rw [if_neg hP] at upc
    have up : u.pc = genPC + w (236 + 4 * 70) := upc.trans (bv_reloc_off genPC (w 448) _ _ rfl)
    have r2 := symRun_reloc addKeepBlock rfl (blk hc 70 6 (by decide)) u up trivial
    generalize hv : addKeepBlock.res.st.toState u
      (addKeepBlock.res.pc.eval u + (genPC + w (236 + 4 * 70) - 0x1000#64)) = v at r2
    have vp : v.pc = genPC + w (236 + 4 * 76) := by
      rw [← hv]; exact bv_reloc_off genPC (w 516) 4120#64 _ rfl
    have vx1 : v.getReg .x1 = s.getReg .x1 := by rw [← hv, ← ux1]; rfl
    have r3 := ret_step (op := 0x00008067#32) (rs := .x1) (dst := s.getReg .x1)
      (blk hc 76 1 (by decide)) rfl v vp (by rw [vx1]; exact hr)
    have u10 : u.getReg .x10 = w (a % R) + w (b % R) := by rw [← hu, ← a0, ← b0]; rfl
    have u11 : u.getReg .x11 = w (a / R % R) + w (b / R % R) := by rw [← hu, ← a1, ← b1]; rfl
    have u12 : u.getReg .x12 = w (a / R2) + w (b / R2) := by rw [← hu, ← a2, ← b2]; rfl
    have u28 : u.getReg .x28 = w M43 := by rw [← hu, ← k.m]; rfl
    refine ⟨_, 20, (r1.trans (r2.trans r3)).of_eq rfl rfl, by decide, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rfl
    · show v.getReg .x10 = _
      rw [← hv, ← h0]
      change u.getReg .x10 &&& u.getReg .x28 = _
      rw [u10, u28]
    · show v.getReg .x11 = _
      rw [← hv, ← h1]
      change (u.getReg .x11 + (u.getReg .x10 >>> 43)) &&& u.getReg .x28 = _
      rw [u10, u11, u28]
    · show v.getReg .x12 = _
      rw [← hv, ← h2]
      change u.getReg .x12 + ((u.getReg .x11 + (u.getReg .x10 >>> 43)) >>> 43) = _
      rw [u10, u11, u12]
    · show v.getReg .x16 = _
      rw [← hv, ← u16]; rfl
    · exact ur.trans ((hv ▸ SymState.regsPreserved rfl u _).trans (setPC_regsPreserved _ v _)
        (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    · intro q
      show v.getMem q = _
      rw [← hv, SymState.memEq_of_nil rfl u _ q, um]
theorem dbl_run (hc : CodeAt im (genPC + w 236) genPost) {a : Nat} (ha : a < P)
    (s : MachineState) (hp : s.pc = genPC + w 436) (k : Consts s) (hA : Holds s a)
    (hr : s.getReg .x1 &&& ~~~1#64 = s.getReg .x1) :
    ∃ t n, Steps im s n n t ∧ n ≤ 23 ∧ t.pc = s.getReg .x1 ∧ Holds t ((a + a) % P) ∧
      t.getReg .x16 = w (if P ≤ a + a then 1 else 0) ∧ RegsPreserved dblClob s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  have r1 := symRun_reloc dblBlock rfl (blk hc 50 3 (by decide)) s hp trivial
  generalize hu : dblBlock.res.st.toState s
    (dblBlock.res.pc.eval s + (genPC + w (236 + 4 * 50) - 0x1000#64)) = u at r1
  have up : u.pc = genPC + w 448 := by rw [← hu]; exact bv_reloc_off genPC (w 436) 4108#64 _ rfl
  have ur : RegsPreserved [.x13, .x14, .x15] s u := hu ▸ SymState.regsPreserved rfl s _
  have um : ∀ q, u.getMem q = s.getMem q := hu ▸ SymState.memEq_of_nil rfl s _
  have uA : Holds u a := ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1,
    (ur _ (by decide)).trans hA.2.2⟩
  have uB : HoldsB u a := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hA.1, ← hu]; rfl
    · rw [← hA.2.1, ← hu]; rfl
    · rw [← hA.2.2, ← hu]; rfl
  have ux1 : u.getReg .x1 = s.getReg .x1 := ur _ (by decide)
  obtain ⟨t, n, st, hn, tp, tA, t16, tr, tm⟩ :=
    add_run hc ha ha u up (k.keep ur) uA uB (by rw [ux1]; exact hr)
  refine ⟨t, 3 + n, r1.trans st, by omega, tp.trans ux1, tA, t16,
    ur.trans tr (by decide) (by decide), fun q => (tm q).trans (um q)⟩
theorem dbl_div (y : Nat) : (2 * y) % P = (2 * (y % P)) % P ∧
    2 * y / P = 2 * (y / P) + (if P ≤ 2 * (y % P) then 1 else 0) := by
  constructor
  · omega
  · split_ifs <;> omega
theorem two_or_one (k : Nat) : 2 * k ||| 1 = 2 * k + 1 := by
  have h := Nat.lor_bit false k true 0
  simp only [Nat.bit_false, Nat.bit_true, Bool.false_or, Nat.or_zero] at h
  simpa [Nat.bit_val] using h
theorem shl_or (V b : Nat) (hb : b ≤ 1) : (w V <<< 1 ||| w b) = w (2 * V + b) := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (w V <<< 1).toNat = 2 * (V % 2 ^ 63) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  interval_cases b
  · simp; omega
  · rw [Nat.mod_eq_of_lt (by decide : 1 < 2^64), two_or_one]; omega
theorem dec_ne (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ 2 ^ 63) :
    w c + 0xffffffffffffffff#64 = w (c - 1) := by
  have e : w c = w (c - 1) + w 1 := by rw [BitVec.ofNat_add_ofNat, Nat.sub_add_cancel h1]
  rw [e, BitVec.add_assoc, show w 1 + 0xffffffffffffffff#64 = 0#64 from rfl, BitVec.add_zero]
abbrev eqClob : List Reg := [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22]
shrincs_block eqBlock := symRun {} ((genPost.drop 5).take 4) 0x1000#64 4
theorem eq_step (hc : CodeAt im (genPC + w 236) genPost) {r V c : Nat} (hr : r < P)
    (s : MachineState) (hp : s.pc = genPC + w 252) (k : Consts s) (hA : Holds s r)
    (h9 : s.getReg .x9 = w c) (c1 : 1 ≤ c) (c64 : c ≤ 64) (h22 : s.getReg .x22 = w V) :
    ∃ t n, Steps im s n n t ∧ n ≤ 28 ∧
      t.pc = (if c - 1 = 0 then genPC + w 272 else genPC + w 252) ∧
      Holds t ((r + r) % P) ∧ t.getReg .x22 = w (2 * V + if P ≤ r + r then 1 else 0) ∧
      t.getReg .x9 = w (c - 1) ∧ RegsPreserved eqClob s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have r0 := jal_step (op := 0x0b8000ef#32) (rd := .x1) (off := 184#21) (blk hc 4 1 (by decide)) rfl s hp
  generalize hu : (s.setReg .x1 (genPC + w (236 + 4 * 4) + 4#64)).setPC
    (genPC + w (236 + 4 * 4) + signExtend21 184#21) = u at r0
  have up : u.pc = genPC + w 436 := by rw [← hu]; exact pc_add genPC 252 184
  have ux1 : u.getReg .x1 = genPC + w 256 := by rw [← hu]; exact pc_add genPC 252 4
  have ur : RegsPreserved [.x1] s u := by
    rw [← hu]; exact (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [.x1] _ _)
      (fun _ h => h) (fun _ h => h)
  have um : ∀ q, u.getMem q = s.getMem q := by rw [← hu]; intro q; rfl
  have uA : Holds u r := ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1,
    (ur _ (by decide)).trans hA.2.2⟩
  obtain ⟨v, n, sv, hn, vp, vA, v16, vr, vm⟩ :=
    dbl_run hc hr u up (k.keep ur) uA (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc 5; rw [pc_add] at e; rw [ux1]; exact e)
  rw [ux1] at vp
  have r2 := symRun_reloc eqBlock rfl (blk hc 5 4 (by decide)) v vp trivial
  generalize ht : eqBlock.res.st.toState v
    (eqBlock.res.pc.eval v + (genPC + w (236 + 4 * 5) - 0x1000#64)) = t at r2
  have uv : RegsPreserved eqClob s v := ur.trans vr (by decide) (by decide)
  have v9 : v.getReg .x9 = w c := (vr .x9 (by decide)).trans ((ur .x9 (by decide)).trans h9)
  have v22 : v.getReg .x22 = w V := (vr .x22 (by decide)).trans ((ur .x22 (by decide)).trans h22)
  have bit1 : (if P ≤ r + r then 1 else 0) ≤ 1 := by split_ifs <;> decide
  have t22 : t.getReg .x22 = w (2 * V + if P ≤ r + r then 1 else 0) := by
    rw [← ht, ← shl_or V _ bit1, ← v22, ← v16]; rfl
  have t9 : t.getReg .x9 = w (c - 1) := by
    rw [← ht, ← dec_ne c c1 (by omega), ← v9]; rfl
  have tr : RegsPreserved [.x9, .x22] v t := ht ▸ SymState.regsPreserved rfl v _
  have tp : t.pc = if c - 1 = 0 then genPC + w 272 else genPC + w 252 := by
    have e : t.pc = (if CmpOp.eval .ne (t.getReg .x9) 0#64 then 4092#64 else 4112#64) +
        (genPC + w 256 - 0x1000#64) := by rw [← ht]; rfl
    rw [e, t9]
    by_cases h0 : c - 1 = 0
    · rw [if_pos h0, h0]; exact bv_reloc_off genPC (w 256) 4112#64 _ rfl
    · have ne : CmpOp.eval .ne (w (c - 1)) 0#64 = true := by
        simp only [CmpOp.eval, bne_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        rw [tn_w (by omega)] at this
        exact h0 this
      rw [if_neg h0, if_pos ne]; exact bv_reloc_off genPC (w 256) 4092#64 _ rfl
  have r2' : Steps im v 4 4 t := r2
  refine ⟨t, 1 + n + 4, (r0.trans (sv.trans r2')).of_eq (by omega) (by omega), by omega, tp,
    ⟨(tr _ (by decide)).trans vA.1, (tr _ (by decide)).trans vA.2.1, (tr _ (by decide)).trans vA.2.2⟩,
    t22, t9, uv.trans tr (fun _ h => h) (by decide), fun q => ?_⟩
  rw [← ht, SymState.memEq_of_nil rfl v _ q, vm, um]
theorem dbl_pow (G j x : Nat) :
    (2 ^ j * x % P + 2 ^ j * x % P) % P = 2 ^ (j + 1) * x % P ∧
    2 * (G * 2 ^ j + 2 ^ j * x / P) + (if P ≤ 2 ^ j * x % P + 2 ^ j * x % P then 1 else 0) =
      G * 2 ^ (j + 1) + 2 ^ (j + 1) * x / P := by
  have e1 : G * 2 ^ (j + 1) = 2 * (G * 2 ^ j) := by ring
  have e2 : 2 ^ (j + 1) * x = 2 * (2 ^ j * x) := by ring
  rw [e1, e2]
  obtain ⟨d1, d2⟩ := dbl_div (2 ^ j * x)
  generalize 2 ^ j * x = y at *
  generalize G * 2 ^ j = g
  rw [d1, d2, ← two_mul]
  constructor
  · rfl
  · omega
theorem eq_loop (hc : CodeAt im (genPC + w 236) genPost) (x G : Nat) (hx : x < P) :
    ∀ c, 1 ≤ c → ∀ j (s : MachineState), j + c ≤ 64 →
    s.pc = genPC + w 252 → Consts s → Holds s (2 ^ j * x % P) → s.getReg .x9 = w c →
    s.getReg .x22 = w (G * 2 ^ j + 2 ^ j * x / P) →
    ∃ t n, Steps im s n n t ∧ n ≤ 28 * c ∧ t.pc = genPC + w 272 ∧
      Holds t (2 ^ (j + c) * x % P) ∧ t.getReg .x22 = w (G * 2 ^ (j + c) + 2 ^ (j + c) * x / P) ∧
      Consts t ∧ RegsPreserved eqClob s t ∧ ∀ q, t.getMem q = s.getMem q := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro _ j s hjc hp k hA h9 h22
    obtain ⟨d1, d2⟩ := dbl_pow G j x
    obtain ⟨t, n, st, hn, tp, tA, t22, t9, tr, tm⟩ :=
      eq_step hc (Nat.mod_lt _ (by decide)) s hp k hA h9 (by omega) (by omega) h22
    rw [d1] at tA
    rw [d2] at t22
    have tk : Consts t := k.keep tr
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at tp
      exact ⟨t, n, st, by omega, tp, tA, t22, tk, tr, tm⟩
    · rw [if_neg (by omega)] at tp
      obtain ⟨u, m, su, hm, up, uA, u22, uk, ur, um⟩ :=
        ih (by omega) (j + 1) t (by omega) tp tk tA (by rw [t9]; rfl) t22
      rw [show j + 1 + c = j + (c + 1) by omega] at uA u22
      exact ⟨u, n + m, st.trans su, by omega, up, uA, u22, uk, tr.trans ur (fun _ h => h) (fun _ h => h),
        fun q => (um q).trans (tm q)⟩
def RecAt (s : MachineState) (ptr x : Nat) : Prop :=
  s.getMem (w ptr) = w (x % R) ∧ s.getMem (w (ptr + 8)) = w (x / R % R) ∧
    s.getMem (w (ptr + 16)) = w (x / R2) ∧ s.getMem (w (ptr + 24)) = w (x * 2 ^ 64 / P)
theorem acc8 {p o : Nat} (h8 : p % 8 = 0) (ho : o % 8 = 0) (hr : p + o + 8 ≤ 2 ^ 24) :
    accessValid (w p + w o) 8 = true := by
  rw [BitVec.ofNat_add_ofNat]
  exact accessValid_of_nat _ _ (by rw [tn_w (by omega)]; unfold MEMORY_BYTES; omega)
    (by rw [tn_w (by omega)]; omega)
theorem addr_ne {p a b : Nat} (hr : p + 32 ≤ 2 ^ 24) (ha : a < 32) (hb : b < 32) (hab : a ≠ b) :
    w p + w a ≠ w p + w b := by
  rw [BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat]
  intro h
  have := congrArg BitVec.toNat h
  rw [tn_w (by omega), tn_w (by omega)] at this
  omega
theorem addr_out {p a : Nat} {q : Word} (hr : p + 32 ≤ 2 ^ 24) (ha : a < 32)
    (hq : q.toNat < p ∨ p + 32 ≤ q.toNat) : q ≠ w p + w a := by
  rw [BitVec.ofNat_add_ofNat]
  intro h
  rw [h, tn_w (by omega)] at hq
  omega
theorem w_add (p a : Nat) : w p + w a = w (p + a) := BitVec.ofNat_add_ofNat _ _
theorem w_wrap (G y : Nat) : w (G * 2 ^ 64 + y) = w y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right]
abbrev emitClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22, .x31]
shrincs_block emitStoreBlock := symRun {} ((genPost.drop 0).take 4) 0x1000#64 4
shrincs_block emitTailBlock := symRun {} ((genPost.drop 9).take 5) 0x1000#64 5
theorem emit_run (hc : CodeAt im (genPC + w 236) genPost) {x ptr : Nat} (hx : x < P)
    (h8 : ptr % 8 = 0) (hr : ptr + 32 ≤ 2 ^ 24)
    (s : MachineState) (hp : s.pc = genPC + w 236) (k : Consts s) (hA : Holds s x)
    (h31 : s.getReg .x31 = w ptr) (h17 : s.getReg .x17 &&& ~~~1#64 = s.getReg .x17) :
    ∃ t n, Steps im s n n t ∧ n ≤ 1802 ∧ t.pc = s.getReg .x17 ∧ Holds t x ∧
      t.getReg .x31 = w (ptr + 32) ∧ Consts t ∧ RegsPreserved emitClob s t ∧ RecAt t ptr x ∧
      ∀ q : Word, (q.toNat < ptr ∨ ptr + 32 ≤ q.toNat) → t.getMem q = s.getMem q := by
  have r1 := symRun_reloc emitStoreBlock rfl (blk hc 0 4 (by decide)) s hp (by
    simp only [Result.obligs, emitStoreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h31]
    exact ⟨acc8 h8 (by decide) (by omega), acc8 h8 (by decide) (by omega),
      acc8 h8 (by decide) (by omega)⟩)
  generalize hu : emitStoreBlock.res.st.toState s
    (emitStoreBlock.res.pc.eval s + (genPC + w (236 + 4 * 0) - 0x1000#64)) = u at r1
  have r1' : Steps im s 4 4 u := r1
  have up : u.pc = genPC + w 252 := by rw [← hu]; exact bv_reloc_off genPC (w 236) 4112#64 _ rfl
  have ur : RegsPreserved [.x9] s u := hu ▸ SymState.regsPreserved rfl s _
  have u9 : u.getReg .x9 = w 64 := by rw [← hu]; rfl
  have um : ∀ q, u.getMem q = if q = w ptr + w 16 then s.getReg .x12 else
      if q = w ptr + w 8 then s.getReg .x11 else if q = w ptr + w 0 then s.getReg .x10 else
        s.getMem q := by
    intro q; rw [← hu, ← h31]; rfl
  have uA : Holds u (2 ^ 0 * x % P) := by
    rw [pow_zero, one_mul, Nat.mod_eq_of_lt hx]
    exact ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1,
      (ur _ (by decide)).trans hA.2.2⟩
  have u22 : u.getReg .x22 = w ((s.getReg .x22).toNat * 2 ^ 0 + 2 ^ 0 * x / P) := by
    rw [pow_zero, one_mul, mul_one, Nat.div_eq_of_lt hx, Nat.add_zero, ur _ (by decide)]
    exact w_of rfl
  obtain ⟨v, n, sv, hn, vp, vA, v22, vk, vr, vm⟩ :=
    eq_loop hc x _ hx 64 (by decide) 0 u (by decide) up (k.keep ur) uA u9 u22
  rw [Nat.zero_add, w_wrap, mul_comm (2 ^ 64) x] at v22
  have uv : RegsPreserved eqClob s v := ur.trans vr (by decide) (fun _ h => h)
  have v31 : v.getReg .x31 = w ptr := (uv _ (by decide)).trans h31
  have r2 := symRun_reloc emitTailBlock rfl (blk hc 9 5 (by decide)) v vp (by
    simp only [Result.obligs, emitTailBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v31]
    exact ⟨acc8 h8 (by decide) (by omega), acc8 h8 (by decide) (by omega),
      acc8 h8 (by decide) (by omega), acc8 h8 (by decide) (by omega)⟩)
  generalize hw : emitTailBlock.res.st.toState v
    (emitTailBlock.res.pc.eval v + (genPC + w (236 + 4 * 9) - 0x1000#64)) = t' at r2
  have r2' : Steps im v 5 5 t' := r2
  have tp' : t'.pc = genPC + w (236 + 4 * 14) := by
    rw [← hw]; exact bv_reloc_off genPC (w 272) 4116#64 _ rfl
  have tr' : RegsPreserved [.x10, .x11, .x12, .x31] v t' := hw ▸ SymState.regsPreserved rfl v _
  have t17 : t'.getReg .x17 = s.getReg .x17 :=
    (tr' _ (by decide)).trans ((uv _ (by decide)))
  have r3 := ret_step (op := 0x00088067#32) (rs := .x17) (dst := s.getReg .x17)
    (blk hc 14 1 (by decide)) rfl t' tp' (by rw [t17]; exact h17)
  have vmem : ∀ q, v.getMem q = if q = w ptr + w 16 then s.getReg .x12 else
      if q = w ptr + w 8 then s.getReg .x11 else if q = w ptr + w 0 then s.getReg .x10 else
        s.getMem q := fun q => (vm q).trans (um q)
  have tmem : ∀ q, t'.getMem q = if q = w ptr + w 24 then v.getReg .x22 else v.getMem q := by
    intro q; rw [← hw, ← v31]; rfl
  have ne := fun a b ha hb hab => addr_ne (p := ptr) (a := a) (b := b) hr ha hb hab
  have m0 : v.getMem (w ptr + w 0) = w (x % R) := by
    rw [vmem, if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)), if_pos rfl, hA.1]
  have m1 : v.getMem (w ptr + w 8) = w (x / R % R) := by
    rw [vmem, if_neg (ne 8 16 (by decide) (by decide) (by decide)), if_pos rfl, hA.2.1]
  have m2 : v.getMem (w ptr + w 16) = w (x / R2) := by
    rw [vmem, if_pos rfl, hA.2.2]
  have wz : w ptr + w 0 = w ptr := by rw [w_add, Nat.add_zero]
  have tm0 : t'.getMem (w ptr) = w (x % R) := by
    rw [tmem, if_neg (fun h => ne 0 24 (by decide) (by decide) (by decide) (wz.trans h)), ← wz, m0]
  have tm1 : t'.getMem (w (ptr + 8)) = w (x / R % R) := by
    rw [← w_add, tmem, if_neg (ne 8 24 (by decide) (by decide) (by decide)), m1]
  have tm2 : t'.getMem (w (ptr + 16)) = w (x / R2) := by
    rw [← w_add, tmem, if_neg (ne 16 24 (by decide) (by decide) (by decide)), m2]
  have tm3 : t'.getMem (w (ptr + 24)) = w (x * 2 ^ 64 / P) := by
    rw [← w_add, tmem, if_pos rfl, v22]
  refine ⟨t'.setPC (s.getReg .x17), 4 + n + 5 + 1, ((r1'.trans sv).trans (r2'.trans r3)).of_eq
      (by omega) (by omega), by omega, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨tm0, tm1, tm2, tm3⟩, ?_⟩
  · show t'.getReg .x10 = _
    have e : t'.getReg .x10 = v.getMem (v.getReg .x31) := by rw [← hw]; rfl
    rw [e, v31, ← wz, m0]
  · show t'.getReg .x11 = _
    rw [← m1, ← hw, ← v31]; rfl
  · show t'.getReg .x12 = _
    rw [← m2, ← hw, ← v31]; rfl
  · show t'.getReg .x31 = _
    rw [← w_add, ← v31, ← hw]; rfl
  · exact (vk.keep tr').keep (setPC_regsPreserved [] t' _)
  · exact uv.trans (tr'.trans (setPC_regsPreserved [] t' _) (fun _ h => h) (by decide))
      (by decide) (by decide)
  · intro q hq
    show t'.getMem q = _
    rw [tmem, if_neg (addr_out hr (by decide) hq), vmem, if_neg (addr_out hr (by decide) hq),
      if_neg (addr_out hr (by decide) hq), if_neg (addr_out hr (by decide) hq)]
local notation "ROOT" => (179604897271020696699131516475189915079 : Nat)
def rv (n : Nat) : Nat := ROOT * 2 ^ n % 2 ^ 128
def rh (n : Nat) : Word := w (rv n / 2 ^ 64)
def rl (n : Nat) : Word := w (rv n)
def rbit (n : Nat) : Nat := ROOT / 2 ^ (127 - n) % 2
def mulCost : Nat → Nat
  | 0 => 0
  | n + 1 => mulCost n + 31 + 24 * rbit n
set_option maxRecDepth 100000 in
theorem root_facts : ∀ n < 128,
    (rh n <<< 1 ||| rl n >>> 63) = rh (n + 1) ∧ rl n <<< 1 = rl (n + 1) ∧
    BitVec.slt (rh n) 0#64 = (rbit n == 1) ∧ ((rh (n + 1) ||| rl (n + 1)) != 0#64) = (n != 127) ∧
    ROOT / 2 ^ (127 - n) = 2 * (ROOT / 2 ^ (128 - n)) + rbit n ∧ rbit n ≤ 1 := by
  decide +kernel
theorem cost128 : mulCost 128 = 5576 := by decide +kernel
theorem mul_acc (K x b : Nat) (hb : b ≤ 1) :
    (if b = 1 then ((K * x % P + K * x % P) % P + x) % P else (K * x % P + K * x % P) % P) =
      (2 * K + b) * x % P := by
  rw [← Nat.add_mod]
  interval_cases b
  · simp only [if_neg (by decide : (0 : Nat) ≠ 1), Nat.add_zero]; ring_nf
  · rw [if_pos rfl, Nat.mod_add_mod]; ring_nf
def XHolds (s : MachineState) (x : Nat) : Prop :=
  s.getReg .x21 = w (x % R) ∧ s.getReg .x27 = w (x / R % R) ∧ s.getReg .x9 = w (x / R2)
abbrev mulIterClob : List Reg :=
  [.x1, .x4, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22]
abbrev mulClob : List Reg :=
  [.x1, .x4, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x27]
shrincs_block mulSetBlock := symRun {} ((genPost.drop 15).take 22) 0x1000#64 22
shrincs_block mulTestBlock := symRun {} ((genPost.drop 38).take 1) 0x1000#64 1
shrincs_block mulCopyBlock := symRun {} ((genPost.drop 39).take 3) 0x1000#64 3
shrincs_block mulShiftBlock := symRun {} ((genPost.drop 43).take 6) 0x1000#64 6
theorem XHolds.keep {s t : MachineState} {cl : List Reg} {x : Nat} (h : XHolds s x)
    (r : RegsPreserved cl s t) (h21 : .x21 ∉ cl := by decide) (h27 : .x27 ∉ cl := by decide)
    (h9 : .x9 ∉ cl := by decide) : XHolds t x :=
  ⟨(r _ h21).trans h.1, (r _ h27).trans h.2.1, (r _ h9).trans h.2.2⟩
theorem mul_shift (hc : CodeAt im (genPC + w 236) genPost) {n : Nat} (hn : n < 128)
    (s : MachineState) (hp : s.pc = genPC + w 408) (h4 : s.getReg .x4 = rh n)
    (h22 : s.getReg .x22 = rl n) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if n = 127 then genPC + w 432 else genPC + w 384) ∧
      t.getReg .x4 = rh (n + 1) ∧ t.getReg .x22 = rl (n + 1) ∧
      RegsPreserved [.x4, .x5, .x22] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨f1, f2, -, f4, -⟩ := root_facts n hn
  have r := symRun_reloc mulShiftBlock rfl (blk hc 43 6 (by decide)) s hp trivial
  generalize ht : mulShiftBlock.res.st.toState s
    (mulShiftBlock.res.pc.eval s + (genPC + w (236 + 4 * 43) - 0x1000#64)) = t at r
  have t4 : t.getReg .x4 = rh (n + 1) := by
    rw [← f1, ← h4, ← h22, ← ht]; rfl
  have t22 : t.getReg .x22 = rl (n + 1) := by
    rw [← f2, ← h22, ← ht]; rfl
  have tp : t.pc = (if CmpOp.eval .ne (t.getReg .x4 ||| t.getReg .x22) 0#64 then 4072#64
      else 4120#64) + (genPC + w 408 - 0x1000#64) := by rw [← ht]; rfl
  rw [t4, t22] at tp
  refine ⟨t, r, ?_, t4, t22, ht ▸ SymState.regsPreserved rfl s _,
    ht ▸ SymState.memEq_of_nil rfl s _⟩
  rw [tp]
  change (if (rh (n + 1) ||| rl (n + 1)) != 0#64 then 4072#64 else 4120#64) + _ = _
  rw [f4]
  by_cases h : n = 127
  · subst h; exact bv_reloc_off genPC (w 408) 4120#64 _ rfl
  · rw [if_neg h, if_pos (by simpa using h)]; exact bv_reloc_off genPC (w 408) 4072#64 _ rfl
theorem mul_step (hc : CodeAt im (genPC + w 236) genPost) {x n : Nat} (hx : x < P) (hn : n < 128)
    (s : MachineState) (hp : s.pc = genPC + w 384) (k : Consts s)
    (hA : Holds s (ROOT / 2 ^ (128 - n) * x % P)) (hX : XHolds s x)
    (h4 : s.getReg .x4 = rh n) (h22 : s.getReg .x22 = rl n) :
    ∃ t m, Steps im s m m t ∧ m ≤ 31 + 24 * rbit n ∧
      t.pc = (if n = 127 then genPC + w 432 else genPC + w 384) ∧
      Holds t (ROOT / 2 ^ (128 - (n + 1)) * x % P) ∧ t.getReg .x4 = rh (n + 1) ∧
      t.getReg .x22 = rl (n + 1) ∧ XHolds t x ∧ Consts t ∧ RegsPreserved mulIterClob s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  obtain ⟨-, -, f3, -, f5, f6⟩ := root_facts n hn
  set K := ROOT / 2 ^ (128 - n)
  have hK : ROOT / 2 ^ (128 - (n + 1)) = 2 * K + rbit n := by
    rw [show 128 - (n + 1) = 127 - n by omega]; exact f5
  rw [hK, ← mul_acc K x _ f6]
  have r0 := jal_step (op := 0x034000ef#32) (rd := .x1) (off := 52#21) (blk hc 37 1 (by decide)) rfl s hp
  generalize hu : (s.setReg .x1 (genPC + w (236 + 4 * 37) + 4#64)).setPC
    (genPC + w (236 + 4 * 37) + signExtend21 52#21) = u at r0
  have up : u.pc = genPC + w 436 := by rw [← hu]; exact pc_add genPC 384 52
  have ux1 : u.getReg .x1 = genPC + w 388 := by rw [← hu]; exact pc_add genPC 384 4
  have ur : RegsPreserved [.x1] s u := by
    rw [← hu]; exact (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [.x1] _ _)
      (fun _ h => h) (fun _ h => h)
  have um : ∀ q, u.getMem q = s.getMem q := by rw [← hu]; intro q; rfl
  have uA : Holds u (K * x % P) := ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1,
    (ur _ (by decide)).trans hA.2.2⟩
  obtain ⟨v, n1, sv, hn1, vp, vA, -, vr, vm⟩ :=
    dbl_run hc (Nat.mod_lt _ (by decide)) u up (k.keep ur) uA
      (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc 38; rw [pc_add] at e; rw [ux1]; exact e)
  rw [ux1] at vp
  have uv : RegsPreserved (dblClob ++ [.x1]) s v := ur.trans vr (by decide) (by decide)
  have r1 := symRun_reloc mulTestBlock rfl (blk hc 38 1 (by decide)) v vp trivial
  generalize hw : mulTestBlock.res.st.toState v
    (mulTestBlock.res.pc.eval v + (genPC + w (236 + 4 * 38) - 0x1000#64)) = v' at r1
  have r1' : Steps im v 1 1 v' := r1
  have wr : RegsPreserved [] v v' := hw ▸ SymState.regsPreserved rfl v _
  have wm : ∀ q, v'.getMem q = v.getMem q := hw ▸ SymState.memEq_of_nil rfl v _
  have sv' : RegsPreserved (dblClob ++ [.x1]) s v' := uv.trans wr (fun _ h => h) (by decide)
  have wp : v'.pc = (if CmpOp.eval .ge (v.getReg .x4) 0#64 then 4116#64 else 4100#64) +
      (genPC + w 388 - 0x1000#64) := by rw [← hw]; rfl
  have v4 : v.getReg .x4 = rh n := (uv _ (by decide)).trans h4
  rw [v4] at wp
  change v'.pc = (if (!BitVec.slt (rh n) 0#64) = true then 4116#64 else 4100#64) + _ at wp
  rw [f3] at wp
  have w4 : v'.getReg .x4 = rh n := (sv' _ (by decide)).trans h4
  have w22 : v'.getReg .x22 = rl n := (sv' _ (by decide)).trans h22
  have wA : Holds v' ((K * x % P + K * x % P) % P) :=
    ⟨(wr _ (by decide)).trans vA.1, (wr _ (by decide)).trans vA.2.1, (wr _ (by decide)).trans vA.2.2⟩
  have wX : XHolds v' x := hX.keep sv'
  have wk : Consts v' := k.keep sv'
  by_cases hb : rbit n = 1
  · -- add the multiplicand
    rw [hb] at wp
    have wp' : v'.pc = genPC + w (236 + 4 * 39) := wp.trans (bv_reloc_off genPC (w 388) 4100#64 _ rfl)
    have r2 := symRun_reloc mulCopyBlock rfl (blk hc 39 3 (by decide)) v' wp' trivial
    generalize hy : mulCopyBlock.res.st.toState v'
      (mulCopyBlock.res.pc.eval v' + (genPC + w (236 + 4 * 39) - 0x1000#64)) = y at r2
    have r2' : Steps im v' 3 3 y := r2
    have yp : y.pc = genPC + w (236 + 4 * 42) := by
      rw [← hy]; exact bv_reloc_off genPC (w 392) 4108#64 _ rfl
    have yr : RegsPreserved [.x13, .x14, .x15] v' y := hy ▸ SymState.regsPreserved rfl v' _
    have yB : HoldsB y x := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← wX.1, ← hy]; rfl
      · rw [← wX.2.1, ← hy]; rfl
      · rw [← wX.2.2, ← hy]; rfl
    have r3 := jal_step (op := 0x02c000ef#32) (rd := .x1) (off := 44#21) (blk hc 42 1 (by decide)) rfl y yp
    generalize hz : (y.setReg .x1 (genPC + w (236 + 4 * 42) + 4#64)).setPC
      (genPC + w (236 + 4 * 42) + signExtend21 44#21) = z at r3
    have zp : z.pc = genPC + w 448 := by rw [← hz]; exact pc_add genPC 404 44
    have zx1 : z.getReg .x1 = genPC + w 408 := by rw [← hz]; exact pc_add genPC 404 4
    have zr : RegsPreserved [.x1] y z := by
      rw [← hz]; exact (setReg_regsPreserved (by decide) y _).trans (setPC_regsPreserved [.x1] _ _)
        (fun _ h => h) (fun _ h => h)
    have yz : RegsPreserved [.x1, .x13, .x14, .x15] v' z := yr.trans zr (by decide) (by decide)
    have zA : Holds z ((K * x % P + K * x % P) % P) :=
      ⟨(yz _ (by decide)).trans wA.1, (yz _ (by decide)).trans wA.2.1, (yz _ (by decide)).trans wA.2.2⟩
    have zB : HoldsB z x := ⟨(zr _ (by decide)).trans yB.1, (zr _ (by decide)).trans yB.2.1,
      (zr _ (by decide)).trans yB.2.2⟩
    obtain ⟨a, n2, sa, hn2, ap, aA, -, ar, am⟩ :=
      add_run hc (Nat.mod_lt _ (by decide)) hx z zp (wk.keep yz) zA zB
        (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc 43; rw [pc_add] at e; rw [zx1]; exact e)
    rw [zx1] at ap
    have za : RegsPreserved ([.x1, .x13, .x14, .x15] ++ addClob) v' a := yz.trans ar (by decide) (by decide)
    obtain ⟨t, st, tp, t4, t22, tr, tm⟩ := mul_shift hc hn a ap
      ((za _ (by decide)).trans w4) ((za _ (by decide)).trans w22)
    have all : RegsPreserved mulIterClob s t :=
      (sv'.trans za (c := mulIterClob) (by decide) (by decide)).trans tr (by decide) (by decide)
    refine ⟨t, 1 + n1 + 1 + 3 + 1 + n2 + 6,
      (r0.trans (sv.trans (r1'.trans (r2'.trans (r3.trans (sa.trans st)))))).of_eq (by omega) (by omega),
      by rw [hb]; omega, tp, ?_, t4, t22, hX.keep all, k.keep all, all, ?_⟩
    · rw [if_pos hb]
      exact ⟨(tr _ (by decide)).trans aA.1, (tr _ (by decide)).trans aA.2.1, (tr _ (by decide)).trans aA.2.2⟩
    · intro q
      rw [tm, am, ← hz]
      show y.getMem q = _
      rw [← hy, SymState.memEq_of_nil rfl v' _ q, wm, vm, um]
  · have hb0 : rbit n = 0 := by omega
    rw [hb0] at wp
    have wp' : v'.pc = genPC + w 408 := wp.trans (bv_reloc_off genPC (w 388) 4116#64 _ rfl)
    obtain ⟨t, st, tp, t4, t22, tr, tm⟩ := mul_shift hc hn v' wp' w4 w22
    have all : RegsPreserved mulIterClob s t := sv'.trans tr (by decide) (by decide)
    refine ⟨t, 1 + n1 + 1 + 6, (r0.trans (sv.trans (r1'.trans st))).of_eq (by omega) (by omega),
      by rw [hb0]; omega, tp, ?_, t4, t22, hX.keep all, k.keep all, all, ?_⟩
    · rw [if_neg hb]
      exact ⟨(tr _ (by decide)).trans wA.1, (tr _ (by decide)).trans wA.2.1, (tr _ (by decide)).trans wA.2.2⟩
    · intro q
      rw [tm, wm, vm, um]
theorem mul_loop (hc : CodeAt im (genPC + w 236) genPost) {x : Nat} (hx : x < P) :
    ∀ c, 1 ≤ c → ∀ n (s : MachineState), n + c = 128 →
    s.pc = genPC + w 384 → Consts s → Holds s (ROOT / 2 ^ (128 - n) * x % P) → XHolds s x →
    s.getReg .x4 = rh n → s.getReg .x22 = rl n →
    ∃ t m, Steps im s m m t ∧ m + mulCost n ≤ mulCost 128 ∧ t.pc = genPC + w 432 ∧
      Holds t (ROOT * x % P) ∧ XHolds t x ∧ Consts t ∧ RegsPreserved mulIterClob s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro _ n s hnc hp k hA hX h4 h22
    obtain ⟨t, m, st, hm, tp, tA, t4, t22, tX, tk, tr, tm⟩ := mul_step hc hx (by omega) s hp k hA hX h4 h22
    by_cases h0 : c = 0
    · subst h0
      have hn : n = 127 := by omega
      subst hn
      rw [if_pos rfl] at tp
      refine ⟨t, m, st, ?_, tp, by simpa using tA, tX, tk, tr, tm⟩
      show m + mulCost 127 ≤ mulCost 127 + 31 + 24 * rbit 127
      omega
    · rw [if_neg (by omega)] at tp
      obtain ⟨u, m2, su, hm2, up, uA, uX, uk, ur, um⟩ :=
        ih (by omega) (n + 1) t (by omega) tp tk tA tX t4 t22
      refine ⟨u, m + m2, st.trans su, ?_, up, uA, uX, uk, tr.trans ur (fun _ h => h) (fun _ h => h),
        fun q => (um q).trans (tm q)⟩
      change m + m2 + mulCost n ≤ mulCost 128
      have : mulCost (n + 1) = mulCost n + 31 + 24 * rbit n := rfl
      omega
theorem mul_run (hc : CodeAt im (genPC + w 236) genPost) {x : Nat} (hx : x < P)
    (s : MachineState) (hp : s.pc = genPC + w 296) (k : Consts s) (hA : Holds s x)
    (h17 : s.getReg .x17 &&& ~~~1#64 = s.getReg .x17) :
    ∃ t m, Steps im s m m t ∧ m ≤ 5599 ∧ t.pc = s.getReg .x17 ∧ Holds t (ROOT * x % P) ∧
      Consts t ∧ RegsPreserved mulClob s t ∧ ∀ q, t.getMem q = s.getMem q := by
  have r1 := symRun_reloc mulSetBlock rfl (blk hc 15 22 (by decide)) s hp trivial
  generalize hu : mulSetBlock.res.st.toState s
    (mulSetBlock.res.pc.eval s + (genPC + w (236 + 4 * 15) - 0x1000#64)) = u at r1
  have r1' : Steps im s 22 22 u := r1
  have up : u.pc = genPC + w 384 := by rw [← hu]; exact bv_reloc_off genPC (w 296) 4184#64 _ rfl
  have ur : RegsPreserved [.x4, .x9, .x10, .x11, .x12, .x21, .x22, .x27] s u :=
    hu ▸ SymState.regsPreserved rfl s _
  have uA : Holds u (ROOT / 2 ^ (128 - 0) * x % P) := by
    rw [show ROOT / 2 ^ (128 - 0) = 0 by decide, Nat.zero_mul, Nat.zero_mod]
    refine ⟨?_, ?_, ?_⟩ <;> (rw [← hu]; rfl)
  have uX : XHolds u x := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hA.1, ← hu]; rfl
    · rw [← hA.2.1, ← hu]; rfl
    · rw [← hA.2.2, ← hu]; rfl
  have u4 : u.getReg .x4 = rh 0 := by
    rw [← hu]; show (9736400990513824300#64 : Word) = rh 0; decide
  have u22 : u.getReg .x22 = rl 0 := by
    rw [← hu]; show (11700057872784846279#64 : Word) = rl 0; decide
  obtain ⟨v, m, sv, hm, vp, vA, -, vk, vr, vm⟩ :=
    mul_loop hc hx 128 (by decide) 0 u (by decide) up (k.keep ur) uA uX u4 u22
  rw [cost128] at hm
  have uv : RegsPreserved mulClob s v := ur.trans vr (by decide) (by decide)
  have r3 := ret_step (op := 0x00088067#32) (rs := .x17) (dst := s.getReg .x17)
    (blk hc 49 1 (by decide)) rfl v vp (by rw [uv _ (by decide)]; exact h17)
  refine ⟨v.setPC (s.getReg .x17), 22 + m + 1, (r1'.trans (sv.trans r3)).of_eq (by omega) (by omega),
    by simp only [mulCost] at hm; omega, rfl, ?_, vk.keep (setPC_regsPreserved [] v _),
    uv.trans (setPC_regsPreserved [] v _) (fun _ h => h) (by decide), fun q => ?_⟩
  · exact vA
  · show v.getMem q = _
    rw [vm, ← hu]; rfl
theorem w_wrap1 (y : Nat) : w (y + 18446744073709551616) = w y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact Nat.add_mod_right y _
theorem w_back (b k : Nat) (hk : 18446744073709476992 ≤ k) :
    w (b + 74624) + w k = w (b + (k - 18446744073709476992)) := by
  rw [w_add, show b + 74624 + k = b + (k - 18446744073709476992) + 18446744073709551616 by omega,
    w_wrap1]
theorem w_eq_iff {b x y : Nat} (hb : b + 74624 ≤ 2 ^ 24) (hx : x ≤ 74624) (hy : y ≤ 74624) :
    (w (b + x) = w (b + y)) = (x = y) := by
  apply propext
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [tn_w (by omega), tn_w (by omega)] at this
    omega
  · rintro rfl; rfl
theorem w_eq_iff0 {b y : Nat} (hb : b + 74624 ≤ 2 ^ 24) (hy : y ≤ 74624) :
    (w b = w (b + y)) = (0 = y) := by
  rw [← w_eq_iff hb (Nat.zero_le _) hy, Nat.add_zero]
def hdr (i : Nat) : Nat := Ntt.headerWords.getD i 0
abbrev headClob : List Reg :=
  [.x2, .x5, .x6, .x10, .x11, .x12, .x23, .x28, .x29, .x30, .x31]
shrincs_block headBlock := symRun {} ((genPre.drop 0).take 30) 0x1000#64 30
theorem head_run (hc : SplitAt im genPC postPC jw) {b : Nat} (hb : b % 8 = 0)
    (hr : b + 74624 ≤ 2 ^ 24) (s : MachineState) (hp : s.pc = genPC)
    (sp : s.getReg .x2 = w (b + 74624)) :
    ∃ t, Steps im s 30 33 t ∧ t.pc = genPC + w 120 ∧ t.getReg .x2 = w b ∧
      t.getReg .x31 = w (b + 56) ∧ Holds t 1 ∧ t.getReg .x23 = w 713 ∧ Consts t ∧
      RegsPreserved headClob s t ∧ (∀ i < 7, t.getMem (w (b + 8 * i)) = w (hdr i)) ∧
      ∀ q : Word, (q.toNat < b ∨ b + 56 ≤ q.toNat) → t.getMem q = s.getMem q := by
  have hp' : s.pc = genPC + w (4 * 0) := by
    rw [hp, show w (4 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hpre0 : CodeAt im (genPC + w (4 * 0)) ((genPre.drop 0).take 30) := by
    simpa [List.drop_zero] using hc.pre0
  have r := symRun_reloc headBlock rfl hpre0 s hp' (by
    simp only [Result.obligs, headBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    repeat rw [w_back b _ (by decide)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact accessValid_of_nat _ _ (by rw [tn_w (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [tn_w (by omega)]; omega))
  generalize ht : headBlock.res.st.toState s
    (headBlock.res.pc.eval s + (genPC + w (4 * 0) - 0x1000#64)) = t at r
  have um : ∀ q, t.getMem q = memEval s headBlock.res.st.mem q := fun q => by rw [← ht]; rfl
  refine ⟨t, r, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ht ▸ SymState.regsPreserved rfl s _,
    fun i hi => ?_, fun q hq => ?_⟩
  · rw [← ht]; exact bv_reloc_off genPC (w 0) 4216#64 _ rfl
  · rw [← ht]
    change s.getReg .x2 + 18446744073709476992#64 = _
    rw [sp, w_back b _ (by decide)]; rfl
  · rw [← ht]
    change s.getReg .x2 + 18446744073709477048#64 = _
    rw [sp, w_back b _ (by decide)]
  all_goals try (rw [← ht]; rfl)
  · rw [um]
    simp only [headBlock.res, memEval, Addr.eval, E.eval, sp]
    repeat rw [w_back b _ (by decide)]
    interval_cases i <;> simp only [Nat.reduceSub, Nat.reduceMul, Nat.add_zero] <;> split_ifs <;>
      first
      | decide
      | (rename_i h; exact absurd (cast (w_eq_iff hr (by decide) (by decide)) h) (by decide))
      | (rename_i h; exact absurd (cast (w_eq_iff0 hr (by decide)) h) (by decide))
  · rw [um]
    have ne : ∀ o, o < 56 → (q = w (b + o)) = False := by
      intro o ho; apply propext; constructor
      · rintro rfl; rw [tn_w (by omega)] at hq; omega
      · intro h; exact h.elim
    simp only [headBlock.res, memEval, Addr.eval, E.eval, sp]
    repeat rw [w_back b _ (by decide)]
    simp only [Nat.reduceSub, ne _ (by decide : (0:Nat) < 56), ne _ (by decide : (8:Nat) < 56),
      ne _ (by decide : (16:Nat) < 56), ne _ (by decide : (24:Nat) < 56), ne _ (by decide : (32:Nat) < 56),
      ne _ (by decide : (40:Nat) < 56), ne _ (by decide : (48:Nat) < 56), if_false]
def twiddleV (k : Nat) : Nat :=
  let j := (k + 3) % 3
  let i := (k + 3 - 43 * j) / 3
  (ROOT ^ i % P) * R ^ j % P
def recVal (m : Nat) : Nat := if m < 713 then 2 ^ m % P else twiddleV (m - 713)
def HdrAt (s : MachineState) (b : Nat) : Prop := ∀ i < 7, s.getMem (w (b + 8 * i)) = w (hdr i)
def RecsAt (s : MachineState) (b : Nat) (D : Nat → Prop) : Prop :=
  ∀ m, D m → RecAt s (b + 56 + 32 * m) (recVal m)
def Only (s t : MachineState) (p : Nat) : Prop :=
  ∀ q : Word, (q.toNat < p ∨ p + 32 ≤ q.toNat) → t.getMem q = s.getMem q
theorem RecAt.keep {s t : MachineState} {p p' x : Nat} (h : RecAt s p' x) (o : Only s t p)
    (hr : p' + 32 ≤ 2 ^ 24) (hd : p' + 32 ≤ p ∨ p + 32 ≤ p') : RecAt t p' x := by
  have e : ∀ a, a < 32 → t.getMem (w (p' + a)) = s.getMem (w (p' + a)) := fun a ha =>
    o _ (by rw [tn_w (by omega)]; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show w p' = w (p' + 0) by rw [Nat.add_zero], e 0 (by decide), Nat.add_zero]; exact h.1
  · rw [e 8 (by decide)]; exact h.2.1
  · rw [e 16 (by decide)]; exact h.2.2.1
  · rw [e 24 (by decide)]; exact h.2.2.2
theorem HdrAt.keep {s t : MachineState} {b p : Nat} (h : HdrAt s b) (o : Only s t p)
    (hp : b + 56 ≤ p) (hr : b + 56 ≤ 2 ^ 24) : HdrAt t b := fun i hi => by
  rw [o _ (by rw [tn_w (by omega)]; omega)]; exact h i hi
theorem Only.frame {s t : MachineState} {b p : Nat} (o : Only s t p) (h1 : b ≤ p)
    (h2 : p + 32 ≤ b + 74616) : MemEqOutside [(b, b + 74616)] s t := by
  intro q hq
  have := hq _ (List.mem_singleton_self _)
  exact o q (by simp only at this; omega)
abbrev twClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x22, .x23, .x31]
shrincs_block twTailBlock := symRun {} ((genPre.drop 32).take 2) 0x1000#64 2
theorem two_pow_step (i : Nat) : (2 ^ i % P + 2 ^ i % P) % P = 2 ^ (i + 1) % P := by
  rw [← Nat.add_mod, pow_succ, Nat.mul_two]
theorem tw_step (hc : SplitAt im genPC postPC jw) {b i c : Nat} (hb : b % 8 = 0)
    (hr : b + 74624 ≤ 2 ^ 24) (hi : i < 713) (hcnt : i + c = 713)
    (s : MachineState) (hp : s.pc = genPC + w 120) (k : Consts s) (hA : Holds s (2 ^ i % P))
    (h31 : s.getReg .x31 = w (b + 56 + 32 * i)) (h23 : s.getReg .x23 = w c) :
    ∃ t n, Steps im s n n t ∧ n ≤ 1829 ∧
      t.pc = (if c - 1 = 0 then genPC + w 136 else genPC + w 120) ∧
      Holds t (2 ^ (i + 1) % P) ∧ t.getReg .x31 = w (b + 56 + 32 * (i + 1)) ∧
      t.getReg .x23 = w (c - 1) ∧ Consts t ∧ RegsPreserved twClob s t ∧
      RecAt t (b + 56 + 32 * i) (2 ^ i % P) ∧ Only s t (b + 56 + 32 * i) := by
  obtain ⟨op30, off30, hc30, hd30, ht30⟩ := hc.j30
  have r0 := jal_step hc30 hd30 s hp
  generalize hu : (s.setReg .x17 (genPC + w 120 + 4#64)).setPC
    (genPC + w 120 + signExtend21 off30) = u at r0
  have up : u.pc = (postPC - w 236) + w 236 := by
    rw [← hu]; change genPC + w 120 + signExtend21 off30 = _; rw [ht30]; bv_omega
  have u17 : u.getReg .x17 = genPC + w 124 := by rw [← hu]; exact pc_add genPC 120 4
  have ur : RegsPreserved [.x17] s u := by
    rw [← hu]; exact (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [.x17] _ _)
      (fun _ h => h) (fun _ h => h)
  have um : ∀ q, u.getMem q = s.getMem q := by rw [← hu]; intro q; rfl
  have hx : 2 ^ i % P < P := Nat.mod_lt _ (by decide)
  obtain ⟨v, n1, sv, hn1, vp, vA, v31, vk, vr, vrec, vo⟩ :=
    emit_run hc.post_fake hx (by omega) (by omega) u up (k.keep ur)
      ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1, (ur _ (by decide)).trans hA.2.2⟩
      ((ur _ (by decide)).trans h31)
      (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc.pre0 31; rw [u17]; exact e)
  rw [u17] at vp
  obtain ⟨op31, off31, hc31, hd31, ht31⟩ := hc.j31
  have r1 := jal_step hc31 hd31 v vp
  generalize hy : (v.setReg .x1 (genPC + w 124 + 4#64)).setPC
    (genPC + w 124 + signExtend21 off31) = y at r1
  have yp : y.pc = (postPC - w 236) + w 436 := by
    rw [← hy]; change genPC + w 124 + signExtend21 off31 = _; rw [ht31]
    change postPC + w 200 = (postPC - w 236) + w 436; bv_omega
  have y1 : y.getReg .x1 = genPC + w 128 := by rw [← hy]; exact pc_add genPC 124 4
  have yr : RegsPreserved [.x1] v y := by
    rw [← hy]; exact (setReg_regsPreserved (by decide) v _).trans (setPC_regsPreserved [.x1] _ _)
      (fun _ h => h) (fun _ h => h)
  have ym : ∀ q, y.getMem q = v.getMem q := by rw [← hy]; intro q; rfl
  obtain ⟨z, n2, sz, hn2, zp, zA, -, zr, zm⟩ :=
    dbl_run hc.post_fake hx y yp (vk.keep yr)
      ⟨(yr _ (by decide)).trans vA.1, (yr _ (by decide)).trans vA.2.1, (yr _ (by decide)).trans vA.2.2⟩
      (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc.pre0 32; rw [y1]; exact e)
  rw [y1] at zp
  have r2 := symRun_reloc twTailBlock rfl (hc.blkP1 32 2 (by decide) (by decide)) z zp trivial
  generalize ht : twTailBlock.res.st.toState z
    (twTailBlock.res.pc.eval z + (genPC + w (4 * 32) - 0x1000#64)) = t at r2
  have r2' : Steps im z 2 2 t := r2
  have tr : RegsPreserved [.x23] z t := ht ▸ SymState.regsPreserved rfl z _
  have all : RegsPreserved twClob s t :=
    (((ur.trans vr (c := twClob) (by decide) (by decide)).trans yr (c := twClob) (by decide) (by decide)).trans zr
      (c := twClob) (by decide) (by decide)).trans tr (c := twClob) (by decide) (by decide)
  have z23 : z.getReg .x23 = w c := by
    rw [zr _ (by decide), yr _ (by decide), vr _ (by decide), ur _ (by decide), h23]
  have t23 : t.getReg .x23 = w (c - 1) := by
    rw [← ht, ← dec_ne c (by omega) (by omega), ← z23]; rfl
  have tp : t.pc = (if CmpOp.eval .ne (t.getReg .x23) 0#64 then 4088#64 else 4104#64) +
      (genPC + w 128 - 0x1000#64) := by rw [← ht]; rfl
  rw [t23] at tp
  have tm : ∀ q, t.getMem q = v.getMem q := fun q => by
    rw [← ht, SymState.memEq_of_nil rfl z _ q, zm, ym]
  refine ⟨t, 1 + n1 + 1 + n2 + 2, (r0.trans (sv.trans (r1.trans (sz.trans r2')))).of_eq
      (by omega) (by omega), by omega, ?_, ?_, ?_, t23, ((vk.keep yr).keep zr).keep tr, all, ?_, ?_⟩
  · rw [tp]
    by_cases h0 : c - 1 = 0
    · rw [if_pos h0, h0]; exact bv_reloc_off genPC (w 128) 4104#64 _ rfl
    · have ne : CmpOp.eval .ne (w (c - 1)) 0#64 = true := by
        simp only [CmpOp.eval, bne_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        rw [tn_w (by omega)] at this
        exact h0 this
      rw [if_neg h0, if_pos ne]; exact bv_reloc_off genPC (w 128) 4088#64 _ rfl
  · rw [← two_pow_step]
    exact ⟨(tr _ (by decide)).trans zA.1, (tr _ (by decide)).trans zA.2.1, (tr _ (by decide)).trans zA.2.2⟩
  · rw [tr _ (by decide), zr _ (by decide), yr _ (by decide), v31]
    congr 1
  · exact ⟨(tm _).trans vrec.1, (tm _).trans vrec.2.1, (tm _).trans vrec.2.2.1, (tm _).trans vrec.2.2.2⟩
  · intro q hq
    rw [tm, vo q hq, um]
theorem RecsAt.add {s t : MachineState} {b : Nat} {D : Nat → Prop} {m0 : Nat}
    (h : RecsAt s b D) (o : Only s t (b + 56 + 32 * m0)) (hr : b + 74624 ≤ 2 ^ 24)
    (hD : ∀ m, D m → m ≠ m0 ∧ m < 2330) (hnew : RecAt t (b + 56 + 32 * m0) (recVal m0)) :
    RecsAt t b (fun m => D m ∨ m = m0) := by
  rintro m (hm | rfl)
  · obtain ⟨ne, lt⟩ := hD m hm
    exact (h m hm).keep o (by omega) (by omega)
  · exact hnew
theorem tw_loop (hc : SplitAt im genPC postPC jw) {b : Nat} (hb : b % 8 = 0)
    (hr : b + 74624 ≤ 2 ^ 24) :
    ∀ c, 1 ≤ c → ∀ i (s : MachineState), i + c = 713 →
    s.pc = genPC + w 120 → Consts s → Holds s (2 ^ i % P) → s.getReg .x31 = w (b + 56 + 32 * i) →
    s.getReg .x23 = w c → HdrAt s b → RecsAt s b (· < i) →
    ∃ t n, Steps im s n n t ∧ n ≤ 1829 * c ∧ t.pc = genPC + w 136 ∧
      t.getReg .x31 = w (b + 56 + 32 * 713) ∧ Consts t ∧ HdrAt t b ∧ RecsAt t b (· < 713) ∧
      RegsPreserved twClob s t ∧ MemEqOutside [(b, b + 74616)] s t := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro _ i s hic hp k hA h31 h23 hH hR
    obtain ⟨t, n, st, hn, tp, tA, t31, t23, tk, tr, trec, tO⟩ :=
      tw_step hc hb hr (by omega) hic s hp k hA h31 h23
    have tH : HdrAt t b := hH.keep tO (by omega) (by omega)
    have tR : RecsAt t b (· < i + 1) := by
      have e := hR.add tO hr (fun m hm => ⟨by omega, by omega⟩)
        (by rw [show recVal i = 2 ^ i % P from if_pos (by omega)]; exact trec)
      intro m hm
      exact e m (by omega)
    have tf : MemEqOutside [(b, b + 74616)] s t := tO.frame (by omega) (by omega)
    by_cases h0 : c = 0
    · subst h0
      have hi : i = 712 := by omega
      subst hi
      rw [if_pos rfl] at tp
      exact ⟨t, n, st, by omega, tp, t31, tk, tH, tR, tr, tf⟩
    · rw [if_neg (by omega)] at tp
      obtain ⟨u, m, su, hm, up, u31, uk, uH, uR, ur, uf⟩ :=
        ih (by omega) (i + 1) t (by omega) tp tk tA t31 (by rw [t23]; rfl) tH tR
      exact ⟨u, n + m, st.trans su, by omega, up, u31, uk, uH, uR, tr.trans ur (fun _ h => h)
        (fun _ h => h), tf.trans uf⟩
theorem modmul (a b c : Nat) : a * (b % P * c % P) % P = a * b % P * c % P := by
  have h1 : b % P * c % P ≡ b * c [MOD P] :=
    (Nat.mod_modEq _ _).trans ((Nat.mod_modEq b P).mul_right c)
  have h2 : a * b % P * c ≡ a * b * c [MOD P] := (Nat.mod_modEq (a * b) P).mul_right c
  show Nat.ModEq P (a * (b % P * c % P)) (a * b % P * c)
  exact (h1.mul_left a).trans (by rw [← mul_assoc]; exact h2.symm)
theorem twiddleV_eq (j n : Nat) (hj : j < 3) :
    twiddleV (j + 3 * n) = ROOT ^ ((j + 3 * n + 3 - 43 * j) / 3) % P * R ^ j % P := by
  unfold twiddleV
  simp only []
  rw [show (j + 3 * n + 3) % 3 = j by omega]
def prevV (j n : Nat) : Nat := if n = 0 then R ^ j % P else twiddleV (j + 3 * (n - 1))
theorem prevV_lt (j n : Nat) : prevV j n < P := by
  unfold prevV; split_ifs
  · exact Nat.mod_lt _ (by decide)
  · unfold twiddleV; exact Nat.mod_lt _ (by decide)
theorem lane_val (j n : Nat) (hj : j < 3) :
    (if 43 * j ≤ j + 3 * n then ROOT * prevV j n % P else prevV j n) = twiddleV (j + 3 * n) := by
  rw [twiddleV_eq j n hj]
  unfold prevV
  by_cases h : 43 * j ≤ j + 3 * n
  · rw [if_pos h]
    by_cases hn : n = 0
    · subst hn
      have : j = 0 := by omega
      subst this
      rw [if_pos rfl]
      norm_num
    · rw [if_neg hn, twiddleV_eq j (n - 1) hj, modmul,
        show (j + 3 * n + 3 - 43 * j) / 3 = (j + 3 * (n - 1) + 3 - 43 * j) / 3 + 1 by omega, pow_succ']
  · rw [if_neg h, show (j + 3 * n + 3 - 43 * j) / 3 = 0 by omega, pow_zero]
    split_ifs
    · rw [Nat.one_mod_eq_one.mpr (by decide), one_mul]
    · rw [twiddleV_eq j (n - 1) hj, show (j + 3 * (n - 1) + 3 - 43 * j) / 3 = 0 by omega, pow_zero]
abbrev recClob : List Reg :=
  [.x1, .x4, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23,
    .x27, .x31]
shrincs_block recTestBlock := symRun {} ((genPre.drop 47).take 1) 0x1000#64 1
shrincs_block recTailBlock := symRun {} ((genPre.drop 50).take 3) 0x1000#64 3
theorem rec_pre (hc : SplitAt im genPC postPC jw) {v pk th : Nat} (hv : v < P)
    (hk : pk < 2 ^ 64) (ht : th < 2 ^ 64)
    (s : MachineState) (hp : s.pc = genPC + w 188) (k : Consts s) (hA : Holds s v)
    (h31 : s.getReg .x31 = w pk) (h8 : s.getReg .x8 = w th) :
    ∃ t n, Steps im s n n t ∧ n ≤ 5601 ∧ t.pc = genPC + w 196 ∧
      Holds t (if th ≤ pk then ROOT * v % P else v) ∧ Consts t ∧ RegsPreserved (mulClob ++ [.x17]) s t ∧
      ∀ q, t.getMem q = s.getMem q := by
  have r1 := symRun_reloc recTestBlock rfl (hc.blkP1 47 1 (by decide) (by decide)) s hp trivial
  generalize hu : recTestBlock.res.st.toState s
    (recTestBlock.res.pc.eval s + (genPC + w (4 * 47) - 0x1000#64)) = u at r1
  have r1' : Steps im s 1 1 u := r1
  have ur : RegsPreserved [] s u := hu ▸ SymState.regsPreserved rfl s _
  have um : ∀ q, u.getMem q = s.getMem q := hu ▸ SymState.memEq_of_nil rfl s _
  have up : u.pc = (if CmpOp.eval .ltu (s.getReg .x31) (s.getReg .x8) then 4104#64 else 4100#64) +
      (genPC + w 188 - 0x1000#64) := by rw [← hu]; rfl
  have cmp : CmpOp.eval .ltu (s.getReg .x31) (s.getReg .x8) = decide (pk < th) := by
    rw [h31, h8]
    show decide ((w pk).toNat < (w th).toNat) = _
    rw [tn_w hk, tn_w ht]
  rw [cmp] at up
  have uA : Holds u v := ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1,
    (ur _ (by decide)).trans hA.2.2⟩
  by_cases hlt : pk < th
  · rw [if_pos (decide_eq_true hlt)] at up
    refine ⟨u, 1, r1', by omega, up.trans (bv_reloc_off genPC (w 188) 4104#64 _ rfl), ?_, k.keep ur,
      fun r _ => ur r (by simp), um⟩
    rw [if_neg (by omega)]; exact uA
  · rw [if_neg (by simpa using hlt)] at up
    have up' : u.pc = genPC + w 192 := up.trans (bv_reloc_off genPC (w 188) 4100#64 _ rfl)
    obtain ⟨op48, off48, hc48, hd48, ht48⟩ := hc.j48
    have r2 := jal_step hc48 hd48 u up'
    generalize hy : (u.setReg .x17 (genPC + w 192 + 4#64)).setPC
      (genPC + w 192 + signExtend21 off48) = y at r2
    have yp : y.pc = (postPC - w 236) + w 296 := by
      rw [← hy]; change genPC + w 192 + signExtend21 off48 = _; rw [ht48]
      change postPC + w 60 = (postPC - w 236) + w 296; bv_omega
    have y17 : y.getReg .x17 = genPC + w 196 := by rw [← hy]; exact pc_add genPC 192 4
    have yr : RegsPreserved [.x17] u y := by
      rw [← hy]; exact (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [.x17] _ _)
        (fun _ h => h) (fun _ h => h)
    have ym : ∀ q, y.getMem q = u.getMem q := by rw [← hy]; intro q; rfl
    obtain ⟨t, n, st, hn, tp, tA, tk, tr, tm⟩ :=
      mul_run hc.post_fake hv y yp ((k.keep ur).keep yr)
        ⟨(yr _ (by decide)).trans uA.1, (yr _ (by decide)).trans uA.2.1, (yr _ (by decide)).trans uA.2.2⟩
        (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc.pre0 49; rw [y17]; exact e)
    rw [y17] at tp
    refine ⟨t, 1 + (1 + n), r1'.trans (r2.trans st), by omega, tp, by rw [if_pos (by omega)]; exact tA, tk,
      (ur.trans yr (c := mulClob ++ [.x17]) (by decide) (by decide)).trans tr (by decide) (by decide),
      fun q => (tm q).trans ((ym q).trans (um q))⟩
theorem rec_post (hc : SplitAt im genPC postPC jw) {v pk c : Nat} (hv : v < P)
    (h8 : pk % 8 = 0) (hr : pk + 32 ≤ 2 ^ 24) (c1 : 1 ≤ c) (c2 : c ≤ 2 ^ 63)
    (s : MachineState) (hp : s.pc = genPC + w 196) (k : Consts s) (hA : Holds s v)
    (h31 : s.getReg .x31 = w pk) (h23 : s.getReg .x23 = w c) :
    ∃ t n, Steps im s n n t ∧ n ≤ 1806 ∧
      t.pc = (if c - 1 = 0 then genPC + w 212 else genPC + w 188) ∧
      Holds t v ∧ t.getReg .x31 = w (pk + 96) ∧ t.getReg .x23 = w (c - 1) ∧ Consts t ∧
      RegsPreserved (emitClob ++ [.x17, .x23]) s t ∧ RecAt t pk v ∧ Only s t pk := by
  obtain ⟨op49, off49, hc49, hd49, ht49⟩ := hc.j49
  have r0 := jal_step hc49 hd49 s hp
  generalize hu : (s.setReg .x17 (genPC + w 196 + 4#64)).setPC
    (genPC + w 196 + signExtend21 off49) = u at r0
  have up : u.pc = (postPC - w 236) + w 236 := by
    rw [← hu]; change genPC + w 196 + signExtend21 off49 = _; rw [ht49]; bv_omega
  have u17 : u.getReg .x17 = genPC + w 200 := by rw [← hu]; exact pc_add genPC 196 4
  have ur : RegsPreserved [.x17] s u := by
    rw [← hu]; exact (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [.x17] _ _)
      (fun _ h => h) (fun _ h => h)
  have um : ∀ q, u.getMem q = s.getMem q := by rw [← hu]; intro q; rfl
  obtain ⟨v', n1, sv, hn1, vp, vA, v31, vk, vr, vrec, vo⟩ :=
    emit_run hc.post_fake hv h8 (by omega) u up (k.keep ur)
      ⟨(ur _ (by decide)).trans hA.1, (ur _ (by decide)).trans hA.2.1, (ur _ (by decide)).trans hA.2.2⟩
      ((ur _ (by decide)).trans h31)
      (by have e := ShrincsGolfCandidate.S2795.Machine.MemPreds.bv_ret_align hc.pre0 50; rw [u17]; exact e)
  rw [u17] at vp
  have r2 := symRun_reloc recTailBlock rfl (hc.blkP2 50 3 (by decide) (by decide)) v' vp trivial
  generalize ht : recTailBlock.res.st.toState v'
    (recTailBlock.res.pc.eval v' + (genPC + w (4 * 50) - 0x1000#64)) = t at r2
  have r2' : Steps im v' 3 3 t := r2
  have tr : RegsPreserved [.x23, .x31] v' t := ht ▸ SymState.regsPreserved rfl v' _
  have v23 : v'.getReg .x23 = w c := by rw [vr _ (by decide), ur _ (by decide), h23]
  have t23 : t.getReg .x23 = w (c - 1) := by
    rw [← ht, ← dec_ne c c1 c2, ← v23]; rfl
  have t31 : t.getReg .x31 = w (pk + 96) := by
    rw [← ht, show pk + 96 = pk + 32 + 64 by omega, ← w_add (pk + 32), ← v31]; rfl
  have tp : t.pc = (if CmpOp.eval .ne (t.getReg .x23) 0#64 then 4084#64 else 4108#64) +
      (genPC + w 200 - 0x1000#64) := by rw [← ht]; rfl
  rw [t23] at tp
  have tm : ∀ q, t.getMem q = v'.getMem q := fun q => by rw [← ht, SymState.memEq_of_nil rfl v' _ q]
  refine ⟨t, 1 + n1 + 3, (r0.trans (sv.trans r2')).of_eq (by omega) (by omega), by omega, ?_,
    ⟨(tr _ (by decide)).trans vA.1, (tr _ (by decide)).trans vA.2.1, (tr _ (by decide)).trans vA.2.2⟩,
    t31, t23, vk.keep tr,
    (ur.trans vr (c := emitClob ++ [.x17, .x23]) (by decide) (by decide)).trans tr (by decide) (by decide),
    ⟨(tm _).trans vrec.1, (tm _).trans vrec.2.1, (tm _).trans vrec.2.2.1, (tm _).trans vrec.2.2.2⟩,
    fun q hq => by rw [tm, vo q hq, um]⟩
  rw [tp]
  by_cases h0 : c - 1 = 0
  · rw [if_pos h0, h0]; exact bv_reloc_off genPC (w 200) 4108#64 _ rfl
  · have ne : CmpOp.eval .ne (w (c - 1)) 0#64 = true := by
      simp only [CmpOp.eval, bne_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [tn_w (by omega)] at this
      exact h0 this
    rw [if_neg h0, if_pos ne]; exact bv_reloc_off genPC (w 200) 4084#64 _ rfl
def Dn (j n m : Nat) : Prop :=
  m < 713 ∨ (713 ≤ m ∧ m < 2330 ∧ ((m - 713) % 3 < j ∨ ((m - 713) % 3 = j ∧ (m - 713) / 3 < n)))
theorem rec_loop (hc : SplitAt im genPC postPC jw) {b j : Nat} (hb : b % 8 = 0)
    (hr : b + 74624 ≤ 2 ^ 24) (hj : j < 3) :
    ∀ c, 1 ≤ c → ∀ n (s : MachineState), n + c = 539 →
    s.pc = genPC + w 188 → Consts s → Holds s (prevV j n) →
    s.getReg .x31 = w (b + 22872 + 32 * (j + 3 * n)) → s.getReg .x8 = w (b + 22872 + 1376 * j) →
    s.getReg .x23 = w c → HdrAt s b → RecsAt s b (Dn j n) →
    ∃ t m, Steps im s m m t ∧ m ≤ 7407 * c ∧ t.pc = genPC + w 212 ∧ Consts t ∧ HdrAt t b ∧
      RecsAt t b (Dn j 539) ∧ RegsPreserved recClob s t ∧ MemEqOutside [(b, b + 74616)] s t := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro _ n s hnc hp k hA h31 h8 h23 hH hR
    obtain ⟨u, n1, su, hn1, up, uA, uk, ur, um⟩ :=
      rec_pre hc (prevV_lt j n) (by omega) (by omega) s hp k hA h31 h8
    have e : (if b + 22872 + 1376 * j ≤ b + 22872 + 32 * (j + 3 * n) then ROOT * prevV j n % P
        else prevV j n) = twiddleV (j + 3 * n) := by
      rw [← lane_val j n hj]
      by_cases h : 43 * j ≤ j + 3 * n
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e] at uA
    have hv : twiddleV (j + 3 * n) < P := by unfold twiddleV; exact Nat.mod_lt _ (by decide)
    obtain ⟨t, n2, st, hn2, tp, tA, t31, t23, tk, tr, trec, tO⟩ :=
      rec_post hc hv (by omega) (by omega) (by omega) (by omega) u up uk uA
        ((ur _ (by decide)).trans h31) ((ur _ (by decide)).trans h23)
    have ut : RegsPreserved recClob s t := ur.trans tr (by decide) (by decide)
    have pk : b + 22872 + 32 * (j + 3 * n) = b + 56 + 32 * (713 + j + 3 * n) := by omega
    have tO' : Only s t (b + 56 + 32 * (713 + j + 3 * n)) := fun q hq => by
      rw [tO q (by omega), um]
    have tH : HdrAt t b := hH.keep tO' (by omega) (by omega)
    have tR : RecsAt t b (Dn j (n + 1)) := by
      have e2 := hR.add tO' hr (fun m hm => by unfold Dn at hm; omega)
        (by rw [show recVal (713 + j + 3 * n) = twiddleV (j + 3 * n) by
              unfold recVal; rw [if_neg (by omega)]; congr 1; omega, ← pk]; exact trec)
      intro m hm
      exact e2 m (by unfold Dn at hm ⊢; omega)
    have tf : MemEqOutside [(b, b + 74616)] s t := tO'.frame (by omega) (by omega)
    have tA' : Holds t (prevV j (n + 1)) := by
      unfold prevV; rw [if_neg (by omega), show n + 1 - 1 = n by omega]; exact tA
    have t8 : t.getReg .x8 = w (b + 22872 + 1376 * j) := (ut _ (by decide)).trans h8
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at tp
      have hn : n = 538 := by omega
      subst hn
      exact ⟨t, n1 + n2, su.trans st, by omega, tp, tk, tH, tR, ut, tf⟩
    · rw [if_neg (by omega)] at tp
      obtain ⟨v, m, sv, hm, vp, vk, vH, vR, vr, vf⟩ :=
        ih (by omega) (n + 1) t (by omega) tp tk tA'
          (by rw [t31]; congr 1) t8 (by rw [t23]; rfl) tH tR
      exact ⟨v, n1 + n2 + m, (su.trans st).trans sv, by omega, vp, vk, vH, vR,
        ut.trans vr (fun _ h => h) (fun _ h => h), tf.trans vf⟩
def Seeds (s : MachineState) (j : Nat) : Prop :=
  s.getReg .x24 = w (if j = 0 then 1 else 0) ∧ s.getReg .x25 = w (if j = 1 then 1 else 0) ∧
    s.getReg .x26 = w (if j = 2 then 1 else 0)
abbrev laneClob : List Reg := recClob ++ [.x8, .x19, .x20, .x24, .x25, .x26]
shrincs_block laneBlock := symRun {} ((genPre.drop 40).take 7) 0x1000#64 7
shrincs_block laneTailBlock := symRun {} ((genPre.drop 53).take 5) 0x1000#64 5
theorem lane_step (hc : SplitAt im genPC postPC jw) {b j : Nat} (hb : b % 8 = 0)
    (hr : b + 74624 ≤ 2 ^ 24) (hj : j < 3)
    (s : MachineState) (hp : s.pc = genPC + w 160) (k : Consts s)
    (h31 : s.getReg .x31 = w (b + 22872 + 32 * j)) (h20 : s.getReg .x20 = w (b + 22872 + 32 * j))
    (h8 : s.getReg .x8 = w (b + 22872 + 1376 * j)) (h19 : s.getReg .x19 = w (3 - j))
    (hs : Seeds s j) (hH : HdrAt s b) (hR : RecsAt s b (Dn j 0)) :
    ∃ t m, Steps im s m m t ∧ m ≤ 12 + 7407 * 539 ∧
      t.pc = (if j = 2 then genPC + w 232 else genPC + w 160) ∧ Consts t ∧
      t.getReg .x31 = w (b + 22872 + 32 * (j + 1)) ∧ t.getReg .x20 = w (b + 22872 + 32 * (j + 1)) ∧
      t.getReg .x8 = w (b + 22872 + 1376 * (j + 1)) ∧ t.getReg .x19 = w (3 - (j + 1)) ∧
      Seeds t (j + 1) ∧ HdrAt t b ∧ RecsAt t b (Dn (j + 1) 0) ∧ RegsPreserved laneClob s t ∧
      MemEqOutside [(b, b + 74616)] s t := by
  have r1 := symRun_reloc laneBlock rfl (hc.blkP1 40 7 (by decide) (by decide)) s hp trivial
  generalize hu : laneBlock.res.st.toState s
    (laneBlock.res.pc.eval s + (genPC + w (4 * 40) - 0x1000#64)) = u at r1
  have r1' : Steps im s 7 7 u := r1
  have up : u.pc = genPC + w 188 := by rw [← hu]; exact bv_reloc_off genPC (w 160) 4124#64 _ rfl
  have ur : RegsPreserved [.x10, .x11, .x12, .x23, .x24, .x25, .x26] s u :=
    hu ▸ SymState.regsPreserved rfl s _
  have um : ∀ q, u.getMem q = s.getMem q := hu ▸ SymState.memEq_of_nil rfl s _
  have uA : Holds u (prevV j 0) := by
    have e10 : u.getReg .x10 = s.getReg .x24 := by rw [← hu]; rfl
    have e11 : u.getReg .x11 = s.getReg .x25 := by rw [← hu]; rfl
    have e12 : u.getReg .x12 = s.getReg .x26 := by rw [← hu]; rfl
    unfold prevV
    rw [if_pos rfl]
    refine ⟨e10.trans (hs.1.trans ?_), e11.trans (hs.2.1.trans ?_), e12.trans (hs.2.2.trans ?_)⟩ <;>
      interval_cases j <;> decide
  have u23 : u.getReg .x23 = w 539 := by rw [← hu]; rfl
  have useed : Seeds u (j + 1) := by
    have e24 : u.getReg .x24 = w 0 := by rw [← hu]; rfl
    have e25 : u.getReg .x25 = s.getReg .x24 := by rw [← hu]; rfl
    have e26 : u.getReg .x26 = s.getReg .x25 := by rw [← hu]; rfl
    refine ⟨e24.trans ?_, e25.trans (hs.1.trans ?_), e26.trans (hs.2.1.trans ?_)⟩ <;>
      interval_cases j <;> decide
  obtain ⟨v, m, sv, hm, vp, vk, vH, vR, vr, vf⟩ :=
    rec_loop hc hb hr hj 539 (by decide) 0 u (by decide) up (k.keep ur) uA
      ((ur _ (by decide)).trans (by rw [h31]; congr 1))
      ((ur _ (by decide)).trans h8) u23 (fun i hi => (um _).trans (hH i hi))
      (fun m hm => by
        have e := hR m (by unfold Dn at hm ⊢; omega)
        exact ⟨(um _).trans e.1, (um _).trans e.2.1, (um _).trans e.2.2.1, (um _).trans e.2.2.2⟩)
  have uv : RegsPreserved laneClob s v := ur.trans vr (by decide) (by decide)
  have r2 := symRun_reloc laneTailBlock rfl (hc.blkP2 53 5 (by decide) (by decide)) v vp trivial
  generalize ht : laneTailBlock.res.st.toState v
    (laneTailBlock.res.pc.eval v + (genPC + w (4 * 53) - 0x1000#64)) = t at r2
  have r2' : Steps im v 5 5 t := r2
  have tr : RegsPreserved [.x8, .x19, .x20, .x31] v t := ht ▸ SymState.regsPreserved rfl v _
  have v19 : v.getReg .x19 = w (3 - j) := (vr _ (by decide)).trans ((ur _ (by decide)).trans h19)
  have v20 : v.getReg .x20 = w (b + 22872 + 32 * j) := (vr _ (by decide)).trans ((ur _ (by decide)).trans h20)
  have v8 : v.getReg .x8 = w (b + 22872 + 1376 * j) := (vr _ (by decide)).trans ((ur _ (by decide)).trans h8)
  have t19 : t.getReg .x19 = w (3 - (j + 1)) := by
    rw [← ht, show 3 - (j + 1) = 3 - j - 1 by omega, ← dec_ne (3 - j) (by omega) (by omega), ← v19]; rfl
  have t20 : t.getReg .x20 = w (b + 22872 + 32 * (j + 1)) := by
    rw [← ht, show b + 22872 + 32 * (j + 1) = b + 22872 + 32 * j + 32 by omega, ← w_add (b + 22872 + 32 * j) 32, ← v20]; rfl
  have t31 : t.getReg .x31 = w (b + 22872 + 32 * (j + 1)) := by
    rw [← ht, show b + 22872 + 32 * (j + 1) = b + 22872 + 32 * j + 32 by omega, ← w_add (b + 22872 + 32 * j) 32, ← v20]; rfl
  have t8 : t.getReg .x8 = w (b + 22872 + 1376 * (j + 1)) := by
    rw [← ht, show b + 22872 + 1376 * (j + 1) = b + 22872 + 1376 * j + 1376 by omega, ← w_add (b + 22872 + 1376 * j) 1376, ← v8]; rfl
  have tp : t.pc = (if CmpOp.eval .ne (t.getReg .x19) 0#64 then 4044#64 else 4116#64) +
      (genPC + w 212 - 0x1000#64) := by rw [← ht]; rfl
  rw [t19] at tp
  have tm : ∀ q, t.getMem q = v.getMem q := fun q => by rw [← ht, SymState.memEq_of_nil rfl v _ q]
  have all : RegsPreserved laneClob s t := uv.trans tr (fun _ h => h) (by decide)
  refine ⟨t, 7 + m + 5, (r1'.trans (sv.trans r2')).of_eq (by omega) (by omega), by omega, ?_,
    k.keep all, t31, t20, t8, t19, ?_, fun i hi => (tm _).trans (vH i hi),
    fun m hm => ?_, all, fun q hq => (tm q).trans ((vf q hq).trans (um q))⟩
  · rw [tp]
    by_cases h0 : j = 2
    · subst h0; exact bv_reloc_off genPC (w 212) 4116#64 _ rfl
    · have ne : CmpOp.eval .ne (w (3 - (j + 1))) 0#64 = true := by
        simp only [CmpOp.eval, bne_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat h
        rw [tn_w (by omega)] at this
        have h3 : 3 - (j + 1) = 0 := this
        omega
      rw [if_neg h0, if_pos ne]; exact bv_reloc_off genPC (w 212) 4044#64 _ rfl
  · exact ⟨(tr _ (by decide)).trans ((vr _ (by decide)).trans useed.1),
      (tr _ (by decide)).trans ((vr _ (by decide)).trans useed.2.1),
      (tr _ (by decide)).trans ((vr _ (by decide)).trans useed.2.2)⟩
  · have e := vR m (by unfold Dn at hm ⊢; omega)
    exact ⟨(tm _).trans e.1, (tm _).trans e.2.1, (tm _).trans e.2.2.1, (tm _).trans e.2.2.2⟩
theorem lane_loop (hc : SplitAt im genPC postPC jw) {b : Nat} (hb : b % 8 = 0)
    (hr : b + 74624 ≤ 2 ^ 24) :
    ∀ c, 1 ≤ c → ∀ j (s : MachineState), j + c = 3 →
    s.pc = genPC + w 160 → Consts s →
    s.getReg .x31 = w (b + 22872 + 32 * j) → s.getReg .x20 = w (b + 22872 + 32 * j) →
    s.getReg .x8 = w (b + 22872 + 1376 * j) → s.getReg .x19 = w (3 - j) →
    Seeds s j → HdrAt s b → RecsAt s b (Dn j 0) →
    ∃ t m, Steps im s m m t ∧ m ≤ c * (12 + 7407 * 539) ∧ t.pc = genPC + w 232 ∧ HdrAt t b ∧
      RecsAt t b (Dn 3 0) ∧ RegsPreserved laneClob s t ∧ MemEqOutside [(b, b + 74616)] s t := by
  intro c
  induction c with
  | zero => intro h; omega
  | succ c ih =>
    intro _ j s hjc hp k h31 h20 h8 h19 hs hH hR
    obtain ⟨t, m, st, hm, tp, tk, t31, t20, t8, t19, ts, tH, tR, tr, tf⟩ :=
      lane_step hc hb hr (by omega) s hp k h31 h20 h8 h19 hs hH hR
    by_cases h0 : c = 0
    · subst h0
      have hj : j = 2 := by omega
      subst hj
      rw [if_pos rfl] at tp
      exact ⟨t, m, st, by omega, tp, tH, tR, tr, tf⟩
    · rw [if_neg (by omega)] at tp
      obtain ⟨u, m2, su, hm2, up, uH, uR, ur, uf⟩ :=
        ih (by omega) (j + 1) t (by omega) tp tk t31 t20 t8 t19 ts tH tR
      exact ⟨u, m + m2, st.trans su, by rw [Nat.succ_mul]; omega, up, uH, uR,
        tr.trans ur (fun _ h => h) (fun _ h => h), tf.trans uf⟩
def wb (n : Nat) : List Byte := (List.range 8).map fun i => BitVec.ofNat 8 (n / 2 ^ (8 * i))
def recW (x : Nat) : List Nat :=
  let (a, b, c) := TreeField.radixWords x
  [a, b, c, x * 2 ^ 64 / TreeField.modulus]
def twistW (i : Nat) : Nat := 2 ^ i % TreeField.modulus
def twiddleW (k : Nat) : Nat :=
  let j := (k + 3) % 3
  let i := (k + 3 - 43 * j) / 3
  (Ntt.root1024 ^ i % TreeField.modulus) * TreeField.radix ^ j % TreeField.modulus
def tableW (n : Nat) (f : Nat → Nat) : List Byte :=
  (List.range n).flatMap fun i => (recW (f i)).flatMap wb
theorem data_eq : Ntt.data =
    Ntt.headerWords.flatMap wb ++ tableW 713 twistW ++ tableW 1617 twiddleW := rfl
def allW : List Nat :=
  Ntt.headerWords ++ (List.range 713).flatMap (fun i => recW (twistW i)) ++
    (List.range 1617).flatMap (fun k => recW (twiddleW k))
theorem data_words : Ntt.data = allW.flatMap wb := by
  rw [data_eq, allW, tableW, tableW, List.flatMap_append, List.flatMap_append, List.flatMap_assoc,
    List.flatMap_assoc]
theorem wb_length (n : Nat) : (wb n).length = 8 := by simp [wb]
theorem flat_word : ∀ (ws : List Nat) (i x : Nat), ws[i]? = some x →
    ((ws.flatMap wb).drop (8 * i)).take 8 = wb x
  | [], i, x, h => by simp at h
  | a :: ws, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length (by rw [wb_length]),
      ← wb_length a, List.take_length]
  | a :: ws, i + 1, x, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.flatMap_cons, show 8 * (i + 1) = (wb a).length + 8 * i by rw [wb_length]; ring,
      ← List.drop_drop, List.drop_left]
    exact flat_word ws i x h
theorem wb_read (n : Nat) : bytesToWordLE (wb n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have j : i / 8 < 8 := by omega
  have h := congrArg (fun w : Byte => w.getLsbD (i % 8))
    (extractByte_bytesToWordLE (wb n) (i / 8) j)
  rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at h
  rw [h, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  rw [wb, List.getElem?_eq_getElem (by simpa using j), Option.getD_some,
    List.getElem_map, List.getElem_range, BitVec.getLsbD_ofNat, decide_eq_true (by omega),
    Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  congr 1
  omega
theorem chunk (g : Nat → List Nat) (hg : ∀ m, (g m).length = 4) :
    ∀ n m r, m < n → r < 4 → ((List.range n).flatMap g)[4 * m + r]? = (g m)[r]? := by
  have len : ∀ n, ((List.range n).flatMap g).length = 4 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hg]; ring
  intro n
  induction n with
  | zero => intro m r h; omega
  | succ n ih =>
    intro m r hm hr
    rw [List.range_succ, List.flatMap_append]
    by_cases h : m < n
    · rw [List.getElem?_append_left (by rw [len]; omega)]; exact ih m r h hr
    · have : m = n := by omega
      subst this
      rw [List.getElem?_append_right (by rw [len]; omega), len]
      simp [show 4 * m + r - 4 * m = r by omega]
theorem twiddleW_eq (k : Nat) : twiddleW k = twiddleV k := rfl
theorem RecAt.word {s : MachineState} {p x : Nat} (h : RecAt s p x) (r : Nat) (hr : r < 4) :
    ∃ y, (recW x)[r]? = some y ∧ s.getMem (w (p + 8 * r)) = w y := by
  interval_cases r
  · exact ⟨_, rfl, by rw [Nat.mul_zero, Nat.add_zero]; exact h.1⟩
  · exact ⟨_, rfl, h.2.1⟩
  · exact ⟨_, rfl, h.2.2.1⟩
  · exact ⟨_, rfl, h.2.2.2⟩
theorem data_at {t : MachineState} {b : Nat} (hH : HdrAt t b) (hR : RecsAt t b (Dn 3 0)) :
    Survive.DataAt Ntt.data b t := by
  intro i hi
  rw [Ntt.data_length] at hi
  have hlen : Ntt.headerWords.length = 7 := rfl
  have l1 : ((List.range 713).flatMap (fun i => recW (twistW i))).length = 2852 := by
    have := chunk (fun i => recW (twistW i)) (fun _ => rfl)
    simp [List.length_flatMap, recW]
  suffices ∃ y, allW[i]? = some y ∧ t.getMem (w (b + 8 * i)) = w y by
    obtain ⟨y, hy, hm⟩ := this
    rw [hm, data_words, flat_word allW i y hy, wb_read]
  by_cases h7 : i < 7
  · refine ⟨hdr i, ?_, hH i h7⟩
    rw [allW, List.append_assoc, List.getElem?_append_left (by rw [hlen]; exact h7)]
    interval_cases i <;> rfl
  by_cases h2 : i < 2859
  · obtain ⟨y, hy, hm⟩ := (hR ((i - 7) / 4) (by unfold Dn; omega)).word ((i - 7) % 4) (by omega)
    refine ⟨y, ?_, ?_⟩
    · rw [allW, List.getElem?_append_left (by rw [List.length_append, hlen, l1]; omega),
        List.getElem?_append_right (by rw [hlen]; omega), hlen,
        show i - 7 = 4 * ((i - 7) / 4) + (i - 7) % 4 by omega,
        chunk _ (fun _ => rfl) 713 _ _ (by omega) (by omega), ← hy]
      unfold recVal; rw [if_pos (by omega)]; rfl
    · rw [← hm]; congr 2; omega
  · obtain ⟨y, hy, hm⟩ := (hR (713 + (i - 2859) / 4) (by unfold Dn; omega)).word ((i - 2859) % 4)
      (by omega)
    refine ⟨y, ?_, ?_⟩
    · rw [allW, List.getElem?_append_right (by rw [List.length_append, hlen, l1]; omega),
        List.length_append, hlen, l1, show i - (7 + 2852) = 4 * ((i - 2859) / 4) + (i - 2859) % 4 by omega,
        chunk _ (fun _ => rfl) 1617 _ _ (by omega) (by omega), ← hy]
      unfold recVal; rw [if_neg (by omega), show 713 + (i - 2859) / 4 - 713 = (i - 2859) / 4 by omega,
        twiddleW_eq]
    · rw [show b + 8 * i = b + 56 + 32 * (713 + (i - 2859) / 4) + 8 * ((i - 2859) % 4) by omega]
      exact hm
shrincs_block twSetBlock := symRun {} ((genPre.drop 34).take 6) 0x1000#64 6
def genSteps : Nat := 13300000
theorem gen_run_split {im : Image} {genPC postPC exitPC : Word} {jw : BitVec 32} {d : BitVec 21}
    (hc : SplitAt im genPC postPC jw)
    (hj : decodeInstruction jw = some (.base (.JAL .x0 d)))
    (ht : genPC + 232#64 + signExtend21 d = exitPC)
    (b : Nat) (hb : b % 8 = 0) (hr : b + 74624 ≤ MEMORY_BYTES)
    (s : MachineState) (hp : s.pc = genPC) (sp : s.getReg .x2 = BitVec.ofNat 64 (b + 74624)) :
    ∃ t k, Steps im s k (k + 3) t ∧ k ≤ genSteps ∧
      t.pc = exitPC ∧ t.getReg .x2 = BitVec.ofNat 64 b ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x18 = s.getReg .x18 ∧
      Survive.DataAt Ntt.data b t ∧ MemEqOutside [(b, b + 74616)] s t := by
  unfold MEMORY_BYTES at hr
  obtain ⟨s1, r1, p1, x2a, x31a, A1, x23a, k1, rr1, hH1, f1⟩ := head_run hc hb hr s hp sp
  obtain ⟨s2, n2, r2, hn2, p2, x31b, k2, hH2, hR2, rr2, f2⟩ :=
    tw_loop hc hb hr 713 (by decide) 0 s1 (by decide) p1 k1 (by simpa using A1) (by simpa using x31a)
      x23a hH1 (fun m hm => absurd hm (by omega))
  have r3 := symRun_reloc twSetBlock rfl (hc.blkP1 34 6 (by decide) (by decide)) s2 p2 trivial
  generalize h3 : twSetBlock.res.st.toState s2
    (twSetBlock.res.pc.eval s2 + (genPC + w (4 * 34) - 0x1000#64)) = s3 at r3
  have r3' : Steps im s2 6 6 s3 := r3
  have p3 : s3.pc = genPC + w 160 := by rw [← h3]; exact bv_reloc_off genPC (w 136) 4120#64 _ rfl
  have rr3 : RegsPreserved [.x8, .x19, .x20, .x24, .x25, .x26] s2 s3 := h3 ▸ SymState.regsPreserved rfl s2 _
  have m3 : ∀ q, s3.getMem q = s2.getMem q := h3 ▸ SymState.memEq_of_nil rfl s2 _
  have x31s2 : s2.getReg .x31 = w (b + 22872 + 32 * 0) := by rw [x31b]
  have x31c : s3.getReg .x31 = w (b + 22872 + 32 * 0) := by rw [rr3 _ (by decide), x31s2]
  obtain ⟨s4, n4, r4, hn4, p4, hH4, hR4, rr4, f4⟩ :=
    lane_loop hc hb hr 3 (by decide) 0 s3 (by decide) p3 (k2.keep rr3) x31c
      (by rw [← h3]; exact x31s2)
      (by rw [← h3]; exact (show s2.getReg .x31 = _ from by rw [x31b]))
      (by rw [← h3]; rfl) (by refine ⟨?_, ?_, ?_⟩ <;> (rw [← h3]; rfl))
      (fun i hi => (m3 _).trans (hH2 i hi))
      (fun m hm => by
        have e := hR2 m (by unfold Dn at hm; omega)
        exact ⟨(m3 _).trans e.1, (m3 _).trans e.2.1, (m3 _).trans e.2.2.1, (m3 _).trans e.2.2.2⟩)
  have r5 := jal_step hc.jwAt hj s4 p4
  refine ⟨_, 30 + n2 + 6 + n4 + 1, (r1.trans (r2.trans (r3'.trans (r4.trans r5)))).of_eq
    (by omega) (by omega), by unfold genSteps; omega, ?_, ?_, ?_, ?_, data_at hH4 hR4, ?_⟩
  · show genPC + w 232 + signExtend21 d = _
    exact ht
  · show (s4.setReg .x0 _).getReg .x2 = _
    rw [show (s4.setReg .x0 (genPC + w 232 + 4#64)) = s4 from rfl, rr4 _ (by decide), rr3 _ (by decide),
      rr2 _ (by decide), x2a]
  · show (s4.setReg .x0 _).getReg .x3 = _
    rw [show (s4.setReg .x0 (genPC + w 232 + 4#64)) = s4 from rfl, rr4 _ (by decide), rr3 _ (by decide),
      rr2 _ (by decide), rr1 _ (by decide)]
  · show (s4.setReg .x0 _).getReg .x18 = _
    rw [show (s4.setReg .x0 (genPC + w 232 + 4#64)) = s4 from rfl, rr4 _ (by decide), rr3 _ (by decide),
      rr2 _ (by decide), rr1 _ (by decide)]
  · intro q hq
    show (s4.setReg .x0 _).getMem q = _
    rw [show (s4.setReg .x0 (genPC + w 232 + 4#64)) = s4 from rfl, f4 q hq, m3, f2 q hq]
    have := hq _ (List.mem_singleton_self _)
    exact f1 q (by simp only at this; omega)
theorem gen_run {im : Image} {genPC : Word} {jw : BitVec 32} {d : BitVec 21}
    (hc : CodeAt im genPC (genCode jw))
    (hj : decodeInstruction jw = some (.base (.JAL .x0 d)))
    (ht : genPC + 232#64 + signExtend21 d = 0x13dc#64)
    (b : Nat) (hb : b % 8 = 0) (hr : b + 74624 ≤ MEMORY_BYTES)
    (s : MachineState) (hp : s.pc = genPC) (sp : s.getReg .x2 = BitVec.ofNat 64 (b + 74624)) :
    ∃ t k, Steps im s k (k + 3) t ∧ k ≤ genSteps ∧
      t.pc = 0x13dc#64 ∧ t.getReg .x2 = BitVec.ofNat 64 b ∧
      t.getReg .x3 = s.getReg .x3 ∧ t.getReg .x18 = s.getReg .x18 ∧
      Survive.DataAt Ntt.data b t ∧ MemEqOutside [(b, b + 74616)] s t :=
  gen_run_split (SplitAt.of_contiguous hc) hj ht b hb hr s hp sp
end Machine
end ShrincsGolfCandidate.S2769.Machine.NttGen
