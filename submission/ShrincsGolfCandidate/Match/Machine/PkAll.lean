import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-!
# Public-key root chain, residue packing, and top-slot join (`PkMath + PkWords + PkCalls + PkJoin` merged)

Preserves `PC_kg_root`, `codeAt_kg_root`, `KeygenTopP.read_pk`, and `Pk.run` for `KeygenTopOk.lean`,
and proves `Pk.runV` (compact 69w `CODE_pk_chainV`) and `Pk.vf_sib_ht_top_spec` (28w `CODE_vf_join_top`)
for `verifyImage`.
-/

section PkMathSec

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf

/-- Add the two halves, multiply by five, fold the carry, and subtract at most once. -/
def rootFold (n : Nat) : Nat :=
  let z := 5 * (n % 2^128 + n / 2^128)
  let t := z % 2^128 + z / 2^128
  if t < 2^128 - 1 then t else t - (2^128 - 1)

theorem rootFold_eq (n : Nat) (hn : n < 2^256) : rootFold n = 5 * (n % PK_MOD) := by
  let z := 5 * (n % 2^128 + n / 2^128)
  let t := z % 2^128 + z / 2^128
  have ht : t < 2 * (2^128 - 1) := by dsimp [t, z]; omega
  have he : t + (2^128 - 1) * (z / 2^128 + 5 * (n / 2^128)) = 5 * n := by
    dsimp [t, z]; omega
  have hm := congrArg (· % (2^128 - 1)) he
  rw [Nat.add_mul_mod_self_left, show 2^128 - 1 = 5 * PK_MOD from pk_r_mul_mod.symm,
    Nat.mul_mod_mul_left] at hm
  change (if t < 2^128 - 1 then t else t - (2^128 - 1)) = _
  rw [← hm, show 5 * PK_MOD = 2^128 - 1 from pk_r_mul_mod]
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The factor on the upper limb is the residue of 2^45 modulo five. -/
def nodeResidue (n : Nat) : Nat :=
  (n % 2^64 / 2^19 + 2 * (n / 2^64 % 5)) % 5

theorem nodeResidue_eq (n : Nat) : nodeResidue n = n / 2^19 % 5 := by
  unfold nodeResidue
  have he : n / 2^19 = n % 2^64 / 2^19 + 2^45 * (n / 2^64) := by omega
  conv_rhs => rw [he, Nat.add_mod, Nat.mul_mod, show 2^45 % 5 = 2 by decide, ← Nat.add_mod]

theorem rootPack_words (p : Node × Node) (ans : BitVec 256) :
    (pkRootOf p ans).toNat =
      (nodeResidue p.1.toNat + nodeResidue p.2.toNat) % 5 + rootFold ans.toNat := by
  rw [pkRootOf, pkPack_toNat, Nat.mod_eq_of_lt (pkSumOf_lt ..),
    Nat.mod_eq_of_lt (pkHashOf_lt _), rootFold_eq _ ans.isLt, nodeResidue_eq, nodeResidue_eq]
  unfold pkSumOf pkHashOf
  rw [Nat.add_mod (p.1.toNat / 2 ^ mBit 3 1)]
  rfl

theorem strip_divmod (n : Nat) :
    n / (5 * HMSG_T) = n / 5 / HMSG_T ∧ n % (5 * HMSG_T) / 5 = n / 5 % HMSG_T := by
  unfold HMSG_T
  omega

open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxRecDepth 16000

abbrev PC_kg_root : BitVec 64 := 0x104c#64
theorem codeAt_kg_root : CodeAt keygenImage PC_kg_root CODE_pk_chain := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (keygenImage.code.drop 19).take 82 = CODE_pk_chain := by decide +kernel
  exact h ▸ List.take_prefix 82 (keygenImage.code.drop 19)

open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

namespace KeygenTopP
theorem read_pk (t : MachineState) (pk : PublicKey) (h0 : t.getMem 32#64 = pk.extractLsb' 0 64) (h1 : t.getMem 40#64 = pk.extractLsb' 64 64) :
    readBuffer t 32 16 = pk := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = pk.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

end KeygenTopP

end ShrincsGolfCandidate.S2769.Machine

end PkMathSec

section PkWordsSec

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

theorem noHigh {x : Node} (hx : nodeHiBit x = 0) : x.toNat < 2 ^ 128 := by
  simp only [nodeHiBit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    decide_eq_true_eq] at hx
  have := x.isLt
  split_ifs at hx <;> omega

theorem limb1 (x : Node) (hx : nodeHiBit x = 0) :
    (nodeLo1 x).toNat = x.toNat / 2^64 := by
  have := noHigh hx
  rw [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]

def rem5 (x : Word) := rv64_remu x 5#64
theorem rem5_nat (x : Word) : (rem5 x).toNat = x.toNat % 5 :=
  rv64_remu_toNat x 5#64 (by decide)

theorem residue_sum (a b : Node) (ha : nodeHiBit a = 0) (hb : nodeHiBit b = 0) :
    rem5 (((nodeLo0 a >>> 19) + (nodeLo0 b >>> 19)) +
      ((rem5 (nodeLo1 a) + rem5 (nodeLo1 b)) <<< 1)) =
      BitVec.ofNat 64 (pkSumOf a b) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt ((pkSumOf_lt a b).trans (by decide))]
  change _ = (a.toNat / 2^19 + b.toNat / 2^19) % 5
  conv_rhs => rw [Nat.add_mod, ← nodeResidue_eq, ← nodeResidue_eq]
  simp only [rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 a ha, limb1 b hb,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  conv_rhs => rw [← Nat.add_mod]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ + _ / 2^19) (by omega),
    Nat.mod_eq_of_lt (a := _ % 5 + _ % 5) (by omega),
    Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

def curRem (x : Node) : Word :=
  rem5 ((nodeLo0 x >>> 19) + (rem5 (nodeLo1 x) <<< 1))

theorem curRem_nat (x : Node) (hx : nodeHiBit x = 0) :
    (curRem x).toNat = x.toNat / 2^19 % 5 := by
  rw [← nodeResidue_eq]
  simp only [curRem, rem5_nat, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, limb1 x hx,
    nodeLo0, BitVec.extractLsb'_toNat, pow_zero, Nat.div_one, nodeResidue]
  congr 1
  rw [Nat.mod_eq_of_lt (a := _ * 2^1) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem missing (a b : Word) (x : Node) (hx : nodeHiBit x = 0) :
    (rem5 (rem5 a + rem5 b + 5#64 - curRem x) <<< 19) =
      BitVec.ofNat 64 ((((a.toNat % 5 + b.toNat % 5) % 5 % 5 + 5 -
        x.toNat / 2^19 % 5) % 5) * 2^19) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, rem5_nat, BitVec.toNat_sub,
    BitVec.toNat_add, BitVec.toNat_ofNat, curRem_nat x hx]
  omega

def carry (x y : Word) : Word := if (x + y).ult y then 1 else 0

theorem join_limbs (u r : Nat) (hu : u < 27 * 2^101) (hr : r < 5) (x : Node) :
    let a := BitVec.ofNat 64 (u * 2^19)
    let b := BitVec.ofNat 64 (u * 2^19 / 2^64)
    let c := BitVec.ofNat 64 (r * 2^19)
    let y := joined ((u * 5 + r) * 2^19) 19 x
    ((a * 5#64 + c) ||| ((nodeLo0 x <<< 45) >>> 45)) = nodeLo0 y ∧
    b * 5#64 + rv64_mulhu a 5#64 + carry (a * 5#64) c = nodeLo1 y ∧ nodeHiBit y = 0 := by
  intro a b c y
  have hm := u128_mul_add_merkle (rem := u * 2^19) (T := 5) (carry := r * 2^19)
    (by decide) (by omega) (by omega)
  have he : BitVec.ofNat 64 (u * 2^19 % 2^64) = a :=
    BitVec.eq_of_toNat_eq (by simp [a])
  have eq : u * 2^19 * 5 + r * 2^19 = (u * 5 + r) * 2^19 := by omega
  have h0 := hm.1
  have h1 := hm.2.1
  rw [he, eq] at h0 h1
  have mask : ((nodeLo0 x <<< 45) >>> 45) = BitVec.ofNat 64 (2^19 - 1) &&& nodeLo0 x := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide), BitVec.and_comm, bv_and_mask_toNat _ _ (by decide)]
  have hn := join_words (v := (u * 5 + r) * 2^19) (b := 19) (by decide) (by omega) (by omega) x
  refine ⟨?_, ?_, hn.2.2⟩
  · rw [mask, ← hn.1]
    exact congrArg (· ||| _) (h0.trans (BitVec.eq_of_toNat_eq (by simp)))
  · rw [← hn.2.1, BitVec.add_comm (b * 5#64)]
    exact h1

theorem carry_eq (a b : Word) :
    (a+b).toNat + 2^64 * (carry a b).toNat = a.toNat + b.toNat ∧ (carry a b).toNat ≤ 1 := by
  simp only [carry, bv_ult_eq, decide_eq_true_eq, BitVec.toNat_add]
  have := a.isLt
  have := b.isLt
  split_ifs <;> simp only [BitVec.reduceToNat] <;> omega

theorem sum_halves (z : BitVec 256) :
    let a := z.extractLsb' 0 64
    let b := z.extractLsb' 64 64
    let c := z.extractLsb' 128 64
    let d := z.extractLsb' 192 64
    let l := a + c
    let h := b + d + carry a c
    let k := carry b d + carry (b+d) (carry a c)
    l.toNat + 2^64 * h.toNat + 2^128 * k.toNat = z.toNat % 2^128 + z.toNat / 2^128 := by
  intro a b c d l h k
  have splitZ : a.toNat + 2^64*b.toNat + (c.toNat + 2^64*d.toNat) =
      z.toNat % 2^128 + z.toNat / 2^128 := by
    have := z.isLt
    simp only [a,b,c,d,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
    omega
  have A := carry_eq a c
  have B := carry_eq b d
  have C := carry_eq (b+d) (carry a c)
  dsimp only [l,h,k]
  rw [BitVec.toNat_add (carry b d), Nat.mod_eq_of_lt (by omega)]
  omega

theorem mul5_eq (a : Word) :
    (a*5#64).toNat + 2^64*(rv64_mulhu a 5#64).toNat = a.toNat * 5 ∧
    (rv64_mulhu a 5#64).toNat ≤ 4 := by
  rw [BitVec.toNat_mul, rv64_mulhu_toNat]
  have := a.isLt
  simp only [BitVec.reduceToNat]
  omega

theorem mul_halves (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 2 * 2^128) :
    let l := a * 5#64
    let h := b * 5#64 + rv64_mulhu a 5#64
    let t := k * 5#64 + rv64_mulhu b 5#64 + carry (b*5#64) (rv64_mulhu a 5#64)
    l.toNat + 2^64*h.toNat + 2^128*t.toNat = 5*n := by
  intro l h t
  have A := mul5_eq a
  have B := mul5_eq b
  have C := carry_eq (b*5#64) (rv64_mulhu a 5#64)
  dsimp only [l,h,t]
  have K : (k*5#64).toNat = k.toNat * 5 := by
    rw [BitVec.toNat_mul, show (5#64).toNat = 5 by rfl, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add (_ + rv64_mulhu b 5#64), BitVec.toNat_add (k*5#64), K,
    Nat.mod_eq_of_lt (a := k.toNat * 5 + _) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem end_carry (a b k : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) :
    let l := a + k + carry b (carry a k)
    let h := b + carry a k
    let t := n % 2^128 + n / 2^128
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro l h t
  have A := carry_eq a k
  have B := carry_eq b (carry a k)
  have := a.isLt
  have := b.isLt
  have hL := (a+k).isLt
  have hH := (b+carry a k).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + k.toNat := by
    dsimp [t]
    have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (carry b (carry a k)).toNat := by omega
  dsimp only [l,h]
  rw [BitVec.toNat_add (a+k), Nat.mod_eq_of_lt (by omega)]
  omega

theorem test_max (a b : Word) :
    ((a &&& b) + 1#64 = 0#64) ↔ a.toNat + 2^64*b.toNat = 2^128-1 := by
  have e (x : Word) : x + 1#64 = 0#64 ↔ x = BitVec.allOnes 64 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_add, ← BitVec.toNat_inj (x := x)]
    have := x.isLt
    simp only [BitVec.toNat_allOnes, BitVec.reduceToNat]
    omega
  rw [e, BitVec.and_eq_allOnes_iff]
  have := a.isLt
  have := b.isLt
  simp only [← BitVec.toNat_inj, BitVec.toNat_allOnes]
  omega

theorem canonical (a b : Word) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then rootFold z.toNat = 0
    else a.toNat + 2^64*b.toNat = rootFold z.toNat := by
  simp only [test_max, rootFold] at *
  have := z.isLt
  split_ifs <;> omega

theorem pack_last (p : Node × Node) (z : BitVec 256) (a b : Word)
    (hab : a.toNat + 2^64*b.toNat = rootFold z.toNat) :
    let c := BitVec.ofNat 64 (pkSumOf p.1 p.2)
    a + c = (pkRootOf p z).extractLsb' 0 64 ∧
    b + carry a c = (pkRootOf p z).extractLsb' 64 64 := by
  intro c
  have hc : c.toNat = pkSumOf p.1 p.2 :=
    bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hp : (pkRootOf p z).toNat = c.toNat + rootFold z.toNat := by
    rw [hc, rootFold_eq _ z.isLt, pkRootOf, pkPack_toNat,
      Nat.mod_eq_of_lt (pkSumOf_lt ..), Nat.mod_eq_of_lt (pkHashOf_lt _)]
    rfl
  have C := carry_eq a c
  have := (a+c).isLt
  have := (pkRootOf p z).isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  · omega
  · rw [BitVec.toNat_add]; omega

end ShrincsGolfCandidate.S2769.Machine.Pk

end PkWordsSec

section PkPackAndCalls

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Scheme (hQuery order)
open HtVer (simPre simPure costMono costAdd costSteps)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

abbrev pc (base : Word) (i : Nat) := base + BitVec.ofNat 64 (4*i)
def part (i n : Nat) := (CODE_pk_chain.drop i).take n
def packCode : List (BitVec 32) := CODE_pk_chain.drop 47

variable {im : Image} {base : Word}

theorem straightPack {r : Result} {i n : Nat}
    (hc : CodeAt im base packCode)
    (hr : symRun ⟨true⟩ (part (47 + i) n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part (47 + i) n) = true) (hle : i + n ≤ 35)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4 * n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i + n))) := by
  have hsub : CodeAt im (pc base i) (part (47 + i) n) := by
    have h0 := CodeAt.sub hc i n (by show i + n ≤ packCode.length; rw [show packCode.length = 35 by decide]; omega)
    simpa [packCode, part, List.drop_drop] using h0
  have h := symRun_reloc hr hi hsub s hp ho
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem straight_safe {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chain)
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true) (hle : i+n ≤ 82)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligsSafe s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n))
    (hcs : symRunConstSafe ⟨true⟩ (part i n) 0x1000#64 60 SymState.init = true := by decide) :
    SafeSteps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) := by
  have h := symRun_safe_reloc hr hi (CodeAt.sub hc i n hle) s hp ho hcs
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem straight {r : Result} {i n : Nat}
    (hc : CodeAt im base CODE_pk_chain)
    (hr : symRun ⟨true⟩ (part i n) 0x1000#64 60 = some r)
    (hi : allPcIndep (part i n) = true) (hle : i+n ≤ 82)
    (s : MachineState) (hp : s.pc = pc base i) (ho : r.obligs s)
    (he : r.pc.eval s = 0x1000#64 + BitVec.ofNat 64 (4*n)) :
    Steps im s r.steps r.cycles (r.st.toState s (pc base (i+n))) := by
  have h := symRun_reloc hr hi (CodeAt.sub hc i n hle) s hp ho
  rw [he, bv_reloc_pc0] at h
  unfold pc at *
  rw [BitVec.add_assoc, bv_ofNat_add, ← Nat.mul_add] at h
  exact h

theorem outside {st : SymState} (s : MachineState) (p : Word)
    (h : ∀ kv ∈ st.mem, 4096 ≤ (kv.1.eval s).toNat ∧ (kv.1.eval s).toNat < 4192) :
    MemEqOutside hashBufRange s (st.toState s p) := by
  refine SymState.memEqOutside s p fun kv hm a ha e => ?_
  have h1 := ha (4096,4192) (by simp [hashBufRange])
  have h2 := h kv hm
  rw [e] at h1
  omega

shrincs_block p47 := symRun ⟨true⟩ (part 47 11) 0x1000#64 60
shrincs_block p58 := symRun ⟨true⟩ (part 58 9) 0x1000#64 60
shrincs_block p67 := symRun ⟨true⟩ (part 67 5) 0x1000#64 60
shrincs_block p72 := symRun ⟨true⟩ (part 72 3) 0x1000#64 60
shrincs_block p75 := symRun ⟨true⟩ (part 75 2) 0x1000#64 60
shrincs_block p77 := symRun ⟨true⟩ (part 77 5) 0x1000#64 60

abbrev regs : List Reg := [.x6,.x7,.x13,.x14,.x15,.x16,.x17]
abbrev triple (s : MachineState) : Nat :=
  (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat + 2^128*(s.getReg .x15).toNat
abbrev pair (s : MachineState) : Nat := (s.getReg .x13).toNat + 2^64*(s.getReg .x14).toNat

/-- Relocatable 35-word fold+pack tail shared by both `keygenImage` and `verifyImage`. -/
theorem fold_run_tail (hc : CodeAt im base packCode) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 0) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 30 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straightPack hc p47 rfl (by decide) s hp (by
    simp only [Result.obligs, p47.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide) rfl
  let u := p47.res.st.toState s (pc base 11)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : Steps im s 11 11 u := st
  have pu : u.pc = pc base 11 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, p47.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0,e1,e2,e3]
    exact sum_halves z
  clear_value u
  have uv := straightPack (i := 11) hc p58 rfl (by decide) u pu trivial rfl
  let v := p58.res.st.toState u (pc base 20)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : Steps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 20 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, p58.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straightPack (i := 20) hc p67 rfl (by decide) v pv trivial rfl
  let w := p67.res.st.toState v (pc base 25)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : Steps im s 25 40 w := sv.trans vw
  have pw : w.pc = pc base 25 := rfl
  have hw := canonical (w.getReg .x13) (w.getReg .x14) z (by
    simp only [w, SymState.toState_getReg, p67.res, RegFile.get, E.eval, BinOp.eval]
    exact end_carry _ _ _ _ hv (by omega))
  clear_value w
  have hsub72 : CodeAt im (pc base 25) (part 72 3) := by
    have h0 := CodeAt.sub hc 25 3 (by decide)
    simpa [packCode, part, List.drop_drop] using h0
  have wx := symRun_reloc p72 (by rfl) hsub72 w pw trivial
  generalize hx : p72.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 28 else pc base 30 := by
    rw [← hx]
    simp only [SymState.toState_pc, p72.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straightPack (i := 28) hc p75 rfl (by decide) x px trivial rfl
    exact ⟨_,30,le_rfl,(sw.trans wx).trans xy,rfl,hw.symm,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · exact ⟨x,28,by decide,sw.trans wx,px, by rw [← hx]; exact hw,rx,mx⟩

theorem pack_run_tail (hc : CodeAt im base packCode) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ Steps im s n (n+15) t ∧ t.pc = pc base 35 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t := by
  obtain ⟨u,n,hn,su,pu,hu,ru,mu⟩ := fold_run_tail hc s z hp h12 h21 ho
  have u12 := (ru .x12 (by decide)).trans h12
  have u20 := (ru .x20 (by decide)).trans h20
  have uv := straightPack hc p77 rfl (by decide) u pu (by
    simp only [Result.obligs, p77.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u12]; decide) rfl
  have h := pack_last p z _ _ hu
  refine ⟨_,n+5,by omega, Steps.of_eq (su.trans uv) rfl (by simp only [p77.res]),rfl,u12,?_,
    ru.trans (SymState.regsPreserved (clob := regs) rfl u _) (by decide) (by decide), ?_⟩
  · unfold PackedAt
    simp only [SymState.toState_getMem, p77.res, memEval, Addr.eval, E.eval, BinOp.eval,
      u12, u20, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    exact h
  · intro a ha
    have hv := outside (st := p77.res.st) u (pc base 35) (by
      simp only [p77.res, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Addr.eval, E.eval, u12]; decide)
    exact (hv a ha).trans (mu a)

def header (j : Nat) := packHdr0 TAG_CIRCUIT (KIND_H_HT + KIND_REP) 3 0 8 j 0

structure Context (s : MachineState) (p : Node × Node) (j : Nat) : Prop where
  x5 : s.getReg .x5 = 0#64
  x6 : s.getReg .x6 = header j
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  x21 : s.getReg .x21 = 5#64
  m8 : s.getMem 0x1008#64 = 0#64
  m48 : s.getMem 0x1030#64 = 0#64
  m56 : s.getMem 0x1038#64 = 0#64

structure Payload (s : MachineState) (j : Nat) (z : BitVec 256) : Prop where
  m0 : s.getMem 0x1000#64 = header j
  m16 : s.getMem 0x1010#64 = z.extractLsb' 0 64
  m24 : s.getMem 0x1018#64 = z.extractLsb' 64 64
  m32 : s.getMem 0x1020#64 = z.extractLsb' 128 64
  m40 : s.getMem 0x1028#64 = z.extractLsb' 192 64

def Frame (s t : MachineState) := RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t
theorem Frame.trans {s t u : MachineState} (h : Frame s t) (k : Frame t u) : Frame s u :=
  ⟨h.1.trans k.1 (fun _ x => x) (fun _ x => x), h.2.trans k.2⟩

theorem call (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk
    interval_cases k
    exacts [v.m0,h.m8,v.m16,v.m24,v.m32,v.m40,h.m48,h.m56]
  refine (SimRun.of_hash hf h.x5 hv he).conseq le_rfl ?_
  rintro t ans c ⟨rfl,rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;>
      simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans
  rw [h.x12] at hm
  refine ⟨rfl,⟨h.x5,h.x6,h.x10,h.x11,h.x12,h.x20,h.x21,(mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48,(mem _ (by decide)).trans h.m56⟩,?_,
    ⟨writeHash_regsPreserved _ _ _,fun a ha => mem a (by
      have := ha (4096,4192) (by simp [hashBufRange]); omega)⟩,?_,le_rfl⟩
  · intro i hi
    interval_cases i
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · exact le_rfl

shrincs_block p0 := symRun ⟨true⟩ (part 0 33) 0x1000#64 60
shrincs_block p34 := symRun ⟨true⟩ (part 34 12) 0x1000#64 60

theorem first (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have su := straight hc p0 rfl (by decide) s hp (by simp [Result.obligs,p0.res,Oblig.all]) rfl
  let u := p0.res.st.toState s (pc base 33)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p0.res,Addr.eval,E.eval])⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    simp only [u,SymState.toState_getReg,p0.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    exact residue_sum _ _ ha hb
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 33 0x00000073#32 rfl u rfl).trans decode_ecall
  refine simPre su (call u p 0 z hf hu v) ?_
  rintro t a c ⟨ht,htc,hto,ft,ct⟩
  exact ⟨ht.trans (by change pc base 33 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem second (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) := by
  have su := straight hc p34 rfl (by decide) s hp (by
    simp [Result.obligs,p34.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,h.x10,h.x12,ADDR_HBUF,ADDR_HOUT]
    <;> decide) rfl
  let u := p34.res.st.toState s (pc base 46)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p34.res,Addr.eval,E.eval,h.x10,ADDR_HBUF])⟩
  have hu : Context u p 1 := by
    refine ⟨h.x5,?_,h.x10,h.x11,h.x12,h.x20,h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,p34.res,RegFile.get,E.eval,BinOp.eval,h.x6]; rfl
    all_goals simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,h.x10,ADDR_HBUF,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : s.getMem 4160#64 = z.extractLsb' 0 64 := ho 0 (by decide)
    have b : s.getMem 4168#64 = z.extractLsb' 64 64 := ho 1 (by decide)
    have c : s.getMem 4176#64 = z.extractLsb' 128 64 := ho 2 (by decide)
    have d : s.getMem 4184#64 = z.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.x10,h.x12,h.x6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 46 0x00000073#32 rfl u rfl).trans decode_ecall
  refine simPre su (call u p 1 z hf hu v) ?_
  rintro t a c ⟨ht,htc,hto,ft,ct⟩
  exact ⟨ht.trans (by change pc base 46 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

def repeats (p : Node × Node) (a : BitVec 256) : OracleComp HashSpec PublicKey := do
  let b ← hQuery (wireHRep 3 0 0 8 0 a)
  let c ← hQuery (wireHRep 3 0 0 8 1 b)
  pure (pkRootOf p c)

/-- Keygen `CODE_pk_chain` (82 words, VM-safe). -/
theorem fold_run_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (z : BitVec 256)
    (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 30 ∧ SafeSteps im s n (n+15) t ∧ t.pc = pc base 77 ∧ pair t = rootFold z.toNat ∧
      RegsPreserved regs s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have idr : ∀ r ∈ regs, r ∈ regs := fun _ h => h
  have st := straight_safe hc p47 rfl (by decide) s hp (by
    simp only [Result.obligsSafe, p47.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h12]; decide) rfl
  let u := p47.res.st.toState s (pc base 58)
  have ru : RegsPreserved regs s u := SymState.regsPreserved rfl s _
  have mu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have su : SafeSteps im s 11 11 u := st
  have pu : u.pc = pc base 58 := rfl
  have hu : triple u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    simp only [triple, u, SymState.toState_getReg, p47.res, RegFile.get, E.eval, BinOp.eval,
      h12, BitVec.add_zero, e0,e1,e2,e3]
    exact sum_halves z
  clear_value u
  have uv := straight_safe hc p58 rfl (by decide) u pu trivial rfl
  let v := p58.res.st.toState u (pc base 67)
  have rv : RegsPreserved regs s v := ru.trans (SymState.regsPreserved (clob := regs) rfl u _) idr idr
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (mu a)
  have sv : SafeSteps im s 20 35 v := su.trans uv
  have pv : v.pc = pc base 67 := rfl
  have hn := z.isLt
  have hv : triple v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by
    have u21 := (ru .x21 (by decide)).trans h21
    simp only [triple, v, SymState.toState_getReg, p58.res, RegFile.get, E.eval, BinOp.eval, u21]
    exact mul_halves _ _ _ _ hu (by omega)
  clear_value v
  have vw := straight_safe hc p67 rfl (by decide) v pv trivial rfl
  let w := p67.res.st.toState v (pc base 72)
  have rw' : RegsPreserved regs s w := rv.trans (SymState.regsPreserved (clob := regs) rfl v _) idr idr
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl v _ a).trans (mv a)
  have sw : SafeSteps im s 25 40 w := sv.trans vw
  have pw : w.pc = pc base 72 := rfl
  have hw := canonical (w.getReg .x13) (w.getReg .x14) z (by
    simp only [w, SymState.toState_getReg, p67.res, RegFile.get, E.eval, BinOp.eval]
    exact end_carry _ _ _ _ hv (by omega))
  clear_value w
  have wx := symRun_safe_reloc p72 (by rfl) (CodeAt.sub hc 72 3 (by decide)) w pw trivial
  generalize hx : p72.res.st.toState w _ = x at wx
  have rx : RegsPreserved regs s x := by rw [← hx]; exact rw'.trans (SymState.regsPreserved (clob := regs) rfl w _) idr idr
  have mx : ∀ a, x.getMem a = s.getMem a := by rw [← hx]; exact fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x13 &&& w.getReg .x14) + 1#64 = 0#64 then pc base 75 else pc base 77 := by
    rw [← hx]
    simp only [SymState.toState_pc, p72.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact bv_reloc_off base _ _ _ rfl | contradiction
  split_ifs at px hw with he
  · have xy := straight_safe hc p75 rfl (by decide) x px trivial rfl
    exact ⟨_,30,le_rfl,(sw.trans wx).trans xy,rfl,hw.symm,
      rx.trans (SymState.regsPreserved (clob := regs) rfl x _) idr idr,
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · exact ⟨x,28,by decide,sw.trans wx,px, by rw [← hx]; exact hw,rx,mx⟩

theorem pack_run_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 47) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (h21 : s.getReg .x21 = 5#64) (ho : HoutAt s z) :
    ∃ t n, n ≤ 35 ∧ SafeSteps im s n (n+15) t ∧ t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧
      PackedAt t (pkRootOf p z) ∧ RegsPreserved allClob s t ∧ MemEqOutside hashBufRange s t := by
  obtain ⟨u,n,hn,su,pu,hu,ru,mu⟩ := fold_run_safe hc s z hp h12 h21 ho
  have u12 := (ru .x12 (by decide)).trans h12
  have u20 := (ru .x20 (by decide)).trans h20
  have uv := straight_safe hc p77 rfl (by decide) u pu (by
    simp only [Result.obligsSafe, p77.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, u12]; decide) rfl
  have h := pack_last p z _ _ hu
  refine ⟨_,n+5,by omega, SafeSteps.of_eq (su.trans uv) rfl (by simp only [p77.res]),rfl,u12,?_,
    ru.trans (SymState.regsPreserved (clob := regs) rfl u _) (by decide) (by decide), ?_⟩
  · unfold PackedAt
    simp only [SymState.toState_getMem, p77.res, memEval, Addr.eval, E.eval, BinOp.eval,
      u12, u20, ADDR_HOUT, BitVec.reduceAdd, BitVec.reduceEq, if_true, if_false]
    exact h
  · intro a ha
    have hv := outside (st := p77.res.st) u (pc base 82) (by
      simp only [p77.res, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Addr.eval, E.eval, u12]; decide)
    exact (hv a ha).trans (mu a)

theorem call_safe (s : MachineState) (p : Node × Node) (j : Nat) (z : BitVec 256)
    (hf : fetch im s = some (.base .ECALL)) (h : Context s p j) (v : Payload s j z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 j z)) 1 (fun t ans c =>
      t.pc = s.pc + 4#64 ∧ Context t p j ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 0 1) := by
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  have hsafe : SafeHash s := ⟨Or.inl (by rw [h.x10, h.x11]; decide), Or.inl (by rw [h.x12]; decide)⟩
  have he : hashInput s = wireHRep 3 0 0 8 j z := by
    unfold wireHRep wireRep
    apply hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide)
    intro k hk
    interval_cases k
    exacts [v.m0,h.m8,v.m16,v.m24,v.m32,v.m40,h.m48,h.m56]
  refine (SafeSimRun.of_hash hf h.x5 hv hsafe he).conseq le_rfl ?_
  rintro t ans c ⟨rfl,rfl⟩ _
  have mem (a : Word) (ha : a.toNat < 4160 ∨ 4192 ≤ a.toNat) :
      (writeHash s ans).getMem a = s.getMem a := by
    apply writeHash_getMem_ne <;> rw [h.x12] <;> intro e <;> rw [e] at ha <;>
      simp [ADDR_HOUT] at ha
  have hm := writeHash_getMem_words s ans
  rw [h.x12] at hm
  refine ⟨rfl,⟨h.x5,h.x6,h.x10,h.x11,h.x12,h.x20,h.x21,(mem _ (by decide)).trans h.m8,
    (mem _ (by decide)).trans h.m48,(mem _ (by decide)).trans h.m56⟩,?_,
    ⟨writeHash_regsPreserved _ _ _,fun a ha => mem a (by
      have := ha (4096,4192) (by simp [hashBufRange]); omega)⟩,?_,le_rfl⟩
  · intro i hi
    interval_cases i
    exacts [hm.1,hm.2.1,hm.2.2.1,hm.2.2.2]
  · exact le_rfl

theorem first_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 0) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 0 z)) 34 (fun t ans c =>
      t.pc = pc base 34 ∧ Context t p 0 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 42 1) := by
  have su := straight_safe hc p0 rfl (by decide) s hp (by simp [Result.obligsSafe,p0.res,Oblig.allSafe]) rfl
  let u := p0.res.st.toState s (pc base 33)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p0.res,Addr.eval,E.eval])⟩
  have hu : Context u p 0 := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    simp only [u,SymState.toState_getReg,p0.res,RegFile.get,E.eval,BinOp.eval,
      BitVec.reduceToNat,Nat.reduceMod,hi.1,hi.2.1,hi.2.2.1,hi.2.2.2]
    exact residue_sum _ _ ha hb
  have v : Payload u 0 z := ⟨rfl,ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),ho 3 (by decide)⟩
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 33 0x00000073#32 rfl u rfl).trans decode_ecall
  refine (SafeSimRun.steps_then su (call_safe u p 0 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht,htc,hto,ft,ct⟩, _, rfl⟩ _
  exact ⟨ht.trans (by change pc base 33 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem second_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (z : BitVec 256) (hp : s.pc = pc base 34) (h : Context s p 0) (ho : HoutAt s z) :
    SafeSimRun im s (hQuery (wireHRep 3 0 0 8 1 z)) 13 (fun t ans c =>
      t.pc = pc base 47 ∧ Context t p 1 ∧ HoutAt t ans ∧ Frame s t ∧ Cost c 12 1) := by
  have su := straight_safe hc p34 rfl (by decide) s hp (by
    simp [Result.obligsSafe,p34.res,Oblig.allSafe,Oblig.holdsSafe,Addr.eval,E.eval,h.x10,h.x12,ADDR_HBUF,ADDR_HOUT]
    <;> decide) rfl
  let u := p34.res.st.toState s (pc base 46)
  have f : Frame s u := ⟨SymState.regsPreserved rfl s _, outside s _ (by
    simp [p34.res,Addr.eval,E.eval,h.x10,ADDR_HBUF])⟩
  have hu : Context u p 1 := by
    refine ⟨h.x5,?_,h.x10,h.x11,h.x12,h.x20,h.x21,?_,?_,?_⟩
    · simp only [u,SymState.toState_getReg,p34.res,RegFile.get,E.eval,BinOp.eval,h.x6]; rfl
    all_goals simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,h.x10,ADDR_HBUF,h.m8,h.m48,h.m56]
  have v : Payload u 1 z := by
    have a : s.getMem 4160#64 = z.extractLsb' 0 64 := ho 0 (by decide)
    have b : s.getMem 4168#64 = z.extractLsb' 64 64 := ho 1 (by decide)
    have c : s.getMem 4176#64 = z.extractLsb' 128 64 := ho 2 (by decide)
    have d : s.getMem 4184#64 = z.extractLsb' 192 64 := ho 3 (by decide)
    constructor <;> simp [u,SymState.toState_getMem,p34.res,memEval,Addr.eval,E.eval,BinOp.eval,
      h.x10,h.x12,h.x6,ADDR_HBUF,ADDR_HOUT,a,b,c,d] <;> rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc 46 0x00000073#32 rfl u rfl).trans decode_ecall
  refine (SafeSimRun.steps_then su (call_safe u p 1 z hf hu v)).conseq le_rfl ?_
  rintro t a c ⟨c', ⟨ht,htc,hto,ft,ct⟩, _, rfl⟩ _
  exact ⟨ht.trans (by change pc base 46 + _ = _; unfold pc; rw [BitVec.add_assoc]; rfl),
    htc,hto,f.trans ft,costAdd (costSteps _ _) ct⟩

theorem run_safe (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SafeSimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) := by
  unfold repeats
  refine SafeSimRun.bind_flat (first_safe hc s p a (hp.trans (BitVec.add_zero _).symm) hi ha hb ho) (m₂ := 48) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ _
  refine SafeSimRun.bind_flat (second_safe hc u p b pu hu ou) (m₂ := 35) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ _
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := pack_run_safe hc v p z pv hv.x12 hv.x20 hv.x21 ov
  refine (SafeSimRun.of_steps_val (pkRootOf p z) st).conseq hn ?_
  rintro t' pk' c3 ⟨rfl, rfl, rfl⟩ _
  exact ⟨pt,h12,key,fu.trans (fv.trans ⟨rt,mt⟩),
    costMono (costAdd cu (costAdd cv (costSteps _ _))) (by omega) (by decide)⟩

/-- Keygen `CODE_pk_chain` (82 words). -/
theorem run (hc : CodeAt im base CODE_pk_chain) (s : MachineState) (p : Node × Node)
    (a : BitVec 256) (hp : s.pc = base) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SimRun im s (repeats p a) 82 (fun t pk c =>
      t.pc = pc base 82 ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 104 2) := by
  unfold repeats
  refine SimRun.bind_flat (first hc s p a (hp.trans (BitVec.add_zero _).symm) hi ha hb ho) (m₂ := 48) ?_
  rintro u b c1 ⟨pu,hu,ou,fu,cu⟩ _
  refine SimRun.bind_flat (second hc u p b pu hu ou) (m₂ := 35) ?_
  rintro v z c2 ⟨pv,hv,ov,fv,cv⟩ _
  have hcTail : CodeAt im (pc base 47) packCode := by
    have h0 := CodeAt.sub hc 47 35 (by decide)
    simpa [packCode, show (CODE_pk_chain.drop 47).take 35 = CODE_pk_chain.drop 47 by decide +kernel] using h0
  obtain ⟨t,n,hn,st,pt,h12,key,rt,mt⟩ := pack_run_tail hcTail v p z (by simpa [pc] using pv) hv.x12 hv.x20 hv.x21 ov
  have pt' : t.pc = pc base 82 := pt.trans (by unfold pc; rw [BitVec.add_assoc]; rfl)
  refine (simPure _ st ⟨pt',h12,key,fu.trans (fv.trans ⟨rt,mt⟩),
    costMono (costAdd cu (costAdd cv (costSteps _ _))) (by omega) (by decide)⟩).conseq hn (fun _ _ _ h _ => h)

/-! ### Compact Verify `CODE_pk_chainV` (69 words at `VF_PC_pk_chainV = 0x1c04`) -/

abbrev pcvV (i : Nat) : Word := VF_PC_pk_chainV + BitVec.ofNat 64 (4 * i)
def ppartV (i n : Nat) := (CODE_pk_chainV.drop i).take n

theorem vstep {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (ppartV i n) (pcvV i) 60 = some r)
    (h : i + n ≤ 69) (s : MachineState) (hpc : s.pc = pcvV i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_VF_pk_chainV i n (by show i + n ≤ CODE_pk_chainV.length; rw [show CODE_pk_chainV.length = 69 by decide]; omega)) s hpc ho

shrincs_block pvInit    := symRun { noAlias := true } (ppartV 0 23)  (pcvV 0)  60
shrincs_block pvRepHead := symRun { noAlias := true } (ppartV 23 3)  (pcvV 23) 60
shrincs_block pvCp      := symRun { noAlias := true } (ppartV 26 4)  (pcvV 26) 60
shrincs_block pvJal     := symRun { noAlias := true } (ppartV 30 1)  (pcvV 30) 60
shrincs_block pvRepTail := symRun { noAlias := true } (ppartV 31 3)  (pcvV 31) 60

private structure CtxV (s : MachineState) (p : Node × Node) (j : Nat) : Prop where
  x3  : s.getReg .x3 = 0x1000#64
  x6  : s.getReg .x6 = header j
  x7  : s.getReg .x7 = (1#64 <<< 33)
  x15 : s.getReg .x15 = BitVec.ofNat 64 (2 - j)
  x20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2)
  x21 : s.getReg .x21 = 5#64
  m8  : s.getMem 0x1008#64 = 0#64
  m48 : s.getMem 0x1030#64 = 0#64
  m56 : s.getMem 0x1038#64 = 0#64

private theorem repIterV (s : MachineState) (p : Node × Node) (j : Nat) (hj : j < 2) (z : BitVec 256)
    (hp : s.pc = pcvV 23) (hc : CtxV s p j) (ho : HoutAt s z) :
    SimRun verifyImage s (hQuery (wireHRep 3 0 0 8 j z)) 29 (fun t ans c =>
      t.pc = (if j = 0 then pcvV 23 else pcvV 34) ∧
      (j = 0 → CtxV t p 1) ∧
      t.getReg .x12 = ADDR_HOUT ∧ t.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) ∧ t.getReg .x21 = 5#64 ∧
      HoutAt t ans ∧ Frame s t ∧ Cost c 28 1) := by
  have stH := vstep pvRepHead (by decide) s hp (by
    simp only [Result.obligs, pvRepHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hc.x3]; decide)
  set q0 := pvRepHead.res.toState s with hq0
  have rH : RegsPreserved [.x13, .x14] s q0 := SymState.regsPreserved rfl s _
  have mH : MemEqOutside [(0x1000, 0x1008)] s q0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1008) (by simp)
    simp only [pvRepHead.res, List.mem_singleton] at hkv; subst hkv
    intro e; rw [e] at h0; simp [Addr.eval, E.eval, hc.x3] at h0
  have q0_m0 : q0.getMem 0x1000#64 = header j := by
    simp [hq0, Result.toState_getMem, pvRepHead.res, memEval, Addr.eval, E.eval, hc.x3, hc.x6]
  have q0_13 : q0.getReg .x13 = 0x1000#64 := by simp [hq0, Result.toState_getReg, pvRepHead.res, RegFile.get, E.eval, hc.x3]
  have q0_14 : q0.getReg .x14 = 0x1020#64 := by simp [hq0, Result.toState_getReg, pvRepHead.res, RegFile.get, E.eval, BinOp.eval, hc.x3]
  have q0_pc : q0.pc = pcvV 26 := rfl
  have iterCp : ∀ (st : MachineState) (k : Nat), k < 4 → st.pc = pcvV 26 →
      st.getReg .x13 = BitVec.ofNat 64 (0x1000 + 8 * k) → st.getReg .x14 = 0x1020#64 →
      ∃ st', Steps verifyImage st 4 4 st' ∧
        st'.pc = (if k < 3 then pcvV 26 else pcvV 30) ∧
        st'.getReg .x13 = BitVec.ofNat 64 (0x1000 + 8 * (k + 1)) ∧
        RegsPreserved [.x13, .x16] st st' ∧
        st'.getMem (BitVec.ofNat 64 (0x1010 + 8 * k)) = st.getMem (BitVec.ofNat 64 (0x1040 + 8 * k)) ∧
        MemEqOutside [(0x1010 + 8 * k, 0x1018 + 8 * k)] st st' := by
    intro st k hk hpc_k h13_k h14_k
    have hsi := vstep pvCp (by decide) st hpc_k (by
      simp only [Result.obligs, pvCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h13_k]
      interval_cases k <;> decide)
    refine ⟨pvCp.res.toState st, hsi, ?_, ?_, SymState.regsPreserved rfl st _, ?_, ?_⟩
    · simp only [Result.toState_pc, pvCp.res, E.eval, BinOp.eval, CmpOp.eval, h13_k, h14_k]
      interval_cases k <;> decide
    · simp only [Result.toState_getReg, pvCp.res, RegFile.get, E.eval, BinOp.eval, h13_k]
      interval_cases k <;> decide
    · simp only [Result.toState_getMem, pvCp.res, memEval, Addr.eval, E.eval, BinOp.eval, h13_k]
      interval_cases k <;> simp (config := { decide := true }) only [↓reduceIte] <;> rfl
    · apply SymState.memEqOutside st _
      intro kv hkv a ha
      have h0 := ha (0x1010 + 8 * k, 0x1018 + 8 * k) (by simp)
      simp only [pvCp.res, List.mem_singleton] at hkv; subst hkv
      intro e; have := congrArg BitVec.toNat e
      simp only [Addr.eval, E.eval, BinOp.eval, h13_k] at this
      interval_cases k <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this <;> omega
  obtain ⟨q1, si0, q1_pc, q1_13, q1_r, q1_m, q1_mo⟩ := iterCp q0 0 (by decide) q0_pc q0_13 q0_14
  obtain ⟨q2, si1, q2_pc, q2_13, q2_r, q2_m, q2_mo⟩ := iterCp q1 1 (by decide) (by simpa using q1_pc) q1_13 ((q1_r .x14 (by decide)).trans q0_14)
  obtain ⟨q3, si2, q3_pc, q3_13, q3_r, q3_m, q3_mo⟩ := iterCp q2 2 (by decide) (by simpa using q2_pc) q2_13 ((q2_r .x14 (by decide)).trans ((q1_r .x14 (by decide)).trans q0_14))
  obtain ⟨q4, si3, q4_pc, _, q4_r, q4_m, q4_mo⟩ := iterCp q3 3 (by decide) (by simpa using q3_pc) q3_13 ((q3_r .x14 (by decide)).trans ((q2_r .x14 (by decide)).trans ((q1_r .x14 (by decide)).trans q0_14)))
  have stJ := vstep pvJal (by decide) q4 (by simpa using q4_pc) (by simp [Result.obligs, pvJal.res, Oblig.all])
  set v := pvJal.res.toState q4 with hv
  have rJ : RegsPreserved [.x1] q4 v := SymState.regsPreserved rfl q4 _
  have mJ : ∀ a, v.getMem a = q4.getMem a := SymState.memEq_of_nil rfl q4 _
  have stPre : Steps verifyImage s 20 20 v := ((((stH.trans si0).trans si1).trans si2).trans si3).trans stJ
  have rPre : RegsPreserved [.x1, .x13, .x14, .x16] s v := fun r hr => by
    have h1 : r ∉ ([.x1] : List Reg) := fun h => hr (by simp at h; simp [h])
    have h1316 : r ∉ ([.x13, .x16] : List Reg) := fun h => hr (by simp at h; rcases h with rfl | rfl <;> simp)
    have h1314 : r ∉ ([.x13, .x14] : List Reg) := fun h => hr (by simp at h; rcases h with rfl | rfl <;> simp)
    rw [rJ r h1, q4_r r h1316, q3_r r h1316, q2_r r h1316, q1_r r h1316, rH r h1314]
  have mPre : MemEqOutside hashBufRange s v := fun a ha => by
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [mJ, q4_mo a (by intro r hr; simp at hr; subst hr; omega), q3_mo a (by intro r hr; simp at hr; subst hr; omega),
      q2_mo a (by intro r hr; simp at hr; subst hr; omega), q1_mo a (by intro r hr; simp at hr; subst hr; omega),
      mH a (by intro r hr; simp at hr; subst hr; omega)]
  have v1 : v.getReg .x1 = pcvV 31 := rfl
  have vpc : v.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := rfl
  let ws : Nat → Word := fun w =>
    if w = 0 then header j
    else if w = 1 then 0#64
    else if w = 2 then z.extractLsb' 0 64
    else if w = 3 then z.extractLsb' 64 64
    else if w = 4 then z.extractLsb' 128 64
    else if w = 5 then z.extractLsb' 192 64
    else 0#64
  have hws : ∀ k < 8, v.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * k)) = ws k := by
    intro k hk
    interval_cases k
    · change v.getMem 0x1000#64 = header j
      rw [mJ, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), q0_m0]
    · change v.getMem 0x1008#64 = 0#64
      rw [mJ, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), mH _ (by decide), hc.m8]
    · change v.getMem 0x1010#64 = z.extractLsb' 0 64
      rw [mJ, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_m, mH _ (by decide)]; exact ho 0 (by decide)
    · change v.getMem 0x1018#64 = z.extractLsb' 64 64
      rw [mJ, q4_mo _ (by decide), q3_mo _ (by decide), q2_m, q1_mo _ (by decide), mH _ (by decide)]; exact ho 1 (by decide)
    · change v.getMem 0x1020#64 = z.extractLsb' 128 64
      rw [mJ, q4_mo _ (by decide), q3_m, q2_mo _ (by decide), q1_mo _ (by decide), mH _ (by decide)]; exact ho 2 (by decide)
    · change v.getMem 0x1028#64 = z.extractLsb' 192 64
      rw [mJ, q4_m, q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), mH _ (by decide)]; exact ho 3 (by decide)
    · change v.getMem 0x1030#64 = 0#64
      rw [mJ, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), mH _ (by decide), hc.m48]
    · change v.getMem 0x1038#64 = 0#64
      rw [mJ, q4_mo _ (by decide), q3_mo _ (by decide), q2_mo _ (by decide), q1_mo _ (by decide), mH _ (by decide), hc.m56]
  have hq : mkQuery 1 le_rfl ws = wireHRep 3 0 0 8 j z := rfl
  have hh := hash64Go_specV codeAt_VF_hash_merge_m v vpc ((rPre .x3 (by decide)).trans hc.x3) ws hws
  rw [hq] at hh
  have hRun := simPre stPre hh (Q := fun w ans c => w.pc = pcvV 31 ∧ w.getReg .x12 = ADDR_HOUT ∧ HoutAt w ans ∧
      RegsPreserved ([.x1, .x5, .x10, .x11, .x12, .x13, .x14, .x16]) s w ∧ MemEqOutside hashBufRange s w ∧
      w.getMem 0x1008#64 = 0#64 ∧ w.getMem 0x1030#64 = 0#64 ∧ w.getMem 0x1038#64 = 0#64 ∧ Cost c 25 1) (by
    rintro w ans c ⟨wpc, -, -, -, w12, m0, m8, m16, m24, wr, wm, rfl⟩
    refine ⟨wpc.trans (by rw [v1]; decide), w12, ?_, rPre.trans wr (by decide) (by decide),
      mPre.trans (wm.mono fun a ha r hr => by simp at hr; subst hr; have := ha (0x1000, 0x1060) (by simp [hashBufRange]); omega),
      (wm _ (by decide)).trans (hws 1 (by decide)), (wm _ (by decide)).trans (hws 6 (by decide)), (wm _ (by decide)).trans (hws 7 (by decide)),
      costMono (costAdd (costSteps 20 20) (show Cost ⟨6, 5 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 5 1 by simp [Cost]; omega)) le_rfl le_rfl⟩
    intro i hi; interval_cases i
    · simpa [ADDR_HOUT] using m0
    · exact m8
    · exact m16
    · exact m24)
  refine (SimRun.then_exists_steps (k := 3) hRun (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro w ans c ⟨wpc, w12, wh, wr, wm, wm8, wm48, wm56, wc⟩ _
  have stT := vstep pvRepTail (by decide) w wpc (by simp [Result.obligs, pvRepTail.res, Oblig.all])
  set t := pvRepTail.res.toState w with ht
  have rT : RegsPreserved [.x6, .x15] w t := SymState.regsPreserved rfl w _
  have mT : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have w6 := (wr .x6 (by decide)).trans hc.x6
  have w7 := (wr .x7 (by decide)).trans hc.x7
  have w15 := (wr .x15 (by decide)).trans hc.x15
  have rAll : RegsPreserved allClob s t := wr.trans (c := allClob) rT (by decide) (by decide)
  refine ⟨t, 3, 3, le_rfl, stT, ?_, ?_, (rT .x12 (by decide)).trans w12,
    (rT .x20 (by decide)).trans ((wr .x20 (by decide)).trans hc.x20),
    (rT .x21 (by decide)).trans ((wr .x21 (by decide)).trans hc.x21),
    fun i hi => (mT _).trans (wh i hi), ⟨rAll, fun a ha => (mT a).trans (wm a ha)⟩,
    costMono (costAdd wc (costSteps 3 3)) le_rfl le_rfl⟩
  · simp only [ht, Result.toState_pc, pvRepTail.res, E.eval, BinOp.eval, CmpOp.eval, w15]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> decide
  · rintro rfl
    refine ⟨(rAll .x3 (by decide)).trans hc.x3, ?_, (rT .x7 (by decide)).trans w7, ?_,
      (rT .x20 (by decide)).trans ((wr .x20 (by decide)).trans hc.x20),
      (rT .x21 (by decide)).trans ((wr .x21 (by decide)).trans hc.x21),
      (mT _).trans wm8, (mT _).trans wm48, (mT _).trans wm56⟩
    · simp only [ht, Result.toState_getReg, pvRepTail.res, RegFile.get, E.eval, BinOp.eval, w6, w7]; rfl
    · simp only [ht, Result.toState_getReg, pvRepTail.res, RegFile.get, E.eval, BinOp.eval, w15]; rfl

/-- Compact Verify `CODE_pk_chainV` (69w at `0x1c04`): falls directly into `VF_PC_vf_end = 0x1d18` with `PackedAt t pk`. -/
theorem runV (s : MachineState) (p : Node × Node) (a : BitVec 256)
    (hp : s.pc = VF_PC_pk_chainV) (hgp : s.getReg .x3 = 0x1000#64) (hi : RootInput s p)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SimRun verifyImage s (repeats p a) 120 (fun t pk c =>
      t.pc = VF_PC_vf_end ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame s t ∧ Cost c 140 2) := by
  have st0 := vstep pvInit (by decide) s (hp.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, pvInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u0 := pvInit.res.toState s with hu0
  have c0 : pvInit.res.steps = 23 ∧ pvInit.res.cycles = 32 := ⟨rfl, rfl⟩
  rw [c0.1, c0.2] at st0
  have r0 : RegsPreserved allClob s u0 := (SymState.regsPreserved (clob := [.x6,.x7,.x13,.x14,.x15,.x16,.x20,.x21]) rfl s _).mono (by decide)
  have m0 : MemEqOutside [(0x1008, 0x1040)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv z hz
    have h0 := hz (0x1008, 0x1040) (by simp)
    simp only [pvInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> (intro e; rw [e] at h0; simp [Addr.eval, E.eval, hgp] at h0)
  have f0 : Frame s u0 := ⟨r0, m0.mono fun z hz r hr => by simp at hr; subst hr; have := hz (0x1000, 0x1060) (by simp [hashBufRange]); omega⟩
  have c0V : CtxV u0 p 0 := by
    refine ⟨(r0 .x3 (by decide)).trans hgp, rfl, rfl, rfl, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [hu0, Result.toState_getReg, pvInit.res, RegFile.get, E.eval, BinOp.eval,
        BitVec.reduceToNat, Nat.reduceMod, hgp, BitVec.reduceAdd, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
      exact residue_sum _ _ ha hb
    all_goals simp [hu0, Result.toState_getMem, pvInit.res, memEval, Addr.eval, E.eval, hgp]
  have ho0 : HoutAt u0 a := fun i hi4 => by
    rw [m0 _ (by intro r hr; simp at hr; subst hr; interval_cases i <;> decide)]; exact ho i hi4
  have u0_pc : u0.pc = pcvV 23 := rfl
  clear_value u0
  unfold repeats
  refine (simPre st0 (SimRun.bind_flat (repIterV u0 p 0 (by decide) a u0_pc c0V ho0) (m₂ := 64)
    (Q := fun t pk c => t.pc = VF_PC_vf_end ∧ t.getReg .x12 = ADDR_HOUT ∧ PackedAt t pk ∧ Frame u0 t ∧ Cost c 106 2) ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  · rintro u1 b c1 ⟨p1, c1V, -, -, -, ho1, f1, cost1⟩ _
    refine SimRun.bind_flat (repIterV u1 p 1 (by decide) b (by simpa using p1) (c1V rfl) ho1) (m₂ := 35) ?_
    rintro u2 z c2 ⟨p2, -, u2_12, u2_20, u2_21, ho2, f2, cost2⟩ _
    have hcTail : CodeAt verifyImage (pcvV 34) packCode := by
      have h0 := CodeAt.sub codeAt_VF_pk_chainV 34 35 (by decide)
      rw [show (CODE_pk_chainV.drop 34).take 35 = packCode by decide +kernel] at h0
      exact h0
    obtain ⟨t, n, hn, stP, pt, h12, key, rt, mt⟩ := pack_run_tail hcTail u2 p z (by simpa [pc] using p2) u2_12 u2_20 u2_21 ho2
    have pt' : t.pc = VF_PC_vf_end := pt.trans (by decide)
    refine (simPure _ stP ⟨pt', h12, key, f1.trans (f2.trans ⟨rt, mt⟩),
      costMono (costAdd cost1 (costAdd cost2 (costSteps _ _))) (by omega) (by decide)⟩).conseq hn (fun _ _ _ h _ => h)
  · rintro t pk c ⟨pt, h12, key, ft, ct⟩
    exact ⟨pt, h12, key, f0.trans ft, costMono (costAdd (costSteps 23 32) ct) (by omega) (by decide)⟩

/-! ### Top-slot join in `verifyImage` (`CODE_vf_join_top`, 28 words at `0x2174`) -/

shrincs_block vfJoinTopSym := symRun { noAlias := true } CODE_vf_join_top VF_PC_vf_join_top 60

theorem vf_join_top_spec (s : MachineState) (x : Node) (u : Nat) (hx : nodeHiBit x = 0)
    (hpc : s.pc = VF_PC_vf_join_top) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36))
    (h20 : s.getReg .x20 = nodeLo0 x) (h21 : s.getReg .x21 = nodeLo1 x)
    (ht : TopSlot s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let t := vfJoinTopSym.res.toState s
    let y := topJoin (pkSumIn s) u x
    Steps verifyImage s 28 52 t ∧ t.pc = VF_PC_vf_sib_ord + 48#64 ∧
      t.getReg .x15 = nodeLo0 y ∧ t.getReg .x16 = nodeLo1 y ∧ nodeHiBit y = 0 ∧
      RegsPreserved [.x7, .x10, .x11, .x15, .x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro t y
  have st := symRun_sound vfJoinTopSym codeAt_VF_vf_join_top s hpc (by
    simp only [Result.obligs, vfJoinTopSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  let r := (pkSumIn s % 5 + 5 - x.toNat / 2^19 % 5) % 5
  have h := join_limbs u r ((topSlot_range u).mp hu) (Nat.mod_lt _ (by decide)) x
  have e : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 8#64) = BitVec.ofNat 64 (u * 2^19 / 2^64) := ht.hi
  have d : s.getMem (BitVec.ofNat 64 (mnodeA 36)) = BitVec.ofNat 64 (u * 2^19) := ht.lo
  have m := missing (s.getMem 32#64) (s.getMem 40#64) x hx
  change _ = BitVec.ofNat 64 (r * 2^19) at m
  unfold curRem rem5 at m
  refine ⟨st, rfl, ?_, ?_, h.2.2, SymState.regsPreserved (by decide) s _, SymState.memEq_of_nil rfl s _⟩
  · refine Eq.trans ?_ h.1
    simp only [t, Result.toState_getReg, vfJoinTopSym.res, RegFile.get, E.eval, BinOp.eval, h5, h20, h21,
      BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, d, e, m]
  · refine Eq.trans ?_ h.2.1
    simp only [t, Result.toState_getReg, vfJoinTopSym.res, RegFile.get, E.eval, BinOp.eval, h5, h20, h21,
      BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, d, e, m, carry]

/-- Full `vf_sib_ord` call when `addr = 0x3520 = mnodeA 36` (layer-3 top sibling): routes through `vf_join_top` -> `vf_sib_ord_done` -> `vf_lr_ord`. -/
theorem vf_sib_ht_top_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (idx : Nat) (hi : idx < 2 ^ 64)
    (a : Node) (u : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36)) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0)
    (ht : TopSlot s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let b := topJoin (pkSumIn s) u a
    ∃ t n cyc, n ≤ 49 ∧ cyc ≤ 73 ∧ Steps verifyImage s n cyc t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  intro b
  obtain ⟨v, st1, vpc, v5, v28, va, rv, mv⟩ := FtsVerP.vf_sib_ht_pre s hpc idx (BitVec.ofNat 64 (mnodeA 36)) a h5 h25 h20 h21 ha2
  rw [if_pos (by decide)] at vpc
  have vsum : pkSumIn v = pkSumIn s := by simp [pkSumIn, mv]
  have vtop : TopSlot v u := ⟨(mv _).trans ht.lo, (mv _).trans ht.hi, (mv _).trans ht.mask⟩
  obtain ⟨st2, wpc, w15, w16, whi, rw2, mw⟩ :=
    vf_join_top_spec v a u ha2 vpc v5 ((rv .x20 (by decide)).trans h20) ((rv .x21 (by decide)).trans h21) vtop hu
  rw [vsum] at w15 w16 whi
  set w := vfJoinTopSym.res.toState v
  have wa : NodeRegs w .x12 .x13 .x14 a := ⟨(rw2 .x12 (by decide)).trans va.1, (rw2 .x13 (by decide)).trans va.2.1, (rw2 .x14 (by decide)).trans va.2.2⟩
  obtain ⟨t, n3, hn3, st3, tpc, o1, o2, rt, mt⟩ :=
    FtsVerP.vf_sib_ord_done_spec w wpc idx hi a b ((rw2 .x28 (by decide)).trans v28) wa w15 w16 whi
  refine ⟨t, 7 + 28 + n3, 7 + 52 + n3, by omega, by omega, (st1.trans st2).trans st3,
    by rw [tpc, rw2 .x29 (by decide), rv .x29 (by decide)], o1, o2,
    (rv.trans (c := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28]) rw2 (by decide) (by decide)).trans rt (by decide) (by decide),
    fun x => (mt x).trans ((mw x).trans (mv x))⟩

end ShrincsGolfCandidate.S2769.Machine.Pk

end PkPackAndCalls
