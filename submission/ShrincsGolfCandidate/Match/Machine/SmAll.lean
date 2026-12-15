-- PiHiker, modified 2026-12-15. Merge PR 959 scaling and division changes at the compact verifier addresses.
-- Based on @Sikloon-btc PR 959 and @prasincs PR 920, Layr-Labs/shrincs.golf.
-- Modified 2026-12-15 (third follow-up entry): the synthesizer's scaling tail is proved for pre-shifted constants
-- (`folded`/`folded_eq` after prasincs, Layr-Labs/shrincs.golf PR 920); literal program counters of CODE_smV moved by 4.
import ShrincsGolfCandidate.Match.Machine.FtsVerBase

/-!
# Shared few-time merge (`SmRed + SmSyn + SmMask + SmRun + SmMerge` merged)

Section 1 (`SM`) is the arithmetic of the reducer and synthesizer (shared with `SgHelpers.lean`).
Section 2 (`FtsVerP`) exports the shared helper predicates (`Raw`, `Readable`, `abc`, `xyz`, `work`,
`maskRegs`, `maskDigits`, ...) used by `SgHelpers.lean`, and proves `mergeRunV` for the compact 148-word
`CODE_smV` in `verifyImage` (tightly bounded by `43` own cycles / `1` hash when `r < 2`, and `264` own
cycles / `2` hashes when `2 ≤ r < 14`).
-/

section SMArith

namespace ShrincsGolfCandidate.S2769.Machine.SM
open RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

structure Trio where
  l : Word
  m : Word
  h : Word

def val (x : Trio) := x.l.toNat + 2^64 * x.m.toNat + 2^128 * x.h.toNat
def limbs (n : Node) : Trio := ⟨nodeLo0 n, nodeLo1 n, BitVec.ofNat 64 (nodeHiBit n)⟩

theorem val_limbs (n : Node) : val (limbs n) = n.toNat := by
  have hn := n.isLt
  have hi : nodeHiBit n = n.toNat / 2^128 := by
    rw [nodeHiBit, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  simp only [val, limbs, nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, hi]
  omega

theorem val_inj (x y : Trio) (h : val x = val y) : x = y := by
  cases x with | mk a b c =>
    cases y with | mk d e f =>
      simp only [val] at h
      have := a.isLt
      have := b.isLt
      have := d.isLt
      have := e.isLt
      congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega

theorem cat (x y : Word) (k : Nat) (hk : k ≤ 64) (hx : x.toNat < 2^k) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat % 2^(64-k) * 2^k := by
  have e : (2:Nat)^64 = 2^(64-k) * 2^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift hx, Nat.shiftLeft_eq]

def rem (x : Word) := rv64_remu x 135#64
def quo (x : Word) := rv64_divu x 135#64
theorem remN (x : Word) : (rem x).toNat = x.toNat % 135 := rv64_remu_toNat x _ (by decide)
theorem quoN (x : Word) : (quo x).toNat = x.toNat / 135 := rv64_divu_toNat x _ (by decide)

def finish (x y r : Word) : Trio :=
  ⟨x, ((y <<< 7) >>> 7) ||| (r <<< 57), r >>> 7⟩

theorem finish_val (x y r : Word) :
    val (finish x y r) = x.toNat + 2^64 * (y.toNat % 2^57) + r.toNat * 2^121 := by
  have ey := bv_shl_shr_toNat y 7 (by decide)
  simp only [val, finish]
  rw [cat _ _ _ (by decide) (by omega), ey, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

def digit1 (u v : Word) : Word :=
  (rem (u >>> 25) <<< 48 ||| (u <<< 39) >>> 16) ||| v >>> 41
def digit0 (d v w : Word) : Word :=
  (rem d <<< 48 ||| (v <<< 23) >>> 16) ||| w >>> 57

theorem digit1_val (u v : Word) :
    (digit1 u v).toNat = (u.toNat / 2^25 % 135) * 2^48 + (u.toNat % 2^25) * 2^23 + v.toNat / 2^41 := by
  have eu := u.isLt
  have ev := v.isLt
  have mid : (u <<< 39) >>> 16 = (u <<< 39 >>> 39) <<< 23 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [digit1, mid, BitVec.or_assoc, BitVec.or_comm ((u <<< 39 >>> 39) <<< 23), BitVec.or_comm]
  have small : (v >>> 41).toNat < 2^23 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := cat (v >>> 41) (u <<< 39 >>> 39) 23 (by decide) small
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [cat _ _ _ (by decide) (by omega), e, remN, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem digit0_val (d v w : Word) :
    (digit0 d v w).toNat = (d.toNat % 135) * 2^48 + (v.toNat % 2^41) * 2^7 + w.toNat / 2^57 := by
  have ev := v.isLt
  have ew := w.isLt
  have mid : (v <<< 23) >>> 16 = (v <<< 23 >>> 23) <<< 7 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [digit0, mid, BitVec.or_assoc, BitVec.or_comm ((v <<< 23 >>> 23) <<< 7), BitVec.or_comm]
  have small : (w >>> 57).toNat < 2^7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := cat (w >>> 57) (v <<< 23 >>> 23) 7 (by decide) small
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [cat _ _ _ (by decide) (by omega), e, remN]
  omega

def redX (x w v u : Word) := finish x w (rem (digit0 (digit1 u v) v w))
def redQ (w v u : Word) : Trio :=
  let d := digit1 u v
  ⟨quo d <<< 48 ||| quo (digit0 d v w), quo (u >>> 25) <<< 32 ||| quo d >>> 16, 0⟩

theorem red_split (x w v u : Word) :
    let z := x.toNat + 2^64*w.toNat + 2^128*v.toNat + 2^192*u.toNat
    val (redX x w v u) = z % CHAIN_RADIX ∧ val (redQ w v u) = z / CHAIN_RADIX := by
  intro z
  have h1 := digit1_val u v
  have h0 := digit0_val (digit1 u v) v w
  have hx := x.isLt
  have hw := w.isLt
  have hv := v.isLt
  have hu := u.isLt
  have ht : (quo (digit0 (digit1 u v) v w)).toNat < 2^48 := by rw [quoN]; omega
  have hm : (quo (digit1 u v) >>> 16).toNat < 2^32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, quoN]; omega
  dsimp only [z, CHAIN_RADIX, HI_A]
  constructor
  · rw [redX, finish_val, remN]; omega
  · dsimp only [val, redQ]
    rw [BitVec.or_comm, cat _ _ _ (by decide) ht, BitVec.or_comm, cat _ _ _ (by decide) hm]
    simp only [quoN, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.reduceToNat]
    omega

def wordAt (a : BitVec 256) (k : Nat) : Word := a.extractLsb' k 64
def rx (a : BitVec 256) := redX (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
def rq (a : BitVec 256) := redQ (wordAt a 64) (wordAt a 128) (wordAt a 192)

theorem sm_red (a : BitVec 256) :
    rx a = limbs (mergeNodeOf a) ∧ val (rq a) = mergeQuot a ∧ mergeQuot a < 2^128 := by
  have ha := a.isLt
  have he : (wordAt a 0).toNat + 2^64*(wordAt a 64).toNat + 2^128*(wordAt a 128).toNat +
      2^192*(wordAt a 192).toNat = a.toNat := by
    simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have h := red_split (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
  dsimp only at h
  rw [he] at h
  exact ⟨val_inj _ _ (by rw [val_limbs, mergeNodeOf_toNat]; exact h.1), h.2,
    by unfold mergeQuot CHAIN_RADIX HI_A; omega⟩

def carry (x y : Word) : Word := if (x + y).ult y then 1 else 0
theorem carry_val (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat := by
  have := x.isLt
  have := y.isLt
  simp only [carry, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

def plus (x y : Trio) : Trio :=
  let c := carry x.l y.l
  ⟨x.l + y.l, x.m + y.m + c, x.h + y.h + carry x.m y.m + carry (x.m + y.m) c⟩

theorem plus_val (x y : Trio) (h : val x + val y < 2^192) :
    val (plus x y) = val x + val y := by
  have h0 := carry_val x.l y.l
  have h1 := carry_val x.m y.m
  have h2 := carry_val (x.m + y.m) (carry x.l y.l)
  have := (x.l + y.l).isLt
  have := (x.m + y.m + carry x.l y.l).isLt
  simp only [val, plus] at h ⊢
  rw [BitVec.toNat_add (x.h + y.h + _), BitVec.toNat_add (x.h + y.h), BitVec.toNat_add x.h]
  omega

def scaled (x k : Word) (s t : Nat) : Trio :=
  let l := x * k
  let h := rv64_mulhu x k
  ⟨l <<< s, l >>> t ||| h <<< s, h >>> t⟩

theorem scaled_val (x k : Word) (s t : Nat) (hs : s + t = 64) :
    val (scaled x k s t) = x.toNat * k.toNat * 2^s := by
  have e : (2:Nat)^64 = 2^s * 2^t := by rw [← pow_add, hs]
  have lt : ((x*k) >>> t).toNat < 2^s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← e]
    exact (x*k).isLt
  simp only [scaled, val]
  rw [cat _ _ _ (by omega) lt, show 64-s=t by omega]
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_mul, rv64_mulhu_toNat]
  generalize x.toNat * k.toNat = p
  have sh : (p % 2^64 * 2^s) % 2^64 = (p % 2^64 % 2^t) * 2^s := by
    conv_lhs => rhs; rw [e, Nat.mul_comm]
    rw [Nat.mul_mod_mul_right]
  rw [sh]
  have d0 := Nat.mod_add_div (p % 2^64) (2^t)
  have d1 := Nat.mod_add_div (p / 2^64) (2^t)
  have d2 := Nat.mod_add_div p (2^64)
  rw [show (2:Nat)^128 = 2^64*2^64 by rfl]
  have e128 : (2:Nat)^64 * 2^64 = 2^64 * (2^s * 2^t) := congrArg (2^64 * ·) e
  calc
    _ = (p % 2^64 % 2^t + 2^t * (p % 2^64 / 2^t) + 2^64 * (p / 2^64 % 2^t + 2^t * (p / 2^64 / 2^t))) * 2^s := by
      rw [e128, show 2^64 * (p % 2^64 / 2^t + p / 2^64 % 2^t * 2^s) = 2^s * 2^t * (p % 2^64 / 2^t) + 2^64 * (p / 2^64 % 2^t * 2^s) by rw [← e, Nat.mul_add]]
      ring
    _ = _ := by rw [d0, d1, d2]

-- The two scale factors are 2^64 plus a one-word remainder.
-- Compute the product with that remainder, then add x into the high limb.
def folded (x r : Word) : Trio :=
  let h := rv64_mulhu x r
  ⟨x * r, h + x, carry h x⟩

theorem folded_eq (x r k : Word) (s t : Nat) (hs : s + t = 64)
    (hr : 2^64 + r.toNat = k.toNat * 2^s) : folded x r = scaled x k s t := by
  apply val_inj
  rw [scaled_val _ _ _ _ hs, Nat.mul_assoc, ← hr]
  have hc := carry_val (rv64_mulhu x r) x
  have hp := Nat.mod_add_div (x.toNat * r.toNat) (2^64)
  simp only [folded, val, BitVec.toNat_mul, rv64_mulhu_toNat] at hc ⊢
  rw [Nat.mul_add]
  omega

def offset (j : Nat) (q : Trio) :=
  if j = 1 then scaled q.m 18225 50 14 else scaled q.l 135 57 7

theorem offset_val (j : Nat) (q : Trio) (hq : val q < 2^128) :
    val (offset j q) = smA j (val q) ∧ val (offset j q) < 2^130 := by
  have hl := q.l.isLt
  have hm := q.m.isLt
  unfold val at hq
  unfold offset
  split
  · subst j
    rw [scaled_val _ _ _ _ (by decide)]
    change q.m.toNat * 18225 * 2^50 = smA1 (val q) ∧ q.m.toNat * 18225 * 2^50 < 2^130
    unfold smA1 SM_S1 SM_B val
    omega
  · rename_i h
    rw [scaled_val _ _ _ _ (by decide), show smA j = smA0 by unfold smA; split <;> first | contradiction | rfl]
    simp only [smA0, SM_S0, SM_B, val, BitVec.reduceToNat]
    omega

def reduce (x : Trio) := finish x.l x.m (rem (x.h <<< 7 ||| x.m >>> 57))

theorem reduce_val (x : Trio) (h : val x < 2^185) :
    val (reduce x) = val x % CHAIN_RADIX := by
  have := x.l.isLt
  have := x.m.isLt
  have hm : (x.m >>> 57).toNat < 2^7 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [reduce, finish_val, remN, BitVec.or_comm, cat _ _ _ (by decide) hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [val, CHAIN_RADIX, HI_A] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega : x.h.toNat < 2^(64-7))]
  omega

def accum (a b : BitVec 256) := plus (plus (rx b) (rq b)) (rx a)

theorem sm_syn (a b : BitVec 256) (j : Nat) :
    reduce (plus (accum a b) (offset j (rq a))) = limbs (smSyn (smA j) a b) := by
  obtain ⟨ha, qa, la⟩ := sm_red a
  obtain ⟨hb, qb, lb⟩ := sm_red b
  obtain ⟨hg, lg⟩ := offset_val j (rq a) (qa.symm ▸ la)
  have va : val (rx a) = a.toNat % CHAIN_RADIX := by rw [ha, val_limbs, mergeNodeOf_toNat]
  have vb : val (rx b) = b.toNat % CHAIN_RADIX := by rw [hb, val_limbs, mergeNodeOf_toNat]
  have ma : val (rx a) < 2^129 := by rw [ha, val_limbs]; exact (mergeNodeOf a).isLt
  have mb : val (rx b) < 2^129 := by rw [hb, val_limbs]; exact (mergeNodeOf b).isLt
  have e1 := plus_val (rx b) (rq b) (by omega)
  have e2 : val (accum a b) = val (plus (rx b) (rq b)) + val (rx a) := plus_val _ _ (by omega)
  have e3 := plus_val (accum a b) (offset j (rq a)) (by omega)
  apply val_inj
  rw [reduce_val _ (by omega), e3, e2, e1, hg, qa, qb, va, vb, val_limbs, smSyn_toNat]
  congr 1
  omega

end ShrincsGolfCandidate.S2769.Machine.SM

end SMArith

section SmVerify

namespace ShrincsGolfCandidate.S2769.Machine.FtsVerP
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.SM

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-! ### Shared definitions (also used by `SgHelpers.lean`) -/

def abc (s : MachineState) : Trio := ⟨s.getReg .x10, s.getReg .x11, s.getReg .x12⟩
def xyz (s : MachineState) : Trio := ⟨s.getReg .x13, s.getReg .x14, s.getReg .x15⟩

theorem toNode {s : MachineState} {n : Node} (h : abc s = limbs n) : NodeRegs s .x10 .x11 .x12 n :=
  ⟨congrArg Trio.l h, congrArg Trio.m h, congrArg Trio.h h⟩

def work : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15]
def workV : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x28,.x29,.x30]

structure Raw (s : MachineState) (ptr : Word) (a : BitVec 256) : Prop where
  w0 : s.getMem ptr = wordAt a 0
  w1 : s.getMem (ptr + 8#64) = wordAt a 64
  w2 : s.getMem (ptr + 16#64) = wordAt a 128
  w3 : s.getMem (ptr + 24#64) = wordAt a 192

def Readable (ptr : Word) : Prop :=
  accessValid ptr 8 = true ∧ accessValid (ptr + 8#64) 8 = true ∧
  accessValid (ptr + 16#64) 8 = true ∧ accessValid (ptr + 24#64) 8 = true

def maskRegs : List Reg := [.x5,.x6,.x7,.x28]
def testW (x y : Word) : Word := if x.ult y then 1#64 else 0#64
def countW (x : Word) := testW (x >>> 6) 3#64 + testW ((x >>> 3) &&& 7#64) 3#64
def flag (b : Bool) : Word := if b then 1#64 else 0#64

theorem maskDigits : ∀ t < 512,
    let x := BitVec.ofNat 64 t
    testW (countW x) 2#64 = flag (decide (smAhead t 2 < 2)) ∧
    testW (countW x + testW (x &&& 7#64) 3#64) 2#64 = flag (decide (smAhead t 3 < 2)) := by decide +kernel

theorem maskFew (t k : Nat) (hk : k < 2) : smAhead t k < 2 := by
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp [smAhead]
  · simp only [smAhead]; split <;> decide

theorem maskJoin {i k l : MachineState} (a : RegsPreserved maskRegs i k) (b : RegsPreserved maskRegs k l) :
    RegsPreserved maskRegs i l := a.trans b (by decide) (by decide)

/-! ### Compact stackless `CODE_smV` (`82w` at `VF_PC_smV = 0x2028`) + inline merge dispatch in `CODE_bgs_verify[51..72]` -/

variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

abbrev vcut (off n : Nat) := (CODE_smV.drop off).take n

theorem vblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (vcut off n) pc fuel = some r) (hp : pc = VF_PC_smV + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_smV.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_VF_smV off n hl) s hpc ho

shrincs_block vsrInit     := symRun {} (vcut 0 13)   0x2044#64 13
shrincs_block vsrStep     := symRun {} (vcut 13 12)  0x2078#64 12
shrincs_block vsrTail     := symRun {} (vcut 25 2)   0x20a8#64 8
shrincs_block vsAdd3      := symRun {} (vcut 27 10)  0x20b0#64 16
shrincs_block vsAdd2      := symRun {} (vcut 28 9)   0x20b4#64 16
shrincs_block vm0a        := symRun {} ((CODE_bgs_verify.drop 51).take 1) 0x1680#64 8
shrincs_block vm0b        := symRun {} ((CODE_bgs_verify.drop 52).take 4) 0x1684#64 8
shrincs_block vm1         := symRun {} ((CODE_bgs_verify.drop 56).take 2) 0x1694#64 8
shrincs_block vm2         := symRun {} ((CODE_bgs_verify.drop 58).take 7) 0x169c#64 16
shrincs_block vm3         := symRun {} ((CODE_bgs_verify.drop 65).take 2) 0x16b8#64 8
shrincs_block vmChk       := symRun {} ((CODE_bgs_verify.drop 67).take 1) 0x16c0#64 8
shrincs_block vLane2      := symRun {} ((CODE_bgs_verify.drop 68).take 1) 0x16c4#64 8
shrincs_block vBrSyn      := symRun {} ((CODE_bgs_verify.drop 69).take 1) 0x16c8#64 8
shrincs_block vRawCall    := symRun {} ((CODE_bgs_verify.drop 70).take 1) 0x16cc#64 4
shrincs_block vRawRed     := symRun {} ((CODE_bgs_verify.drop 71).take 1) 0x16d0#64 4
shrincs_block vRawRet     := symRun {} ((CODE_bgs_verify.drop 72).take 1) 0x16d4#64 4
shrincs_block vOldCall    := symRun {} ((CODE_bgs_verify.drop 73).take 1) 0x16d8#64 4
shrincs_block vOldNode    := symRun {} ((CODE_bgs_verify.drop 74).take 2) 0x16dc#64 8
shrincs_block vSynPairA   := symRun {} (vcut 37 3)   0x20d8#64 8
shrincs_block vSynPairR1  := symRun {} (vcut 40 2)   0x20e4#64 8
shrincs_block vSynPairB   := symRun {} (vcut 42 5)   0x20ec#64 8
shrincs_block vSynPair2   := symRun {} (vcut 47 2)   0x2100#64 8
shrincs_block vSynPairEnd := symRun {} (vcut 49 3)   0x2108#64 8
shrincs_block vSynRed1    := symRun {} (vcut 52 1)   0x2114#64 4
shrincs_block vSynMv18    := symRun {} (vcut 53 1)   0x2118#64 4
shrincs_block vSynSel0    := symRun {} (vcut 54 5)   0x211c#64 8
shrincs_block vSynSel1    := symRun {} (vcut 59 3)   0x2130#64 8
shrincs_block vSynH2      := symRun {} (vcut 62 4)   0x213c#64 8
shrincs_block vSynRed2    := symRun {} (vcut 66 1)   0x214c#64 4
shrincs_block vSynAcc1    := symRun {} (vcut 67 1)   0x2150#64 4
shrincs_block vSynAcc2    := symRun {} (vcut 68 4)   0x2154#64 8
shrincs_block vSynScale   := symRun {} (vcut 72 5)   0x2164#64 16
shrincs_block vSynFin     := symRun {} (vcut 77 4)   0x2178#64 8
shrincs_block vSynRet     := symRun {} (vcut 81 1)   0x2188#64 4

private abbrev subWorkV : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x28]
private theorem joinSubV {i k l : MachineState} (a : RegsPreserved subWorkV i k) (b : RegsPreserved subWorkV k l) :
    RegsPreserved subWorkV i l := a.trans b (by decide) (by decide)
private theorem joinV {i k l : MachineState} (a : RegsPreserved workV i k) (b : RegsPreserved workV k l) :
    RegsPreserved workV i l := a.trans b (by decide) (by decide)

private theorem div32Step {s : MachineState} {m r accQ remS T : Nat}
    (hm : m < 4) (hr : r < 135) (hq : accQ < 2 ^ (32 * (3 - m))) (hrem : remS < 2 ^ (32 * (m + 1)))
    (hpc : s.pc = 0x2078#64) (h5 : s.getReg .x5 = BitVec.ofNat 64 (m + 1))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 r) (h7 : s.getReg .x7 = 135#64)
    (hpack : (s.getReg .x14).toNat * 2 ^ 64 + (s.getReg .x13).toNat = remS * 2 ^ (32 * (3 - m)) + accQ)
    (hT : (135 * accQ + r) * 2 ^ (32 * (m + 1)) + remS = T) :
    ∃ r' accQ' remS' t, Steps verifyImage s 12 18 t ∧
      t.pc = (if m = 0 then 0x20a8#64 else 0x2078#64) ∧
      t.getReg .x5 = BitVec.ofNat 64 m ∧
      t.getReg .x6 = BitVec.ofNat 64 r' ∧
      t.getReg .x7 = 135#64 ∧
      r' < 135 ∧ accQ' < 2 ^ (32 * (4 - m)) ∧ remS' < 2 ^ (32 * m) ∧
      (t.getReg .x14).toNat * 2 ^ 64 + (t.getReg .x13).toNat = remS' * 2 ^ (32 * (4 - m)) + accQ' ∧
      (135 * accQ' + r') * 2 ^ (32 * m) + remS' = T ∧
      RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x28] s t ∧ ∀ b, t.getMem b = s.getMem b := by
  let n := r * 2 ^ 32 + remS / 2 ^ (32 * m)
  let r' := n % 135
  let accQ' := accQ * 2 ^ 32 + n / 135
  let remS' := remS % 2 ^ (32 * m)
  have st := vblk 13 12 vsrStep rfl (by decide) s hpc (by simp [Result.obligs, vsrStep.res, Oblig.all])
  set t := vsrStep.res.toState s with ht
  have rt : RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x28] s t := resRegs rfl s
  have mt : ∀ b, t.getMem b = s.getMem b := resMem rfl s
  have hx14 := (s.getReg .x14).isLt
  have hx13 := (s.getReg .x13).isLt
  have hpow96 : 2 ^ (32 * m) * 2 ^ (32 * (3 - m)) = 2 ^ 96 := by rw [← pow_add, show 32 * m + 32 * (3 - m) = 96 by omega]
  have hpowM : 2 ^ (32 * (m + 1)) = 2 ^ 32 * 2 ^ (32 * m) := by rw [← pow_add, show 32 + 32 * m = 32 * (m + 1) by omega]
  have hpowQ : 2 ^ (32 * (4 - m)) = 2 ^ (32 * (3 - m)) * 2 ^ 32 := by rw [← pow_add, show 32 * (3 - m) + 32 = 32 * (4 - m) by omega]
  have htop : (s.getReg .x14).toNat / 2 ^ 32 = remS / 2 ^ (32 * m) := by
    have h1 : (s.getReg .x14).toNat * 2 ^ 64 + (s.getReg .x13).toNat =
        (remS / 2 ^ (32 * m)) * 2 ^ 96 + (remS % 2 ^ (32 * m) * 2 ^ (32 * (3 - m)) + accQ) := by
      rw [hpack, ← hpow96]
      have hdm := Nat.div_add_mod remS (2 ^ (32 * m))
      calc remS * 2 ^ (32 * (3 - m)) + accQ
          = (2 ^ (32 * m) * (remS / 2 ^ (32 * m)) + remS % 2 ^ (32 * m)) * 2 ^ (32 * (3 - m)) + accQ := by rw [hdm]
        _ = (remS / 2 ^ (32 * m)) * (2 ^ (32 * m) * 2 ^ (32 * (3 - m))) + (remS % 2 ^ (32 * m) * 2 ^ (32 * (3 - m)) + accQ) := by ring
    have hlow : remS % 2 ^ (32 * m) * 2 ^ (32 * (3 - m)) + accQ < 2 ^ 96 := by
      have hmod := Nat.mod_lt remS (by positivity : 0 < 2 ^ (32 * m))
      have h2 : (remS % 2 ^ (32 * m) + 1) * 2 ^ (32 * (3 - m)) ≤ 2 ^ (32 * m) * 2 ^ (32 * (3 - m)) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul, hpow96] at h2; omega
    have hdiv96 : ((s.getReg .x14).toNat * 2 ^ 64 + (s.getReg .x13).toNat) / 2 ^ 96 = remS / 2 ^ (32 * m) := by
      rw [h1, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlow, Nat.zero_add]
    have hdiv96' : ((s.getReg .x14).toNat * 2 ^ 64 + (s.getReg .x13).toNat) / 2 ^ 96 = (s.getReg .x14).toNat / 2 ^ 32 := by omega
    omega
  have hlowPack : ((s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 64 + (s.getReg .x13).toNat = remS' * 2 ^ (32 * (3 - m)) + accQ := by
    have h1 : (s.getReg .x14).toNat * 2 ^ 64 + (s.getReg .x13).toNat =
        ((s.getReg .x14).toNat / 2 ^ 32) * 2 ^ 96 + (((s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 64 + (s.getReg .x13).toNat) := by
      have hdm := (Nat.div_add_mod (s.getReg .x14).toNat (2 ^ 32)).symm
      calc (s.getReg .x14).toNat * 2 ^ 64 + (s.getReg .x13).toNat
          = (2 ^ 32 * ((s.getReg .x14).toNat / 2 ^ 32) + (s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 64 + (s.getReg .x13).toNat := by rw [← hdm]
        _ = ((s.getReg .x14).toNat / 2 ^ 32) * 2 ^ 96 + (((s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 64 + (s.getReg .x13).toNat) := by ring
    have h2 : remS * 2 ^ (32 * (3 - m)) + accQ =
        (remS / 2 ^ (32 * m)) * 2 ^ 96 + (remS' * 2 ^ (32 * (3 - m)) + accQ) := by
      rw [← hpow96]
      have hdm := Nat.div_add_mod remS (2 ^ (32 * m))
      calc remS * 2 ^ (32 * (3 - m)) + accQ
          = (2 ^ (32 * m) * (remS / 2 ^ (32 * m)) + remS') * 2 ^ (32 * (3 - m)) + accQ := by rw [hdm]
        _ = (remS / 2 ^ (32 * m)) * (2 ^ (32 * m) * 2 ^ (32 * (3 - m))) + (remS' * 2 ^ (32 * (3 - m)) + accQ) := by ring
    rw [h1, h2, htop] at hpack
    exact Nat.add_left_cancel hpack
  have hn_lt : n < 135 * 2 ^ 32 := by
    have : remS / 2 ^ (32 * m) < 2 ^ 32 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpowM]; exact hrem
    omega
  have hq_lt : n / 135 < 2 ^ 32 := by omega
  have hcomb : ((BitVec.ofNat 64 r <<< 32) ||| (s.getReg .x14 >>> 32)).toNat = n := by
    have hs14 : (s.getReg .x14 >>> 32).toNat < 2 ^ 32 := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.or_comm, cat _ _ 32 (by decide) hs14, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), htop]
    omega
  have hdec : BitVec.ofNat 64 (m + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 m := bv_add_neg_one (by omega)
  refine ⟨r', accQ', remS', t, Steps.of_eq st rfl rfl, ?_, ?_, ?_, (rt .x7 (by decide)).trans h7,
    Nat.mod_lt _ (by decide), ?_, Nat.mod_lt _ (by positivity), ?_, ?_, rt, mt⟩
  · simp only [ht, Result.toState_pc, vsrStep.res, E.eval, BinOp.eval, CmpOp.eval, h5, hdec]
    interval_cases m <;> decide
  · simp only [ht, Result.toState_getReg, vsrStep.res, RegFile.get, E.eval, BinOp.eval, h5, hdec]
  · simp only [ht, Result.toState_getReg, vsrStep.res, RegFile.get, E.eval, BinOp.eval, h6, h7, BitVec.reduceToNat, Nat.reduceMod]
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ (by decide), hcomb, show (135#64 : Word).toNat = 135 from rfl, bv_ofNat_toNat_of_lt (by omega)]
  · rw [hpowQ]
    have h1 : (accQ + 1) * 2 ^ 32 ≤ 2 ^ (32 * (3 - m)) * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    have h2 : accQ * 2 ^ 32 + n / 135 < (accQ + 1) * 2 ^ 32 := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hq_lt _
    exact lt_of_lt_of_le h2 h1
  · have ht14 : (t.getReg .x14).toNat = ((s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 32 + (s.getReg .x13).toNat / 2 ^ 32 := by
      simp only [ht, Result.toState_getReg, vsrStep.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
      have hs13 : (s.getReg .x13 >>> 32).toNat < 2 ^ 32 := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
      rw [BitVec.or_comm, cat _ _ 32 (by decide) hs13, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    have ht13 : (t.getReg .x13).toNat = ((s.getReg .x13).toNat % 2 ^ 32) * 2 ^ 32 + n / 135 := by
      simp only [ht, Result.toState_getReg, vsrStep.res, RegFile.get, E.eval, BinOp.eval, h6, h7, BitVec.reduceToNat, Nat.reduceMod]
      have hdv : (rv64_divu (BitVec.ofNat 64 r <<< 32 ||| s.getReg .x14 >>> 32) 135#64).toNat = n / 135 := by
        rw [rv64_divu_toNat _ _ (by decide), hcomb]; rfl
      rw [BitVec.or_comm, cat _ _ 32 (by decide) (by rw [hdv]; exact hq_lt), hdv]; omega
    rw [ht14, ht13, hpowQ]
    calc (((s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 32 + (s.getReg .x13).toNat / 2 ^ 32) * 2 ^ 64 +
            (((s.getReg .x13).toNat % 2 ^ 32) * 2 ^ 32 + n / 135)
        = (((s.getReg .x14).toNat % 2 ^ 32) * 2 ^ 64 + (s.getReg .x13).toNat) * 2 ^ 32 + n / 135 := by
            have hdm13 := Nat.div_add_mod (s.getReg .x13).toNat (2 ^ 32)
            linarith
      _ = (remS' * 2 ^ (32 * (3 - m)) + accQ) * 2 ^ 32 + n / 135 := by rw [hlowPack]
      _ = remS' * (2 ^ (32 * (3 - m)) * 2 ^ 32) + (accQ * 2 ^ 32 + n / 135) := by ring
  · have hdm135 := (Nat.div_add_mod n 135).symm
    have hdmS := (Nat.div_add_mod remS (2 ^ (32 * m))).symm
    dsimp only [accQ', r', remS']
    calc (135 * (accQ * 2 ^ 32 + n / 135) + n % 135) * 2 ^ (32 * m) + remS % 2 ^ (32 * m)
        = (135 * accQ * 2 ^ 32 + (135 * (n / 135) + n % 135)) * 2 ^ (32 * m) + remS % 2 ^ (32 * m) := by ring
      _ = (135 * accQ * 2 ^ 32 + n) * 2 ^ (32 * m) + remS % 2 ^ (32 * m) := by rw [← hdm135]
      _ = (135 * accQ + r) * (2 ^ 32 * 2 ^ (32 * m)) + (2 ^ (32 * m) * (remS / 2 ^ (32 * m)) + remS % 2 ^ (32 * m)) := by dsimp only [n]; ring
      _ = (135 * accQ + r) * 2 ^ (32 * (m + 1)) + remS := by rw [← hpowM, ← hdmS]
      _ = T := hT

theorem redRunV {s : MachineState} {a : BitVec 256} (pc : s.pc = 0x2044#64)
    (hgp : s.getReg .x3 = 0x1000#64) (mem : Raw s ADDR_HOUT a) :
    ∃ t, Steps verifyImage s 72 99 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved subWorkV s t ∧ (∀ b, t.getMem b = s.getMem b) ∧
      abc t = rx a ∧ t.getReg .x13 = (rq a).l ∧ t.getReg .x14 = (rq a).m := by
  have st0 := vblk 0 13 vsrInit rfl (by decide) s pc (by
    simp only [Result.obligs, vsrInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u0 := vsrInit.res.toState s with hu0
  have r0 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x13, .x14] s u0 := resRegs rfl s
  have m0 : ∀ b, u0.getMem b = s.getMem b := resMem rfl s
  have h10 : u0.getReg .x10 = wordAt a 0 := by
    simp only [hu0, Result.toState_getReg, vsrInit.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (0x1000#64 + 64#64 : Word) = ADDR_HOUT from rfl, mem.w0]
  have h11 : u0.getReg .x11 = wordAt a 64 := by
    simp only [hu0, Result.toState_getReg, vsrInit.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (0x1000#64 + 72#64 : Word) = ADDR_HOUT + 8#64 from rfl, mem.w1]
  have hw0 := (wordAt a 0).isLt; have hw1 := (wordAt a 64).isLt
  have hw2 := (wordAt a 128).isLt; have hw3 := (wordAt a 192).isLt
  have ha_eq : (wordAt a 0).toNat + 2 ^ 64 * (wordAt a 64).toNat + 2 ^ 128 * (wordAt a 128).toNat + 2 ^ 192 * (wordAt a 192).toNat = a.toNat := by
    have := a.isLt; simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  set T := a.toNat / 2 ^ 121
  have hu0_6 : u0.getReg .x6 = BitVec.ofNat 64 ((wordAt a 192).toNat / 2 ^ 57) := by
    simp only [hu0, Result.toState_getReg, vsrInit.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (0x1000#64 + 88#64 : Word) = ADDR_HOUT + 24#64 from rfl, mem.w3, BitVec.reduceToNat, Nat.reduceMod]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]
  have hu0_14 : (u0.getReg .x14).toNat = ((wordAt a 192).toNat % 2 ^ 57) * 2 ^ 7 + (wordAt a 128).toNat / 2 ^ 57 := by
    simp only [hu0, Result.toState_getReg, vsrInit.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (0x1000#64 + 88#64 : Word) = ADDR_HOUT + 24#64 from rfl,
      show (0x1000#64 + 80#64 : Word) = ADDR_HOUT + 16#64 from rfl, mem.w2, mem.w3, BitVec.reduceToNat, Nat.reduceMod]
    have hs : (wordAt a 128 >>> 57).toNat < 2 ^ 7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.or_comm, cat _ _ 7 (by decide) hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have hu0_13 : (u0.getReg .x13).toNat = ((wordAt a 128).toNat % 2 ^ 57) * 2 ^ 7 + (wordAt a 64).toNat / 2 ^ 57 := by
    simp only [hu0, Result.toState_getReg, vsrInit.res, RegFile.get, E.eval, BinOp.eval, hgp,
      show (0x1000#64 + 80#64 : Word) = ADDR_HOUT + 16#64 from rfl,
      show (0x1000#64 + 72#64 : Word) = ADDR_HOUT + 8#64 from rfl, mem.w1, mem.w2, BitVec.reduceToNat, Nat.reduceMod]
    have hs : (wordAt a 64 >>> 57).toNat < 2 ^ 7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
    rw [BitVec.or_comm, cat _ _ 7 (by decide) hs, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  set rem0 := (u0.getReg .x14).toNat * 2 ^ 64 + (u0.getReg .x13).toNat
  have hlo121_lt : (wordAt a 0).toNat + 2 ^ 64 * ((wordAt a 64).toNat % 2 ^ 57) < 2 ^ 121 := by
    have hm := Nat.mod_lt (wordAt a 64).toNat (by positivity : 0 < 2 ^ 57)
    have h1 : ((wordAt a 64).toNat % 2 ^ 57 + 1) * 2 ^ 64 ≤ 2 ^ 57 * 2 ^ 64 := Nat.mul_le_mul_right _ hm
    have h121 : (2 : Nat) ^ 121 = 2 ^ 57 * 2 ^ 64 := by norm_num
    linarith
  have hrem0_lt : rem0 < 2 ^ (32 * (3 + 1)) := by
    have h14 := (u0.getReg .x14).isLt; have h13 := (u0.getReg .x13).isLt
    have h128 : (2 : Nat) ^ (32 * (3 + 1)) = 2 ^ 64 * 2 ^ 64 := by norm_num
    have h1 : ((u0.getReg .x14).toNat + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ h14
    dsimp only [rem0]; rw [h128]; linarith
  have hT0 : (135 * 0 + (wordAt a 192).toNat / 2 ^ 57) * 2 ^ (32 * (3 + 1)) + rem0 = T := by
    have hsplit : a.toNat = ((wordAt a 0).toNat + 2 ^ 64 * ((wordAt a 64).toNat % 2 ^ 57)) +
        ((wordAt a 192).toNat / 2 ^ 57 * 2 ^ 128 + rem0) * 2 ^ 121 := by
      have hd3 := (Nat.div_add_mod (wordAt a 192).toNat (2 ^ 57)).symm
      have hd2 := (Nat.div_add_mod (wordAt a 128).toNat (2 ^ 57)).symm
      have hd1 := (Nat.div_add_mod (wordAt a 64).toNat (2 ^ 57)).symm
      dsimp only [rem0]; rw [hu0_14, hu0_13, ← ha_eq]; linarith
    dsimp only [T]
    rw [hsplit, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlo121_lt, Nat.zero_add]
    ring
  obtain ⟨r1v, q1v, rem1v, u1, st1, p1, u1_5, u1_6, u1_7, hr1, hq1, hrem1, hp1, hT1, r1, m1⟩ :=
    div32Step (m := 3) (by decide) (by omega) (by decide) hrem0_lt rfl rfl hu0_6 rfl (by simp [rem0]) hT0
  obtain ⟨r2v, q2v, rem2v, u2, st2, p2, u2_5, u2_6, u2_7, hr2, hq2, hrem2, hp2, hT2, r2, m2⟩ :=
    div32Step (m := 2) (by decide) hr1 hq1 hrem1 p1 u1_5 u1_6 u1_7 hp1 hT1
  obtain ⟨r3v, q3v, rem3v, u3, st3, p3, u3_5, u3_6, u3_7, hr3, hq3, hrem3, hp3, hT3, r3, m3⟩ :=
    div32Step (m := 1) (by decide) hr2 hq2 hrem2 p2 u2_5 u2_6 u2_7 hp2 hT2
  obtain ⟨r4v, q4v, rem4v, u4, st4, p4, -, u4_6, u4_7, hr4, -, hrem4, hp4, hT4, r4, m4⟩ :=
    div32Step (m := 0) (by decide) hr3 hq3 hrem3 p3 u3_5 u3_6 u3_7 hp3 hT3
  have r14 : RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x28] u0 u4 :=
    ((r1.trans r2 (fun _ h => h) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)).trans r4 (fun _ h => h) (fun _ h => h)
  have m14 : ∀ b, u4.getMem b = u0.getMem b := fun b => (m4 b).trans ((m3 b).trans ((m2 b).trans (m1 b)))
  have st5 := vblk 25 2 vsrTail rfl (by decide) u4 p4 (by simp [Result.obligs, vsrTail.res, Oblig.all])
  set u5 := vsrTail.res.toState u4 with hu5
  have r5 : RegsPreserved [.x5] u4 u5 := resRegs rfl u4
  have m5 : ∀ b, u5.getMem b = u4.getMem b := resMem rfl u4
  obtain ⟨t, st6, tpc, t10, t11, t12, r6, m6⟩ :=
    houtNodeRem_specV codeAt_VF_hout_nodem u5 rfl rfl
  have rAll : RegsPreserved subWorkV s t :=
    joinSubV (joinSubV (r0.mono (by decide)) (r14.mono (by decide))) (joinSubV (r5.mono (by decide)) (r6.mono (by decide)))
  have mAll : ∀ b, t.getMem b = s.getMem b := fun b => (m6 b).trans ((m5 b).trans ((m14 b).trans (m0 b)))
  have hrem40 : rem4v = 0 := by simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at hrem4; exact hrem4
  have hT4' : 135 * q4v + r4v = T := by simp only [hrem40, Nat.mul_zero, pow_zero, Nat.mul_one, Nat.add_zero] at hT4; exact hT4
  have hp4' : (u4.getReg .x14).toNat * 2 ^ 64 + (u4.getReg .x13).toNat = q4v := by
    simp only [hrem40, Nat.zero_mul, Nat.zero_add] at hp4; exact hp4
  have hq_nat : (u4.getReg .x13).toNat + 2 ^ 64 * (u4.getReg .x14).toNat = a.toNat / CHAIN_RADIX := by
    rw [show CHAIN_RADIX = 2 ^ 121 * 135 by decide, ← Nat.div_div_eq_div_mul]
    have hq : T / 135 = q4v := by
      rw [← hT4', Nat.mul_add_div (by decide : 0 < 135), Nat.div_eq_of_lt hr4, Nat.add_zero]
    dsimp only [T] at hq; linarith
  have hr_nat : (u4.getReg .x6).toNat = T % 135 := by
    rw [u4_6, bv_ofNat_toNat_of_lt (by omega), ← hT4', Nat.mul_add_mod, Nat.mod_eq_of_lt hr4]
  have hq_trio : (⟨u4.getReg .x13, u4.getReg .x14, 0#64⟩ : Trio) = rq a := by
    apply val_inj
    have hsm := (sm_red a).2.1
    rw [hsm]; unfold mergeQuot val; simp only [BitVec.reduceToNat, Nat.mul_zero, Nat.add_zero]; exact hq_nat
  have h13_eq : t.getReg .x13 = (rq a).l :=
    ((r6 .x13 (by decide)).trans (r5 .x13 (by decide))).trans (congrArg Trio.l hq_trio)
  have h14_eq : t.getReg .x14 = (rq a).m :=
    ((r6 .x14 (by decide)).trans (r5 .x14 (by decide))).trans (congrArg Trio.m hq_trio)
  refine ⟨t, Steps.of_eq ((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6) rfl rfl,
    by rw [tpc, r5 .x1 (by decide), r14 .x1 (by decide), r0 .x1 (by decide)],
    rAll, mAll, ?_, h13_eq, h14_eq⟩
  apply val_inj
  have hrx : val (rx a) = a.toNat % CHAIN_RADIX := by rw [(sm_red a).1, val_limbs, mergeNodeOf_toNat]
  rw [hrx]
  have hu5_10 : u5.getReg .x10 = wordAt a 0 := (r5 .x10 (by decide)).trans ((r14 .x10 (by decide)).trans h10)
  have hu5_11 : u5.getReg .x11 = wordAt a 64 := (r5 .x11 (by decide)).trans ((r14 .x11 (by decide)).trans h11)
  have hu5_6 : u5.getReg .x6 = u4.getReg .x6 := r5 .x6 (by decide)
  have habc : abc t = finish (u5.getReg .x10) (u5.getReg .x11) (rem (u5.getReg .x6)) := by
    simp only [abc, finish, rem, t10, t11, t12]
  rw [habc, finish_val, remN, hu5_10, hu5_11, hu5_6, hr_nat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
  have hmod_eq : a.toNat % CHAIN_RADIX = a.toNat % 2 ^ 121 + (T % 135) * 2 ^ 121 := by
    have hcr : CHAIN_RADIX = 2 ^ 121 * 135 := by decide
    have h1 := (Nat.div_add_mod a.toNat (2 ^ 121)).symm
    have h2 := (Nat.div_add_mod T 135).symm
    have hlt : a.toNat % 2 ^ 121 + T % 135 * 2 ^ 121 < 2 ^ 121 * 135 := by
      have hm1 := Nat.mod_lt a.toNat (by positivity : 0 < 2 ^ 121)
      have hm2 := Nat.mod_lt T (by decide : 0 < 135)
      have h3 : (T % 135 + 1) * 2 ^ 121 ≤ 135 * 2 ^ 121 := Nat.mul_le_mul_right _ hm2
      linarith
    have hsp : a.toNat = (a.toNat % 2 ^ 121 + T % 135 * 2 ^ 121) + (T / 135) * (2 ^ 121 * 135) := by
      dsimp only [T] at h2 ⊢; linarith
    conv_lhs => rw [hcr, hsp]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have hlo121 : (wordAt a 0).toNat + (wordAt a 64).toNat % 2 ^ 57 * 2 ^ 64 = a.toNat % 2 ^ 121 := by
    have hsp : a.toNat = ((wordAt a 0).toNat + 2 ^ 64 * ((wordAt a 64).toNat % 2 ^ 57)) +
        ((wordAt a 64).toNat / 2 ^ 57 + (wordAt a 128).toNat * 2 ^ 7 + (wordAt a 192).toNat * 2 ^ 71) * 2 ^ 121 := by
      have hd1 := (Nat.div_add_mod (wordAt a 64).toNat (2 ^ 57)).symm
      rw [← ha_eq]; linarith
    rw [hsp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo121_lt]; ring
  linarith

theorem redTailRunV {s : MachineState} (pc : s.pc = 0x20a8#64) :
    ∃ t, Steps verifyImage s 11 14 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved workV s t ∧ (∀ b, t.getMem b = s.getMem b) ∧
      abc t = finish (s.getReg .x10) (s.getReg .x11) (rem (s.getReg .x6)) := by
  have st1 := vblk 25 2 vsrTail rfl (by decide) s pc (by simp [Result.obligs, vsrTail.res, Oblig.all])
  set u := vsrTail.res.toState s with hu
  have ru : RegsPreserved [.x5] s u := resRegs rfl s
  have mu : ∀ b, u.getMem b = s.getMem b := resMem rfl s
  have u6 : u.getReg .x6 = s.getReg .x6 := ru .x6 (by decide)
  obtain ⟨t, st2, tpc, t10, t11, t12, rt, mt⟩ :=
    houtNodeRem_specV codeAt_VF_hout_nodem u rfl rfl
  refine ⟨t, Steps.of_eq (st1.trans st2) rfl rfl, by rw [tpc, ru .x1 (by decide)],
    ru.trans rt (by decide) (by decide), fun b => (mt b).trans (mu b), ?_⟩
  simp only [abc, finish, rem, t10, t11, t12, u6, ru .x10 (by decide), ru .x11 (by decide)]

theorem add3RunV {s : MachineState} (pc : s.pc = 0x20b0#64) :
    ∃ t, Steps verifyImage s 10 10 t ∧ t.pc = s.getReg .x28 &&& ~~~1#64 ∧
      RegsPreserved subWorkV s t ∧ (∀ b, t.getMem b = s.getMem b) ∧
      abc t = plus (abc s) (xyz s) := by
  have st := vblk 27 10 vsAdd3 rfl (by decide) s pc (by simp [Result.obligs, vsAdd3.res, Oblig.all])
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_⟩
  · simp only [Result.toState_pc, vsAdd3.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  · simp only [abc, xyz, plus, carry, Result.toState_getReg, vsAdd3.res, RegFile.get, E.eval, BinOp.eval]; rfl

theorem add2RunV {s : MachineState} (pc : s.pc = 0x20b4#64) :
    ∃ t, Steps verifyImage s 9 9 t ∧ t.pc = s.getReg .x28 &&& ~~~1#64 ∧
      RegsPreserved subWorkV s t ∧ (∀ b, t.getMem b = s.getMem b) ∧
      abc t = plus (abc s) ⟨s.getReg .x13, s.getReg .x14, 0#64⟩ := by
  have st := vblk 28 9 vsAdd2 rfl (by decide) s pc (by simp [Result.obligs, vsAdd2.res, Oblig.all])
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_⟩
  · simp only [Result.toState_pc, vsAdd2.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  · simp only [abc, plus, carry, Result.toState_getReg, vsAdd2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]; rfl

/-! ### Packet, lane synthesis, and merge dispatch -/

/-- The state needed when the merge returns to the climb. -/
structure Live (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Lv e r s where
  leaf : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)

variable {r : Nat} {s t : MachineState} {c : List Reg}

theorem Live.step (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside hashBufRange s t)
    (hc : ∀ i ∈ [Reg.x8, .x9, .x24, .x21, .x25, .x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ allClob := by decide) : Live e r t :=
  ⟨h.toLv.step hr hm (fun i hi => hc i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)) hg,
    (hr _ (hc _ (by simp))).trans h.leaf⟩

/-- Return point of `mergeRunV` is `bgs_verify_73` (`0x16e4#64`). -/
def Done (e : Env gd p) (r : Nat) (s : MachineState) (nd : Node) : Prop :=
  Live e r s ∧ s.pc = 0x16e4#64 ∧ NodeRegs s .x10 .x11 .x12 nd

def ask (gd : GoodDigest) (r ow : Nat) (q : Node × Node) :=
  hQuery (wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2)

structure PacketAt (gd : GoodDigest) (r ow : Nat) (q : Node × Node) (s : MachineState) : Prop where
  buf : ∀ j < 8, s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8*j)) =
    packet KIND_BGS_LEAF r (bgsWord1 gd.pos.nat 0 ow) (gd.ch.leaf r) 0 0 q.1 q.2 j

structure Args (gd : GoodDigest) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  hdr : s.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r (gd.ch.leaf r) 0 0 0
  l : NodeRegs s .x12 .x13 .x14 q.1
  h : NodeRegs s .x15 .x16 .x17 q.2

variable {ow ow' : Nat} {q : Node × Node}

theorem Args.step (h : Args gd r q s) (hr : RegsPreserved c s t)
    (hc : ∀ i ∈ [Reg.x10,.x12,.x13,.x14,.x15,.x16,.x17], i ∉ c := by decide) : Args gd r q t :=
  ⟨(hr _ (hc _ (by simp))).trans h.hdr, ⟨(hr _ (hc _ (by simp))).trans h.l.1,
    (hr _ (hc _ (by simp))).trans h.l.2.1, (hr _ (hc _ (by simp))).trans h.l.2.2⟩,
    ⟨(hr _ (hc _ (by simp))).trans h.h.1, (hr _ (hc _ (by simp))).trans h.h.2.1,
    (hr _ (hc _ (by simp))).trans h.h.2.2⟩⟩

theorem firstCall (pc : s.pc = VF_PC_hash_merge_m) (h : Live e r s) (arg : Args gd r q s)
    (word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 ow)) :
    Sim s (ask gd r ow q) 18 1 (fun t a => Live e r t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Raw t ADDR_HOUT a ∧ PacketAt gd r ow q t ∧ RegsPreserved hashMergeMClob s t) := by
  refine (hashMergeN_specV_full codeAt_VF_hash_merge_m s pc ((h.gp .x3 (by decide)).trans e.hgp)
    KIND_BGS_LEAF r _ _ 0 0 q.1 q.2 arg.hdr word arg.l.1 arg.l.2.1 arg.l.2.2 arg.h.1 arg.h.2.1 arg.h.2.2).conseq (by decide) ?_
  rintro t a c ⟨p, _, _, _, _, buf, _, m0, m1, m2, m3, hr, hm, rfl⟩ _
  exact ⟨⟨h.step hr hm, p, ⟨m0, m1, m2, m3⟩, ⟨buf⟩, hr⟩, by simp only [Cost]; constructor <;> omega⟩

private theorem secondCallGo (pc : s.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12))
    (h : Live e r s) (buf : PacketAt gd r ow q s) :
    Sim s (ask gd r ow q) 6 1 (fun t b => Live e r t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Raw t ADDR_HOUT b ∧ RegsPreserved hash64GoClob s t) := by
  have hh := hash64Go_specV codeAt_VF_hash_merge_m s pc ((h.gp .x3 (by decide)).trans e.hgp)
    (packet KIND_BGS_LEAF r (bgsWord1 gd.pos.nat 0 ow) (gd.ch.leaf r) 0 0 q.1 q.2) buf.buf
  refine hh.conseq le_rfl ?_
  rintro t b c ⟨p, _, _, _, _, m0, m1, m2, m3, hr, hm, rfl⟩ _
  have hm' : MemEqOutside hashBufRange s t := hm.mono fun a ha rng hrng => by
    simp only [List.mem_singleton] at hrng; subst hrng
    have := ha (0x1000, 0x1060) (by simp [hashBufRange]); omega
  exact ⟨⟨h.step hr hm', p, ⟨m0, m1, m2, m3⟩, hr⟩, by simp only [Cost]; constructor <;> omega⟩

theorem synthTailV (h : Live e r s) (pc : s.pc = 0x214c#64) {a b : BitVec 256} {j : Nat}
    (hb : Raw s ADDR_HOUT b)
    (h18 : s.getReg .x18 = (rx a).l) (h19 : s.getReg .x19 = (rx a).m) (h20 : s.getReg .x20 = (rx a).h)
    (h27 : s.getReg .x27 = if j = 1 then (rq a).m else (rq a).l)
    (h29 : s.getReg .x29 = if j = 1 then (1841#64 <<< 50) else (7#64 <<< 57)) :
    ∃ t, Steps verifyImage s 128 164 t ∧ Done e r t (smSyn (smA j) a b) := by
  have s3 : s.getReg .x3 = 0x1000#64 := (h.gp .x3 (by decide)).trans e.hgp
  have st0 := vblk 66 1 vSynRed2 rfl (by decide) s pc (by simp [Result.obligs, vSynRed2.res, Oblig.all])
  set s1 := vSynRed2.res.toState s with hs1
  have r1 : RegsPreserved [.x1] s s1 := resRegs rfl s
  have m1 : ∀ z, s1.getMem z = s.getMem z := resMem rfl s
  have s1_1 : s1.getReg .x1 = 0x2150#64 := rfl
  obtain ⟨s2, st1, p2, r2, m2, x2, q2l, q2m⟩ :=
    redRunV (s := s1) rfl ((r1 .x3 (by decide)).trans s3) ⟨(m1 _).trans hb.w0, (m1 _).trans hb.w1, (m1 _).trans hb.w2, (m1 _).trans hb.w3⟩
  rw [s1_1] at p2
  have st2 := vblk 67 1 vSynAcc1 rfl (by decide) s2 (p2.trans rfl) (by simp [Result.obligs, vSynAcc1.res, Oblig.all])
  set s3' := vSynAcc1.res.toState s2 with hs3'
  have r3 : RegsPreserved [.x28] s2 s3' := resRegs rfl s2
  have s3_28 : s3'.getReg .x28 = 0x2154#64 := rfl
  have s3_abc : abc s3' = rx b := by simp only [hs3', abc, Result.toState_getReg, vSynAcc1.res, RegFile.get, E.eval]; exact x2
  have s3_13 : s3'.getReg .x13 = (rq b).l := (r3 .x13 (by decide)).trans q2l
  have s3_14 : s3'.getReg .x14 = (rq b).m := (r3 .x14 (by decide)).trans q2m
  obtain ⟨s4, st3, p4, r4, m4, x4⟩ := add2RunV (s := s3') rfl
  rw [s3_28] at p4
  have x4' : abc s4 = plus (rx b) (rq b) := by rw [x4, s3_abc, s3_13, s3_14]; rfl
  have r14 : RegsPreserved subWorkV s s4 := joinSubV (joinSubV (r1.mono (by decide)) r2) (joinSubV (r3.mono (by decide)) r4)
  have m14 : ∀ z, s4.getMem z = s.getMem z := fun z => (m4 z).trans ((resMem rfl s2 z).trans ((m2 z).trans (m1 z)))
  have st4 := vblk 68 4 vSynAcc2 rfl (by decide) s4 (p4.trans rfl) (by simp [Result.obligs, vSynAcc2.res, Oblig.all])
  set s5 := vSynAcc2.res.toState s4 with hs5
  have r5 : RegsPreserved [.x13, .x14, .x15, .x28] s4 s5 := resRegs rfl s4
  have s5_28 : s5.getReg .x28 = 0x2164#64 := rfl
  have s5_abc : abc s5 = plus (rx b) (rq b) := by simp only [hs5, abc, Result.toState_getReg, vSynAcc2.res, RegFile.get, E.eval]; exact x4'
  have s5_xyz : xyz s5 = rx a := by
    simp only [hs5, xyz, Result.toState_getReg, vSynAcc2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero,
      (r14 .x18 (by decide)).trans h18, (r14 .x19 (by decide)).trans h19, (r14 .x20 (by decide)).trans h20]
  obtain ⟨s6, st5, p6, r6, m6, x6⟩ := add3RunV (s := s5) rfl
  rw [s5_28] at p6
  have x6' : abc s6 = accum a b := by rw [x6, s5_abc, s5_xyz]; rfl
  have r16 : RegsPreserved subWorkV s s6 := joinSubV r14 (joinSubV (r5.mono (by decide)) r6)
  have m16 : ∀ z, s6.getMem z = s.getMem z := fun z => (m6 z).trans ((resMem rfl s4 z).trans (m14 z))
  have st6 := vblk 72 5 vSynScale rfl (by decide) s6 (p6.trans rfl) (by simp [Result.obligs, vSynScale.res, Oblig.all])
  set s7 := vSynScale.res.toState s6 with hs7
  have r7 : RegsPreserved workV s6 s7 := resRegs rfl s6
  have s7_28 : s7.getReg .x28 = 0x2178#64 := rfl
  have s7_abc : abc s7 = accum a b := by simp only [hs7, abc, Result.toState_getReg, vSynScale.res, RegFile.get, E.eval]; exact x6'
  have s7_xyz : xyz s7 = offset j (rq a) := by
    have g27 := (r16 .x27 (by decide)).trans h27
    have g29 := (r16 .x29 (by decide)).trans h29
    have ef : xyz s7 = folded (s6.getReg .x27) (s6.getReg .x29) := by
      simp only [hs7, xyz, folded, carry, Result.toState_getReg, vSynScale.res,
        RegFile.get, E.eval, BinOp.eval]
      rfl
    rw [ef, g27, g29]
    unfold offset
    split_ifs <;> exact folded_eq _ _ _ _ _ (by decide) (by decide)
  obtain ⟨s8, st7, p8, r8, m8, x8⟩ := add3RunV (s := s7) rfl
  rw [s7_28] at p8
  have x8' : abc s8 = plus (accum a b) (offset j (rq a)) := by rw [x8, s7_abc, s7_xyz]
  have st8 := vblk 77 4 vSynFin rfl (by decide) s8 (p8.trans rfl) (by simp [Result.obligs, vSynFin.res, Oblig.all])
  set s9 := vSynFin.res.toState s8 with hs9
  have r9 : RegsPreserved workV s8 s9 := resRegs rfl s8
  have s9_1 : s9.getReg .x1 = 0x2188#64 := rfl
  have s9_10 : s9.getReg .x10 = (plus (accum a b) (offset j (rq a))).l := by rw [← x8']; rfl
  have s9_11 : s9.getReg .x11 = (plus (accum a b) (offset j (rq a))).m := by rw [← x8']; rfl
  have s9_6 : s9.getReg .x6 = ((plus (accum a b) (offset j (rq a))).h <<< 7) ||| ((plus (accum a b) (offset j (rq a))).m >>> 57) := by
    rw [← x8']; simp only [hs9, abc, Result.toState_getReg, vSynFin.res, RegFile.get, E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
  obtain ⟨s10, st9, p10, r10, m10, x10⟩ := redTailRunV (s := s9) rfl
  rw [s9_1] at p10
  have st10 := vblk 81 1 vSynRet rfl (by decide) s10 (p10.trans rfl) (by simp [Result.obligs, vSynRet.res, Oblig.all])
  set t := vSynRet.res.toState s10 with ht
  have rAll : RegsPreserved workV s t :=
    joinV (joinV (joinV (joinV (r16.mono (by decide)) (joinV r7 (r8.mono (by decide)))) r9) r10) (resRegs rfl s10)
  have mAll : ∀ z, t.getMem z = s.getMem z := fun z =>
    (resMem rfl s10 z).trans ((m10 z).trans ((resMem rfl s8 z).trans ((m8 z).trans ((resMem rfl s6 z).trans (m16 z)))))
  refine ⟨t, Steps.of_eq ((((((((((st0.trans st1).trans st2).trans st3).trans st4).trans st5).trans st6).trans st7).trans st8).trans st9).trans st10) rfl rfl,
    h.step rAll (memAll mAll), rfl, toNode ?_⟩
  rw [← sm_syn]
  have hret : abc t = abc s10 := rfl
  rw [hret, x10, s9_10, s9_11, s9_6]; rfl

/-- Keeping bit eight selects the correct octet when two groups share a child at round 1. -/
def base1 (ow : Nat) := ow % 32 + 256 * (ow / 256)

theorem base1_eq (ow lf j : Nat) (hl : lf < 16) :
    smOwnerAt 1 (smGroup 1 ow lf) j = base1 ow + 32 * j := by
  simp only [smOwnerAt, smGroup, if_true, CodeW.child, show CodeW.roundL 1 = 4 from rfl, base1]
  omega

theorem mask1 : ∀ ow < 512, (BitVec.ofNat 64 ow &&& 287#64) = BitVec.ofNat 64 (base1 ow) ∧
    ((BitVec.ofNat 64 ow >>> 5) &&& 7#64) = BitVec.ofNat 64 (smLaneAt 1 ow) := by decide +kernel

theorem smOwnerAt_ge2 {r ow lf j : Nat} (hr1 : r ≠ 1) (hr2 : 2 ≤ r) (hr14 : r < 14) (how : ow < 512) (hlf : lf < 8) :
    smOwnerAt r (smGroup r ow lf) j = ow % 64 + 64 * j := by
  have he : CodeW.roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr hr2, hr14]
  simp only [smOwnerAt, smGroup, if_neg hr1, Nat.add_zero, smOwner, CodeW.child, he]
  omega

theorem synthRunV (pc : s.pc = 0x20d8#64) (hr1 : 1 ≤ r) (hr14 : r < 14)
    {j : Nat} (hj : j < 3)
    (h : Live e r s) (arg : Args gd r q s)
    (x5 : s.getReg .x5 = 2#64) (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r))
    (x31 : s.getReg .x31 = BitVec.ofNat 64 j)
    (hjEq : j = smLaneAt r (gd.owner r)) :
    let g := smGroup r (gd.owner r) (gd.ch.leaf r)
    Sim s (do
      let a ← ask gd r (smOwnerAt r g (smFst j)) q
      let b ← ask gd r (smOwnerAt r g (smSnd j)) q
      pure (smSyn (smA j) a b)) 334 2 (Done e r) := by
  intro g
  have hb := smFst_snd j
  have how := owner_lt gd r
  have hStride : ∀ (str base : Nat),
      (r = 1 ∧ str = 32 ∧ base = base1 (gd.owner 1) ∨ r ≠ 1 ∧ str = 64 ∧ base = gd.owner r % 64) →
      gd.owner r = base + str * j ∧
      smOwnerAt r g (smFst j) = (if j = 2 then gd.owner r + 4 * str else base + 3 * str) ∧
      smOwnerAt r g (smSnd j) = (if j = 2 then gd.owner r + 5 * str else gd.owner r + 4 * str) ∧
      smOwnerAt r g (smFst j) < 2 ^ 16 ∧ smOwnerAt r g (smSnd j) < 2 ^ 16 := by
    rintro str base (⟨rfl, rfl, rfl⟩ | ⟨hne, rfl, rfl⟩)
    · have hl1 : gd.ch.leaf 1 < 16 := leaf_lt gd (r := 1) (by decide)
      have hj1 : j = (gd.owner 1 / 32) % 8 := by simpa [smLaneAt] using hjEq
      have h1 := base1_eq (gd.owner 1) (gd.ch.leaf 1) (smFst j) hl1
      have h2 := base1_eq (gd.owner 1) (gd.ch.leaf 1) (smSnd j) hl1
      change gd.owner 1 = base1 (gd.owner 1) + 32 * j ∧
        smOwnerAt 1 (smGroup 1 (gd.owner 1) (gd.ch.leaf 1)) (smFst j) = _ ∧
        smOwnerAt 1 (smGroup 1 (gd.owner 1) (gd.ch.leaf 1)) (smSnd j) = _ ∧
        smOwnerAt 1 (smGroup 1 (gd.owner 1) (gd.ch.leaf 1)) (smFst j) < 2 ^ 16 ∧
        smOwnerAt 1 (smGroup 1 (gd.owner 1) (gd.ch.leaf 1)) (smSnd j) < 2 ^ 16
      rw [h1, h2]; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> (simp only [base1, smFst, smSnd] at *; split_ifs at * <;> omega)
    · have he3 : CodeW.roundL r = 3 := by simp [CodeW.roundL, show ¬ r < 2 by omega, hr14]
      have hlf8 : gd.ch.leaf r < 8 := by have := leaf_lt gd (r := r) (by omega); rw [he3] at this; exact this
      have hj2 : j = gd.owner r / 64 := by simpa [smLaneAt, if_neg hne, smLane] using hjEq
      have h1 := smOwnerAt_ge2 hne (by omega) hr14 how hlf8 (j := smFst j)
      have h2 := smOwnerAt_ge2 hne (by omega) hr14 how hlf8 (j := smSnd j)
      change gd.owner r = gd.owner r % 64 + 64 * j ∧
        smOwnerAt r (smGroup r (gd.owner r) (gd.ch.leaf r)) (smFst j) = _ ∧
        smOwnerAt r (smGroup r (gd.owner r) (gd.ch.leaf r)) (smSnd j) = _ ∧
        smOwnerAt r (smGroup r (gd.owner r) (gd.ch.leaf r)) (smFst j) < 2 ^ 16 ∧
        smOwnerAt r (smGroup r (gd.owner r) (gd.ch.leaf r)) (smSnd j) < 2 ^ 16
      rw [h1, h2]; rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> (simp only [smFst, smSnd] at *; split_ifs at * <;> omega)
  -- Step A: words 37..41 -> set x6 = stride, x7 = base at 0x2100
  have stPA := vblk 37 3 vSynPairA rfl (by decide) s pc (by simp [Result.obligs, vSynPairA.res, Oblig.all])
  set pA := vSynPairA.res.toState s with hpA
  have rpA : RegsPreserved [.x6, .x7] s pA := resRegs rfl s
  have mpA : ∀ z, pA.getMem z = s.getMem z := resMem rfl s
  have pA_pc : pA.pc = if r = 1 then 0x20e4#64 else 0x20ec#64 := by
    simp only [hpA, Result.toState_pc, vSynPairA.res, E.eval, BinOp.eval, CmpOp.eval, h.x9, x5]
    clear * - hr1 hr14; revert r; decide +kernel
  have hPairBase : ∃ p0 k0 str base, k0 ≤ 5 ∧ Steps verifyImage s k0 k0 p0 ∧ p0.pc = 0x20ec#64 ∧
      RegsPreserved [.x6, .x7] s p0 ∧ (∀ z, p0.getMem z = s.getMem z) ∧
      (r = 1 ∧ str = 32 ∧ base = base1 (gd.owner 1) ∨ r ≠ 1 ∧ str = 64 ∧ base = gd.owner r % 64) ∧
      p0.getReg .x6 = BitVec.ofNat 64 str ∧ p0.getReg .x7 = BitVec.ofNat 64 base := by
    by_cases hreq : r = 1
    · subst hreq
      rw [if_pos rfl] at pA_pc
      have stR1 := vblk 40 2 vSynPairR1 rfl (by decide) pA pA_pc (by simp [Result.obligs, vSynPairR1.res, Oblig.all])
      set p0 := vSynPairR1.res.toState pA with hp0
      have rp0 : RegsPreserved [.x6, .x7] pA p0 := resRegs rfl pA
      refine ⟨p0, 5, 32, base1 (gd.owner 1), le_rfl, stPA.trans stR1, rfl,
        rpA.trans rp0 (fun _ h => h) (fun _ h => h),
        fun z => (resMem rfl pA z).trans (mpA z), Or.inl ⟨rfl, rfl, rfl⟩, rfl, ?_⟩
      simp only [hp0, Result.toState_getReg, vSynPairR1.res, RegFile.get, E.eval, BinOp.eval, (rpA .x22 (by decide)).trans x22]
      exact (mask1 _ how).1
    · rw [if_neg hreq] at pA_pc
      refine ⟨pA, 3, 64, gd.owner r % 64, by decide, stPA, pA_pc, rpA, mpA, Or.inr ⟨hreq, rfl, rfl⟩, rfl, ?_⟩
      simp only [hpA, Result.toState_getReg, vSynPairA.res, RegFile.get, E.eval, BinOp.eval, x22]
      rw [show (63#64 : Word) = BitVec.ofNat 64 (2 ^ 6 - 1) from rfl, bv_and_mask_eq _ 6 (by decide),
        bv_ofNat_toNat_of_lt (by omega)]; rfl
  obtain ⟨p0, k0, str, base, hk0, stP0, p0_pc, rp0, mp0, hCase, p0_6, p0_7⟩ := hPairBase
  obtain ⟨howEq, hFstEq, hSndEq, hf, hs⟩ := hStride str base hCase
  have hstr_lt : str ≤ 64 ∧ base < 512 := by
    rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · unfold base1; omega
    · omega
  have stPB := vblk 42 5 vSynPairB rfl (by decide) p0 p0_pc (by simp [Result.obligs, vSynPairB.res, Oblig.all])
  set pB := vSynPairB.res.toState p0 with hpB
  have rpB : RegsPreserved [.x7, .x26, .x28] p0 pB := resRegs rfl p0
  have mpB : ∀ z, pB.getMem z = p0.getMem z := resMem rfl p0
  have pB_shl : BitVec.ofNat 64 str <<< 2 = BitVec.ofNat 64 (4 * str) := by
    rw [bv_shl_ofNat_eq _ 2 (by decide) (by omega)]; congr 1; omega
  have pB_sub : BitVec.ofNat 64 (4 * str) - BitVec.ofNat 64 str = BitVec.ofNat 64 (3 * str) := by
    rw [bv_ofNat_sub (by omega) (by omega)]; congr 1; omega
  have pB_7 : pB.getReg .x7 = BitVec.ofNat 64 (base + 3 * str) := by
    simp only [hpB, Result.toState_getReg, vSynPairB.res, RegFile.get, E.eval, BinOp.eval, p0_6, p0_7,
      BitVec.reduceToNat, Nat.reduceMod, pB_shl, pB_sub, bv_ofNat_add]
  have pB_26 : pB.getReg .x26 = BitVec.ofNat 64 (gd.owner r + 4 * str) := by
    simp only [hpB, Result.toState_getReg, vSynPairB.res, RegFile.get, E.eval, BinOp.eval, p0_6,
      (rp0 .x22 (by decide)).trans x22, BitVec.reduceToNat, Nat.reduceMod, pB_shl, bv_ofNat_add]
  have pB_pc : pB.pc = if j = 2 then 0x2100#64 else 0x2108#64 := by
    simp only [hpB, Result.toState_pc, vSynPairB.res, E.eval, BinOp.eval, CmpOp.eval,
      (rp0 .x31 (by decide)).trans x31, (rp0 .x5 (by decide)).trans x5]
    clear * - hj; revert j; decide
  have hPairMid : ∃ p1 kp, kp ≤ 12 ∧ Steps verifyImage s kp kp p1 ∧ p1.pc = 0x2108#64 ∧
      RegsPreserved [.x6, .x7, .x26, .x28] s p1 ∧ (∀ z, p1.getMem z = s.getMem z) ∧
      p1.getReg .x7 = BitVec.ofNat 64 (smOwnerAt r g (smFst j)) ∧
      p1.getReg .x26 = BitVec.ofNat 64 (smOwnerAt r g (smSnd j)) := by
    by_cases hj2 : j = 2
    · rw [if_pos hj2] at pB_pc
      have stP2 := vblk 47 2 vSynPair2 rfl (by decide) pB pB_pc (by simp [Result.obligs, vSynPair2.res, Oblig.all])
      set p1 := vSynPair2.res.toState pB with hp1
      have rp2 : RegsPreserved [.x7, .x26] pB p1 := resRegs rfl pB
      refine ⟨p1, k0 + 5 + 2, by omega, (stP0.trans stPB).trans stP2, rfl,
        (rp0.trans rpB (by decide) (by decide)).trans rp2 (fun _ h => h) (by decide),
        fun z => (resMem rfl pB z).trans ((mpB z).trans (mp0 z)), ?_, ?_⟩
      · simp only [hp1, Result.toState_getReg, vSynPair2.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, pB_26]
        rw [hFstEq, if_pos hj2]
      · simp only [hp1, Result.toState_getReg, vSynPair2.res, RegFile.get, E.eval, BinOp.eval, pB_26, (rpB .x6 (by decide)).trans p0_6, bv_ofNat_add]
        rw [hSndEq, if_pos hj2]; congr 1; omega
    · rw [if_neg hj2] at pB_pc
      refine ⟨pB, k0 + 5, by omega, stP0.trans stPB, pB_pc, rp0.trans rpB (by decide) (by decide),
        fun z => (mpB z).trans (mp0 z), by rw [pB_7, hFstEq, if_neg hj2], by rw [pB_26, hSndEq, if_neg hj2]⟩
  obtain ⟨p1, kp, hkp, stP1, p1_pc, rp1, mp1, p1_7, p1_26⟩ := hPairMid
  have stPEnd := vblk 49 3 vSynPairEnd rfl (by decide) p1 p1_pc (by simp [Result.obligs, vSynPairEnd.res, Oblig.all])
  set w := vSynPairEnd.res.toState p1 with hw
  have wrEnd : RegsPreserved [.x1, .x7, .x11] p1 w := resRegs rfl p1
  have wr : RegsPreserved [.x1, .x6, .x7, .x11, .x26, .x28] s w := rp1.trans wrEnd (by decide) (by decide)
  have wm : ∀ z, w.getMem z = s.getMem z := fun z => (resMem rfl p1 z).trans (mp1 z)
  have wl := h.step wr (memAll wm)
  have w1 : w.getReg .x1 = 0x2114#64 := rfl
  have w31 : w.getReg .x31 = BitVec.ofNat 64 j := (wr .x31 (by decide)).trans x31
  have w11 : w.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (smOwnerAt r g (smFst j))) := by
    simp only [hw, Result.toState_getReg, vSynPairEnd.res, RegFile.get, E.eval, BinOp.eval,
      (rp1 .x8 (by decide)).trans h.x8, p1_7, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 gd.pos.nat (smOwnerAt r g (smFst j)) (lt_trans (posNat_lt gd.pos) (by decide)) hf
  have w26 : w.getReg .x26 = BitVec.ofNat 64 (smOwnerAt r g (smSnd j)) := (wrEnd .x26 (by decide)).trans p1_26
  have wp : w.pc = VF_PC_hash_merge_m := rfl
  clear_value w
  refine Sim.mono (K := 15 + (18 + (1 + (99 + (1 + (4 + (11 + (4 + (6 + (168 + 0)))))))))) (B := 1 + (1 + 0)) ?_ (by decide) le_rfl (fun _ _ x => x)
  refine Sim.steps (stP1.trans stPEnd) 15 (by simp only [vSynPairEnd.res]; omega) (by simp only [vSynPairEnd.res]; omega) (Sim.bind (firstCall wp wl (arg.step wr) w11) ?_)
  rintro x1 a ⟨x1l, x1p, x1a, buf1, x1r⟩
  rw [w1] at x1p
  have x1_26 : x1.getReg .x26 = BitVec.ofNat 64 (smOwnerAt r g (smSnd j)) := (x1r .x26 (by decide)).trans w26
  have x1_31 : x1.getReg .x31 = BitVec.ofNat 64 j := (x1r .x31 (by decide)).trans w31
  have stR1 := vblk 52 1 vSynRed1 rfl (by decide) x1 (x1p.trans rfl) (by simp [Result.obligs, vSynRed1.res, Oblig.all])
  set x2 := vSynRed1.res.toState x1 with hx2
  have r_x2 : RegsPreserved [.x1] x1 x2 := resRegs rfl x1
  have m_x2 : ∀ z, x2.getMem z = x1.getMem z := resMem rfl x1
  have x2l := x1l.step r_x2 (memAll m_x2)
  have x2_1 : x2.getReg .x1 = 0x2118#64 := rfl
  obtain ⟨x3, stRed1, x3p, r_x3, m_x3, x3abc, x3_13, x3_14⟩ :=
    redRunV (s := x2) rfl ((x2l.gp .x3 (by decide)).trans e.hgp)
      ⟨(m_x2 _).trans x1a.w0, (m_x2 _).trans x1a.w1, (m_x2 _).trans x1a.w2, (m_x2 _).trans x1a.w3⟩
  rw [x2_1] at x3p
  have x3l := x2l.step r_x3 (memAll m_x3)
  have stM1 := vblk 53 1 vSynMv18 rfl (by decide) x3 (x3p.trans rfl) (by simp [Result.obligs, vSynMv18.res, Oblig.all])
  set x4 := vSynMv18.res.toState x3 with hx4
  have r_x4 : RegsPreserved [.x29] x3 x4 := resRegs rfl x3
  have m_x4 : ∀ z, x4.getMem z = x3.getMem z := resMem rfl x3
  have x4_29 : x4.getReg .x29 = 0x211c#64 := rfl
  obtain ⟨x5, stMv, x5p, x5n, r_x5, m_x5⟩ := vf_mv18_spec x4 rfl (mergeNodeOf a)
    ⟨by rw [r_x4 .x10 (by decide)]; exact (congrArg Trio.l (x3abc.trans (sm_red a).1)),
     by rw [r_x4 .x11 (by decide)]; exact (congrArg Trio.m (x3abc.trans (sm_red a).1)),
     by rw [r_x4 .x12 (by decide)]; exact (congrArg Trio.h (x3abc.trans (sm_red a).1))⟩
  rw [x4_29] at x5p
  have x5l := (x3l.step r_x4 (memAll m_x4)).step r_x5 (memAll m_x5)
  have x5_18 : x5.getReg .x18 = (rx a).l := x5n.1.trans (congrArg Trio.l (sm_red a).1).symm
  have x5_19 : x5.getReg .x19 = (rx a).m := x5n.2.1.trans (congrArg Trio.m (sm_red a).1).symm
  have x5_20 : x5.getReg .x20 = (rx a).h := x5n.2.2.trans (congrArg Trio.h (sm_red a).1).symm
  have x5_13 : x5.getReg .x13 = (rq a).l := (r_x5 .x13 (by decide)).trans ((r_x4 .x13 (by decide)).trans x3_13)
  have x5_14 : x5.getReg .x14 = (rq a).m := (r_x5 .x14 (by decide)).trans ((r_x4 .x14 (by decide)).trans x3_14)
  have x5_26 : x5.getReg .x26 = BitVec.ofNat 64 (smOwnerAt r g (smSnd j)) :=
    (r_x5 .x26 (by decide)).trans ((r_x4 .x26 (by decide)).trans ((r_x3 .x26 (by decide)).trans ((r_x2 .x26 (by decide)).trans x1_26)))
  have x5_31 : x5.getReg .x31 = BitVec.ofNat 64 j :=
    (r_x5 .x31 (by decide)).trans ((r_x4 .x31 (by decide)).trans ((r_x3 .x31 (by decide)).trans ((r_x2 .x31 (by decide)).trans x1_31)))
  have m_x5' : ∀ z, x5.getMem z = x1.getMem z := fun z => (m_x5 z).trans ((m_x4 z).trans ((m_x3 z).trans (m_x2 z)))
  have hSel : ∃ x6 k c, k ≤ 11 ∧ c ≤ 11 ∧ Steps verifyImage x5 k c x6 ∧ x6.pc = 0x213c#64 ∧
      Live e r x6 ∧ (∀ z, x6.getMem z = x5.getMem z) ∧
      x6.getReg .x18 = (rx a).l ∧ x6.getReg .x19 = (rx a).m ∧ x6.getReg .x20 = (rx a).h ∧
      x6.getReg .x26 = BitVec.ofNat 64 (smOwnerAt r g (smSnd j)) ∧
      x6.getReg .x27 = (if j = 1 then (rq a).m else (rq a).l) ∧
      x6.getReg .x29 = (if j = 1 then (1841#64 <<< 50) else (7#64 <<< 57)) := by
    have stS0 := vblk 54 5 vSynSel0 rfl (by decide) x5 (x5p.trans rfl) (by simp [Result.obligs, vSynSel0.res, Oblig.all])
    set u0 := vSynSel0.res.toState x5 with hu0
    have ru0 : RegsPreserved [.x5, .x27, .x29, .x30] x5 u0 := resRegs rfl x5
    have mu0 : ∀ z, u0.getMem z = x5.getMem z := resMem rfl x5
    have u0p : u0.pc = if j = 1 then 0x2130#64 else 0x213c#64 := by
      simp only [hu0, Result.toState_pc, vSynSel0.res, E.eval, BinOp.eval, CmpOp.eval, x5_31]
      clear * - hj; revert j; decide
    have u0_27 : u0.getReg .x27 = (rq a).l := by
      simp only [hu0, Result.toState_getReg, vSynSel0.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, x5_13]
    have u0_29 : u0.getReg .x29 = (7#64 <<< 57) := rfl
    by_cases hj1 : j = 1
    · rw [if_pos hj1] at u0p
      have stS1 := vblk 59 3 vSynSel1 rfl (by decide) u0 u0p (by simp [Result.obligs, vSynSel1.res, Oblig.all])
      set u1 := vSynSel1.res.toState u0 with hu1
      have ru1 : RegsPreserved [.x27, .x29, .x30] u0 u1 := resRegs rfl u0
      have mu1 : ∀ z, u1.getMem z = u0.getMem z := resMem rfl u0
      have r01 : RegsPreserved [.x5, .x27, .x29, .x30] x5 u1 := ru0.trans ru1 (by decide) (by decide)
      refine ⟨u1, 8, 8, by decide, by decide, Steps.of_eq (stS0.trans stS1) rfl rfl, rfl,
        x5l.step r01 (memAll fun z => (mu1 z).trans (mu0 z)), fun z => (mu1 z).trans (mu0 z),
        (r01 .x18 (by decide)).trans x5_18, (r01 .x19 (by decide)).trans x5_19, (r01 .x20 (by decide)).trans x5_20,
        (r01 .x26 (by decide)).trans x5_26, ?_, ?_⟩
      · rw [if_pos hj1]; simp only [hu1, Result.toState_getReg, vSynSel1.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero, (ru0 .x14 (by decide)).trans x5_14]
      · rw [if_pos hj1]; rfl
    · rw [if_neg hj1] at u0p
      refine ⟨u0, 5, 5, by decide, by decide, stS0, u0p, x5l.step ru0 (memAll mu0), mu0,
        (ru0 .x18 (by decide)).trans x5_18, (ru0 .x19 (by decide)).trans x5_19, (ru0 .x20 (by decide)).trans x5_20,
        (ru0 .x26 (by decide)).trans x5_26, by rw [if_neg hj1]; exact u0_27, by rw [if_neg hj1]; exact u0_29⟩
  obtain ⟨x6, ks, cs, hks, hcs, stSel, x6p, x6l, m_x6, x6_18, x6_19, x6_20, x6_26, x6_27, x6_29⟩ := hSel
  have x6_3 : x6.getReg .x3 = 0x1000#64 := (x6l.gp .x3 (by decide)).trans e.hgp
  have stH2 := vblk 62 4 vSynH2 rfl (by decide) x6 x6p (by
    simp only [Result.obligs, vSynH2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x6_3]; decide)
  set x7 := vSynH2.res.toState x6 with hx7
  have r_x7 : RegsPreserved [.x1, .x26] x6 x7 := resRegs rfl x6
  have m_x7 : MemEqOutside hashBufRange x6 x7 := by
    intro z hz
    have h0 := hz (0x1000, 0x1060) (by simp [hashBufRange])
    rw [hx7, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [vSynH2.res, List.mem_singleton] at hkv; subst hkv
    simp only [Addr.eval, E.eval, x6_3]; intro heq; have := congrArg BitVec.toNat heq; simp at this; omega
  have x7l := x6l.step r_x7 m_x7
  have x7_1 : x7.getReg .x1 = 0x214c#64 := rfl
  have x7p : x7.pc = VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12) := rfl
  have buf2 : PacketAt gd r (smOwnerAt r g (smSnd j)) q x7 := by
    constructor; intro i hi
    have hw1 := word1 gd.pos.nat (smOwnerAt r g (smSnd j)) (lt_trans (posNat_lt gd.pos) (by decide)) hs
    rw [hx7, Result.toState_getMem]
    simp only [vSynH2.res, memEval, Addr.eval, E.eval, BinOp.eval, x6_3, x6l.x8, x6_26, BitVec.reduceToNat, Nat.reduceMod, hw1,
      show ADDR_HBUF = 0x1000#64 from rfl, BitVec.add_right_inj]
    have hi1 : BitVec.ofNat 64 (8 * i) = 8#64 ↔ i = 1 := by clear * - hi; revert i; decide
    simp only [hi1, m_x6, m_x5', buf1.buf i hi, packet]
    split_ifs <;> first | rfl | omega
  refine Sim.steps stR1 1 le_rfl le_rfl (Sim.steps stRed1 99 (by decide) (by decide)
    (Sim.steps stM1 1 le_rfl le_rfl (Sim.steps stMv 4 le_rfl le_rfl
      (Sim.steps stSel 11 hks hcs (Sim.steps stH2 4 le_rfl le_rfl (Sim.bind (secondCallGo x7p x7l buf2) ?_))))))
  rintro x8 b ⟨x8l, x8p, x8b, x8r⟩
  rw [x7_1] at x8p
  obtain ⟨t, stT, done⟩ := synthTailV x8l (x8p.trans rfl) x8b
    ((x8r .x18 (by decide)).trans ((r_x7 .x18 (by decide)).trans x6_18))
    ((x8r .x19 (by decide)).trans ((r_x7 .x19 (by decide)).trans x6_19))
    ((x8r .x20 (by decide)).trans ((r_x7 .x20 (by decide)).trans x6_20))
    ((x8r .x27 (by decide)).trans ((r_x7 .x27 (by decide)).trans x6_27))
    ((x8r .x29 (by decide)).trans ((r_x7 .x29 (by decide)).trans x6_29))
  exact Sim.steps stT 168 (by decide) (by decide) (Sim.pure done)

structure Ready (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  live : Live e r s
  arg : Args gd r q s
  word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  ow : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)

def prepRegs : List Reg := [.x1,.x5,.x6,.x7,.x28,.x31]
theorem Ready.step (h : Ready e r q s) (hr : RegsPreserved prepRegs s t) (hm : ∀ a, t.getMem a = s.getMem a) :
    Ready e r q t :=
  ⟨h.live.step hr (memAll hm), h.arg.step hr, (hr _ (by decide)).trans h.word, (hr _ (by decide)).trans h.ow⟩

theorem plainRunV (pc : s.pc = 0x16d8#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (chainNodeOf ans)) 36 1 (Done e r) := by
  have st := blk 73 1 vOldCall rfl (by decide) s pc (by simp [Result.obligs, vOldCall.res, Oblig.all])
  set v := vOldCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x16dc#64 := rfl
  have vp : v.pc = VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (18 + (2 + (15 + 0)))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,_,_⟩
  rw [v1] at wp
  have st2 := blk 74 2 vOldNode rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, vOldNode.res, Oblig.all])
  set x := vOldNode.res.toState w
  have xr : RegsPreserved [.x1, .x5] w x := resRegs rfl w
  have xm : ∀ z, x.getMem z = w.getMem z := resMem rfl w
  have xl := wl.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x16e4#64 := rfl
  have x5 : x.getReg .x5 = 7#64 := rfl
  have xm0 : x.getMem ADDR_HOUT = wordAt a 0 := (xm _).trans wa.w0
  have xm1 : x.getMem (ADDR_HOUT + 8#64) = wordAt a 64 := (xm _).trans wa.w1
  have xm2 : x.getMem (ADDR_HOUT + 16#64) = wordAt a 128 := (xm _).trans wa.w2
  obtain ⟨y, st3, yp, y1, y2, y3, yr, ym⟩ :=
    houtCore_chain_specV codeAt_VF_hout_nodem x rfl ((xl.gp .x3 (by decide)).trans e.hgp) x5 a xm0 xm1 xm2
  rw [x1] at yp
  exact Sim.steps st2 2 le_rfl le_rfl (Sim.steps st3 15 (by decide) le_rfl
    (Sim.pure ⟨xl.step yr (memAll ym), yp.trans rfl, y1, y2, y3⟩))

theorem rawRunV (pc : s.pc = 0x16cc#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (mergeNodeOf ans)) 120 1 (Done e r) := by
  have st := blk 70 1 vRawCall rfl (by decide) s pc (by simp [Result.obligs, vRawCall.res, Oblig.all])
  set v := vRawCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x16d0#64 := rfl
  have vp : v.pc = VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (18 + (1 + (99 + (1 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,_,_⟩
  rw [v1] at wp
  have st1 := blk 71 1 vRawRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, vRawRed.res, Oblig.all])
  set x := vRawRed.res.toState w
  have xr : RegsPreserved [.x1] w x := resRegs rfl w
  have xm : ∀ z, x.getMem z = w.getMem z := resMem rfl w
  have xl := wl.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x16d4#64 := rfl
  obtain ⟨y, st2, yp, yr, ym, yx, _, _⟩ := redRunV (s := x) rfl ((xl.gp .x3 (by decide)).trans e.hgp)
    ⟨(xm _).trans wa.w0, (xm _).trans wa.w1, (xm _).trans wa.w2, (xm _).trans wa.w3⟩
  rw [x1] at yp
  have st3 := blk 72 1 vRawRet rfl (by decide) y (yp.trans rfl) (by simp [Result.obligs, vRawRet.res, Oblig.all])
  have tr : RegsPreserved [] y (vRawRet.res.toState y) := resRegs rfl y
  have tl := (xl.step yr (memAll ym)).step tr (memAll (resMem rfl y))
  exact Sim.steps st1 1 le_rfl le_rfl (Sim.steps st2 99 (by decide) (by decide) (Sim.steps st3 1 le_rfl le_rfl
    (Sim.pure ⟨tl, rfl, toNode (yx.trans (sm_red a).1)⟩)))

theorem childBits (gd : GoodDigest) (r : Nat) (hl : 2 ≤ r) (hh : r < 14) :
    let ow := gd.owner r
    let lf := gd.ch.leaf r
    ((BitVec.ofNat 64 ow <<< 3 ||| BitVec.ofNat 64 lf) &&& 511#64) = BitVec.ofNat 64 (child r ow lf) ∧
      child r ow lf / 8 = ow % 64 := by
  have he : roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr hl, hh]
  have hw := owner_lt gd r
  have hf := leaf_lt gd (r := r) (by omega)
  rw [he] at hf
  dsimp only [CodeW.child]
  rw [he, BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega),
    show (511#64 : Word) = BitVec.ofNat 64 (2^9-1) from rfl, bv_and_mask_eq _ _ (by decide),
    bv_ofNat_toNat_of_lt (by omega)]
  constructor
  · congr 1; omega
  · omega

private theorem childOctal (ow lf : Nat) (how : ow < 512) (hlf : lf < 8) :
    let tc := (ow * 8 + lf) % 512
    (BitVec.ofNat 64 ow >>> 3) &&& 7#64 = BitVec.ofNat 64 tc >>> 6 ∧
    BitVec.ofNat 64 ow &&& 7#64 = (BitVec.ofNat 64 tc >>> 3) &&& 7#64 ∧
    BitVec.ofNat 64 lf = BitVec.ofNat 64 tc &&& 7#64 := by
  have h7 : (7#64 : Word).toNat = 2 ^ 3 - 1 := rfl
  have how64 : ow < 2 ^ 64 := by omega
  have hlf64 : lf < 2 ^ 64 := by omega
  have htc64 : (ow * 8 + lf) % 512 < 2 ^ 64 := by omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  all_goals
    simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, h7,
      bv_ofNat_toNat_of_lt how64, bv_ofNat_toNat_of_lt hlf64, bv_ofNat_toNat_of_lt htc64,
      Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
    omega

theorem dispatchV (hr : r < 14) (pc : s.pc = 0x1680#64) (h : Ready e r q s) :
    ∃ t k, k ≤ (if 1 ≤ r ∧ r < 14 then 18 else 1) ∧ Steps verifyImage s k k t ∧ Ready e r q t ∧
      (1 ≤ r → t.getReg .x5 = 2#64) ∧
      (smMasked r (child r (gd.owner r) (gd.ch.leaf r)) = true → t.getReg .x31 = BitVec.ofNat 64 (smLaneAt r (gd.owner r))) ∧
      t.pc = if smMasked r (child r (gd.owner r) (gd.ch.leaf r)) then 0x16c8#64 else 0x16d8#64 := by
  have st0a := blk 51 1 vm0a rfl (by decide) s pc (by simp [Result.obligs, vm0a.res, Oblig.all])
  set u0 := vm0a.res.toState s with hu0
  have ur0 : RegsPreserved prepRegs s u0 := resRegs rfl s
  have um0 : ∀ a, u0.getMem a = s.getMem a := resMem rfl s
  have uh0 := h.step ur0 um0
  have u0p : u0.pc = if r = 0 then 0x16d8#64 else 0x1684#64 := by
    simp only [hu0, Result.toState_pc, vm0a.res, E.eval, BinOp.eval, CmpOp.eval, h.live.x9]
    clear * - hr; revert r; decide +kernel
  by_cases hr0 : r = 0
  · subst hr0
    rw [if_pos rfl] at u0p
    have hsm : smMasked 0 (child 0 (gd.owner 0) (gd.ch.leaf 0)) = false := by simp [smMasked]
    exact ⟨u0, 1, by simp, st0a, uh0, fun h1 => absurd h1 (by omega), fun hm => absurd hm (by simp [hsm]), by rw [hsm]; exact u0p⟩
  rw [if_neg hr0] at u0p
  have hr1 : 1 ≤ r := by omega
  have st0b := blk 52 4 vm0b rfl (by decide) u0 u0p (by simp [Result.obligs, vm0b.res, Oblig.all])
  set u := vm0b.res.toState u0 with hu
  have ur : RegsPreserved prepRegs u0 u := resRegs rfl u0
  have um : ∀ a, u.getMem a = u0.getMem a := resMem rfl u0
  have uh := uh0.step ur um
  have u5 : u.getReg .x5 = 2#64 := rfl
  have u31 : u.getReg .x31 = BitVec.ofNat 64 (smLaneAt 1 (gd.owner r)) := by
    simp only [hu, Result.toState_getReg, vm0b.res, RegFile.get, E.eval, BinOp.eval, uh0.ow]
    exact (mask1 _ (owner_lt gd r)).2
  have up : u.pc = if r = 1 then 0x16c8#64 else 0x1694#64 := by
    simp only [hu, Result.toState_pc, vm0b.res, E.eval, BinOp.eval, CmpOp.eval, uh0.live.x9]
    clear * - hr hr0; revert r; decide +kernel
  by_cases hreq1 : r = 1
  · subst hreq1
    rw [if_pos rfl] at up
    have hsm : smMasked 1 (child 1 (gd.owner 1) (gd.ch.leaf 1)) = true := by simp [smMasked]
    exact ⟨u, 5, by simp, st0a.trans st0b, uh, fun _ => u5, fun _ => u31, by rw [hsm]; exact up⟩
  rw [if_neg hreq1] at up
  have mid : 2 ≤ r ∧ r < 14 := ⟨by omega, hr⟩
  have u9 : u.getReg .x9 = BitVec.ofNat 64 r := uh.live.x9
  clear_value u
  have st1 := blk 56 2 vm1 rfl (by decide) u up (by simp [Result.obligs, vm1.res, Oblig.all])
  set v := vm1.res.toState u with hv
  have vr : RegsPreserved [.x6] u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vh := uh.step (vr.mono (by decide)) vm
  have v5 : v.getReg .x5 = 2#64 := (vr .x5 (by decide)).trans u5
  have vp : v.pc = if smRest r < 2 then 0x16c4#64 else 0x169c#64 := by
    simp only [hv, Result.toState_pc, vm1.res, E.eval, BinOp.eval, CmpOp.eval, u9, u5]
    clear * - hr mid; revert r; decide +kernel
  have hsmEq : smMasked r (child r (gd.owner r) (gd.ch.leaf r)) = decide (smAhead (child r (gd.owner r) (gd.ch.leaf r)) (smRest r) < 2) := by
    simp [smMasked, mid.1, mid.2, show r ≠ 1 by omega]
  have finishMasked : ∀ (y : MachineState), y.pc = 0x16c4#64 → Ready e r q y → y.getReg .x5 = 2#64 →
      ∃ t, Steps verifyImage y 1 1 t ∧ Ready e r q t ∧ t.getReg .x5 = 2#64 ∧
        t.getReg .x31 = BitVec.ofNat 64 (smLaneAt r (gd.owner r)) ∧ t.pc = 0x16c8#64 := by
    intro y yp yh y5
    have stL := blk 68 1 vLane2 rfl (by decide) y yp (by simp [Result.obligs, vLane2.res, Oblig.all])
    set z := vLane2.res.toState y with hz
    have zr : RegsPreserved [.x31] y z := resRegs rfl y
    refine ⟨z, stL, yh.step (zr.mono (by decide)) (resMem rfl y), (zr .x5 (by decide)).trans y5, ?_, rfl⟩
    simp only [hz, Result.toState_getReg, vLane2.res, RegFile.get, E.eval, BinOp.eval, yh.ow,
      BitVec.reduceToNat, Nat.reduceMod, smLaneAt, if_neg hreq1, smLane]
    exact bv_shr_ofNat_eq _ 6 (lt_trans (owner_lt gd r) (by decide))
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    have hsm : smMasked r (child r (gd.owner r) (gd.ch.leaf r)) = true := by rw [hsmEq, decide_eq_true (maskFew _ _ few)]
    obtain ⟨t, stL, th, t5, t31, tp⟩ := finishMasked v vp vh v5
    exact ⟨t, 8, by simp [hr1, hr], ((st0a.trans st0b).trans st1).trans stL, th, fun _ => t5, fun _ => t31, by rw [hsm]; exact tp⟩
  rw [if_neg few] at vp
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (r % 4) := by
    simp only [hv, Result.toState_getReg, vm1.res, RegFile.get, E.eval, BinOp.eval, u9]
    clear * - hr; revert r; decide +kernel
  clear_value v
  have he3 : roundL r = 3 := by simp [CodeW.roundL, Nat.not_lt.mpr mid.1, mid.2]
  have hlf8 : gd.ch.leaf r < 8 := by have := leaf_lt gd (by omega : r < 15); rw [he3] at this; exact this
  set tc := child r (gd.owner r) (gd.ch.leaf r) with htc
  have htc_eq : tc = (gd.owner r * 8 + gd.ch.leaf r) % 512 := by simp [htc, CodeW.child, he3]
  have htc_lt : tc < 512 := Nat.mod_lt _ (by decide : 0 < 512)
  have ⟨ho1, ho2, ho3⟩ := childOctal (gd.owner r) (gd.ch.leaf r) (owner_lt gd r) hlf8
  rw [← htc_eq] at ho1 ho2 ho3
  have st2 := blk 58 7 vm2 rfl (by decide) v vp (by simp [Result.obligs, vm2.res, Oblig.all])
  set w := vm2.res.toState v with hw
  have wr : RegsPreserved [.x7, .x28] v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wh := vh.step (wr.mono (by decide)) wm
  have w5 : w.getReg .x5 = 2#64 := (wr .x5 (by decide)).trans v5
  have wp : w.pc = if smRest r = 3 then 0x16b8#64 else 0x16c0#64 := by
    simp only [hw, Result.toState_pc, vm2.res, E.eval, BinOp.eval, CmpOp.eval, v6, v5]
    clear * - hr mid; revert r; decide +kernel
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 tc) := by
    simp only [hw, Result.toState_getReg, vm2.res, RegFile.get, E.eval, BinOp.eval, vh.ow,
      BitVec.reduceToNat, Nat.reduceMod, ho1, ho2]
    rfl
  clear_value w
  have chkTail : ∀ (x : MachineState), x.pc = 0x16c0#64 → Ready e r q x → x.getReg .x5 = 2#64 →
      testW (x.getReg .x7) 2#64 = flag (decide (smAhead tc (smRest r) < 2)) →
      ∃ t kt, kt ≤ 2 ∧ Steps verifyImage x kt kt t ∧ Ready e r q t ∧ t.getReg .x5 = 2#64 ∧
        (smMasked r tc = true → t.getReg .x31 = BitVec.ofNat 64 (smLaneAt r (gd.owner r))) ∧
        t.pc = if smMasked r tc then 0x16c8#64 else 0x16d8#64 := by
    intro x xp xh x5 x7
    have stc := blk 67 1 vmChk rfl (by decide) x xp (by simp [Result.obligs, vmChk.res, Oblig.all])
    set y := vmChk.res.toState x with hy
    have yh := xh.step (resRegs rfl x) (resMem (r := vmChk.res) rfl x)
    have hult : BitVec.ult (x.getReg .x7) 2#64 = decide (smAhead tc (smRest r) < 2) := by
      unfold testW flag at x7
      cases hb : BitVec.ult (x.getReg .x7) 2#64 <;> cases hd : decide (smAhead tc (smRest r) < 2)
      · rfl
      · simp [hb, hd] at x7; simp only [decide_eq_true_eq] at hd; omega
      · simp [hb, hd] at x7; simp only [decide_eq_false_iff_not] at hd; omega
      · rfl
    have yp : y.pc = if smMasked r tc then 0x16c4#64 else 0x16d8#64 := by
      rw [hsmEq]
      simp only [hy, Result.toState_pc, vmChk.res, E.eval, BinOp.eval, CmpOp.eval, x5, hult]
      cases decide (smAhead tc (smRest r) < 2) <;> rfl
    by_cases hsm : smMasked r tc = true
    · rw [if_pos hsm] at yp ⊢
      obtain ⟨t, stL, th, t5, t31, tp⟩ := finishMasked y yp yh x5
      exact ⟨t, 2, le_rfl, stc.trans stL, th, t5, fun _ => t31, tp⟩
    · rw [if_neg hsm] at yp ⊢
      exact ⟨y, 1, by decide, stc, yh, x5, fun hm => absurd hm hsm, yp⟩
  split at wp
  · rename_i h3
    have st3 := blk 65 2 vm3 rfl (by decide) w wp (by simp [Result.obligs, vm3.res, Oblig.all])
    set x := vm3.res.toState w with hx
    have xh := wh.step (resRegs rfl w) (resMem (r := vm3.res) rfl w)
    have x5 : x.getReg .x5 = 2#64 := (SymState.regsPreserved (clob := [.x7, .x28]) rfl w _ .x5 (by decide)).trans w5
    have x7 : testW (x.getReg .x7) 2#64 = flag (decide (smAhead tc (smRest r) < 2)) := by
      simp only [hx, Result.toState_getReg, vm3.res, RegFile.get, E.eval, BinOp.eval, w7, wh.live.leaf, ho3, h3]
      exact (maskDigits tc htc_lt).2
    obtain ⟨t, kt, hkt, stc, th, t5, t31, tp⟩ := chkTail x rfl xh x5 x7
    exact ⟨t, 16 + kt, by simp [hr1, hr]; omega, ((((st0a.trans st0b).trans st1).trans st2).trans st3).trans stc, th, fun _ => t5, t31, tp⟩
  · rename_i h3
    have h2 : smRest r = 2 := by unfold smRest at *; omega
    have w7' : testW (w.getReg .x7) 2#64 = flag (decide (smAhead tc (smRest r) < 2)) := by
      rw [w7, h2]; exact (maskDigits tc htc_lt).1
    obtain ⟨t, kt, hkt, stc, th, t5, t31, tp⟩ := chkTail w wp wh w5 w7'
    exact ⟨t, 14 + kt, by simp [hr1, hr]; omega, (((st0a.trans st0b).trans st1).trans st2).trans stc, th, fun _ => t5, t31, tp⟩

theorem mergeRunV (hr : r < 14) (pc : s.pc = 0x1680#64) (h : Ready e r q s) :
    Sim s (ftsVerifyMergeM gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q)
      (if 1 ≤ r ∧ r < 14 then 353 else 37) (if 1 ≤ r ∧ r < 14 then 2 else 1) (Done e r) := by
  obtain ⟨v, k, hk, st, vh, v5, v31, vp⟩ := dispatchV hr pc h
  by_cases mid : 1 ≤ r ∧ r < 14
  case neg =>
    have hr0 : r = 0 := by omega
    subst hr0
    have hsm : smMasked 0 (child 0 (gd.owner 0) (gd.ch.leaf 0)) = false := by simp [smMasked]
    simp only [if_neg mid] at hk ⊢
    rw [hsm] at vp
    unfold ftsVerifyMergeM smExtra
    simp only [hsm, Bool.false_and, Bool.false_eq_true, if_false]
    exact Sim.steps st 1 hk hk (plainRunV vp vh)
  simp only [if_pos mid] at hk ⊢
  refine Sim.steps (K := 335) st 18 hk hk ?_
  unfold ftsVerifyMergeM smExtra
  dsimp only
  split at vp
  · rename_i hm
    have hv5 := v5 mid.1
    have hv31 := v31 hm
    have st1 := blk 69 1 vBrSyn rfl (by decide) v vp (by simp [Result.obligs, vBrSyn.res, Oblig.all])
    set w := vBrSyn.res.toState v with hw
    have wr : RegsPreserved [] v w := resRegs rfl v
    have wh := vh.step (t := w) (wr.mono (by decide)) (resMem rfl v)
    have w5 : w.getReg .x5 = 2#64 := (wr .x5 (by decide)).trans hv5
    have w31 : w.getReg .x31 = BitVec.ofNat 64 (smLaneAt r (gd.owner r)) := (wr .x31 (by decide)).trans hv31
    have bound : smLaneAt r (gd.owner r) < 8 := by
      have ho := owner_lt gd r
      unfold smLaneAt smLane; split_ifs <;> omega
    have wp : w.pc = if smLaneAt r (gd.owner r) < 3 then 0x20d8#64 else 0x16cc#64 := by
      simp only [hw, Result.toState_pc, vBrSyn.res, E.eval, CmpOp.eval, BinOp.eval, hv31, hv5]
      change (if (!BitVec.ult 2#64 (BitVec.ofNat 64 (smLaneAt r (gd.owner r)))) = true
        then 0x20d8#64 else 0x16cc#64) = _
      generalize smLaneAt r (gd.owner r) = j at bound ⊢
      clear * - bound; revert j; decide
    clear_value w
    refine Sim.steps (K := 334) st1 1 le_rfl le_rfl ?_
    split at wp
    · rename_i hj
      simp only [hm, hj, decide_true, Bool.and_self, if_true]
      exact synthRunV wp mid.1 mid.2 hj wh.live wh.arg w5 wh.ow w31 rfl
    · rename_i hj
      simp only [hm, hj, decide_false, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      exact (rawRunV wp wh).mono (by decide) (by decide) (fun _ _ x => x)
  · rename_i hm
    have hn := Bool.eq_false_iff.mpr hm
    simp only [hn, Bool.false_and, Bool.false_eq_true, if_false]
    exact (plainRunV vp vh).mono (by decide) (by decide) (fun _ _ x => x)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end SmVerify
