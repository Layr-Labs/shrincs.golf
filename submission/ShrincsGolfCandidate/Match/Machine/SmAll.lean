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

/-! ### Compact `CODE_smV` (`148w` at `VF_PC_smV = 0x223c`) -/

variable {gd : GoodDigest} {p : ParsedSig} {e : Env gd p}

abbrev vcut (off n : Nat) := (CODE_smV.drop off).take n

theorem vblk (off n : Nat) {pc : Word} {cfg : Config} {fuel : Nat} {r : Result}
    (h : symRun cfg (vcut off n) pc fuel = some r) (hp : pc = VF_PC_smV + BitVec.ofNat 64 (4 * off))
    (hl : off + n ≤ CODE_smV.length)
    (s : MachineState) (hpc : s.pc = pc) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (by rw [hp]; exact CodeAt.sub codeAt_VF_smV off n hl) s hpc ho

shrincs_block vsr     := symRun {} (vcut 0 36)   0x223c#64 40
shrincs_block vsrRem  := symRun {} (vcut 29 7)   0x22b0#64 16
shrincs_block vsAdd3  := symRun {} (vcut 36 10)  0x22cc#64 16
shrincs_block vsSave1 := symRun {} (vcut 46 4)   0x22f4#64 16
shrincs_block vsSave2 := symRun {} (vcut 50 7)   0x2304#64 16
shrincs_block vsAcc1  := symRun {} (vcut 57 1)   0x2320#64 8
shrincs_block vsAcc2  := symRun {} (vcut 58 4)   0x2324#64 16
shrincs_block vsJChk  := symRun {} (vcut 62 3)   0x2334#64 16
shrincs_block vsJ0    := symRun {} (vcut 65 4)   0x2340#64 16
shrincs_block vsJ1    := symRun {} (vcut 69 4)   0x2350#64 16
shrincs_block vsScale := symRun {} (vcut 73 9)   0x2360#64 16
shrincs_block vsFin   := symRun {} (vcut 82 6)   0x2384#64 16

theorem redRunV {s : MachineState} {ptr : Word} {a : BitVec 256} (pc : s.pc = 0x223c#64)
    (h10 : s.getReg .x10 = ptr) (ok : Readable ptr) (mem : Raw s ptr a) :
    ∃ t, Steps verifyImage s 36 54 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved workV s t ∧ (∀ b, t.getMem b = s.getMem b) ∧ abc t = rx a ∧ xyz t = rq a := by
  have st := vblk 0 36 vsr rfl (by decide) s pc (by
    simp only [Result.obligs, vsr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10, BitVec.add_zero, and_true]
    exact ok)
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, ?_⟩
  · simp only [Result.toState_pc, vsr.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  all_goals
    simp only [abc, xyz, Result.toState_getReg, vsr.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, h10, BitVec.add_zero, mem.w0, mem.w1, mem.w2, mem.w3]
    rfl

theorem add3RunV {s : MachineState} (pc : s.pc = 0x22cc#64) :
    ∃ t, Steps verifyImage s 10 10 t ∧ t.pc = s.getReg .x28 &&& ~~~1#64 ∧
      RegsPreserved workV s t ∧ (∀ b, t.getMem b = s.getMem b) ∧
      abc t = plus (abc s) (xyz s) ∧ xyz t = xyz s := by
  have st := vblk 36 10 vsAdd3 rfl (by decide) s pc (by simp [Result.obligs, vsAdd3.res, Oblig.all])
  refine ⟨_, st, ?_, resRegs rfl s, resMem rfl s, ?_, ?_⟩
  · simp only [Result.toState_pc, vsAdd3.res, E.eval, BinOp.eval, BitVec.add_zero]; rfl
  · simp only [abc, xyz, plus, carry, Result.toState_getReg, vsAdd3.res, RegFile.get, E.eval, BinOp.eval]
    rfl
  · simp only [xyz, Result.toState_getReg, vsAdd3.res, RegFile.get, E.eval]

def scratch (e : Env gd p) : List (Nat × Nat) := [(e.sp.toNat + 8, e.sp.toNat + 72)]
def mergeRg (e : Env gd p) : List (Nat × Nat) := [(0x1000, 0x1060), (e.sp.toNat + 8, e.sp.toNat + 104)]

theorem stackNe {b : Word} (h : ∀ r ∈ scratch e, b.toNat < r.1 ∨ r.2 ≤ b.toNat)
    (k : Nat) (hl : 8 ≤ k) (hh : k < 72) : b ≠ e.sp + BitVec.ofNat 64 k := by
  intro eq
  have hb := h _ (List.mem_singleton_self _)
  rw [eq, e.slot (by omega)] at hb
  simp only at hb
  omega

theorem keepOut {s t : MachineState} {b : BitVec 256} (hm : MemEqOutside (scratch e) s t)
    (h : Raw s ADDR_HOUT b) : Raw t ADDR_HOUT b := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [scratch, List.mem_singleton] at hr; subst hr
      left; simp [ADDR_HOUT]; omega)]
  exact h.w0
  exact h.w1
  exact h.w2
  exact h.w3

theorem savedRead (e : Env gd p) : Readable (e.sp + 72#64) := by
  unfold Readable
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨e.slotOk (k := 72) (by decide) (by decide), e.slotOk (k := 80) (by decide) (by decide),
    e.slotOk (k := 88) (by decide) (by decide), e.slotOk (k := 96) (by decide) (by decide)⟩

structure Saved (e : Env gd p) (s : MachineState) (a : BitVec 256) (j : Nat) : Prop where
  lane : s.getMem (e.sp + 24#64) = BitVec.ofNat 64 j
  l : s.getMem (e.sp + 32#64) = (rx a).l
  m : s.getMem (e.sp + 40#64) = (rx a).m
  h : s.getMem (e.sp + 48#64) = (rx a).h
  ql : s.getMem (e.sp + 56#64) = (rq a).l
  qm : s.getMem (e.sp + 64#64) = (rq a).m

private theorem joinV {i k l : MachineState} (a : RegsPreserved workV i k) (b : RegsPreserved workV k l) :
    RegsPreserved workV i l := a.trans b (by decide) (by decide)

theorem finalRunV {s : MachineState} {a b : BitVec 256} {j : Nat}
    (pc : s.pc = 0x2384#64) (sp : s.getReg .x2 = e.sp)
    (hx : abc s = plus (accum a b) (offset j (rq a))) :
    ∃ t, Steps verifyImage s 13 16 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved workV s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st9 := vblk 82 6 vsFin rfl (by decide) s pc (by
    simp only [Result.obligs, vsFin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp, and_true]
    exact e.slotOk (k := 8) (by decide) (by decide))
  set s9 := vsFin.res.toState s with hs9
  have r9 : RegsPreserved workV s s9 := resRegs rfl s
  have m9 : ∀ z, s9.getMem z = s.getMem z := resMem rfl s
  have s9_1 : s9.getReg .x1 = s.getMem (e.sp + 8#64) := by
    simp only [hs9, Result.toState_getReg, vsFin.res, RegFile.get, E.eval, BinOp.eval, sp]
  have s9_7 : s9.getReg .x7 = 135#64 := rfl
  have s9_10 : s9.getReg .x10 = (plus (accum a b) (offset j (rq a))).l := by
    rw [← hx]; exact rfl
  have s9_11 : s9.getReg .x11 = (plus (accum a b) (offset j (rq a))).m := by
    rw [← hx]; exact rfl
  have s9_12 : s9.getReg .x12 = ((plus (accum a b) (offset j (rq a))).h <<< 7) ||| ((plus (accum a b) (offset j (rq a))).m >>> 57) := by
    rw [← hx]
    simp only [hs9, abc, Result.toState_getReg, vsFin.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod]
  have s9_pc : s9.pc = 0x22b0#64 := rfl
  clear_value s9
  have st10 := vblk 29 7 vsrRem rfl (by decide) s9 s9_pc (by simp [Result.obligs, vsrRem.res, Oblig.all])
  set t := vsrRem.res.toState s9 with ht
  have r10 : RegsPreserved workV s9 t := resRegs rfl s9
  have m10 : ∀ z, t.getMem z = s9.getMem z := resMem rfl s9
  refine ⟨t, st9.trans st10, ?_, joinV r9 r10, fun z => (m10 z).trans (m9 z), toNode ?_⟩
  · simp only [ht, Result.toState_pc, vsrRem.res, E.eval, BinOp.eval, BitVec.add_zero, s9_1]; rfl
  · rw [← sm_syn]
    simp only [ht, abc, reduce, finish, rem, Result.toState_getReg, vsrRem.res,
      RegFile.get, E.eval, BinOp.eval, s9_7, s9_10, s9_11, s9_12, BitVec.reduceToNat, Nat.reduceMod]

theorem scaleFinRunV {s6 : MachineState} {a b : BitVec 256} {j : Nat}
    (p6 : s6.pc = 0x2360#64) (sp6 : s6.getReg .x2 = e.sp)
    (x6 : abc s6 = accum a b)
    (g6 : s6.getReg .x6 = (if j = 1 then (rq a).m else (rq a).l))
    (g7 : s6.getReg .x7 = (if j = 1 then 18225#64 else 135#64))
    (g30 : s6.getReg .x30 = (if j = 1 then 14#64 else 7#64)) :
    ∃ t, Steps verifyImage s6 32 41 t ∧ t.pc = s6.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved workV s6 t ∧ (∀ z, t.getMem z = s6.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st7 := vblk 73 9 vsScale rfl (by decide) s6 p6 (by simp [Result.obligs, vsScale.res, Oblig.all])
  set s7 := vsScale.res.toState s6 with hs7
  have r7 : RegsPreserved workV s6 s7 := resRegs rfl s6
  have m7 : ∀ z, s7.getMem z = s6.getMem z := resMem rfl s6
  have s7_28 : s7.getReg .x28 = 0x2384#64 := rfl
  have s7_x : abc s7 = accum a b := by
    simp only [hs7, abc, Result.toState_getReg, vsScale.res, RegFile.get, E.eval]; exact x6
  have s7_y : xyz s7 = offset j (rq a) := by
    unfold offset
    split_ifs at g6 g7 g30 ⊢ <;>
      (simp only [hs7, xyz, scaled, Result.toState_getReg, vsScale.res, RegFile.get, E.eval, BinOp.eval,
        g6, g7, g30, BitVec.reduceToNat, Nat.reduceMod]; rfl)
  have s7_pc : s7.pc = 0x22cc#64 := rfl
  clear_value s7
  obtain ⟨s8, st8, p8, r8, m8, x8, _⟩ := add3RunV (s := s7) s7_pc
  rw [s7_28] at p8
  have r78 := joinV r7 r8
  have m78 : ∀ z, s8.getMem z = s6.getMem z := fun z => (m8 z).trans (m7 z)
  have sp8 := (r78 .x2 (by decide)).trans sp6
  have x8_sum : abc s8 = plus (accum a b) (offset j (rq a)) := by rw [x8, s7_x, s7_y]
  obtain ⟨t, stF, pt, rF, mF, nt⟩ := finalRunV (p8.trans rfl) sp8 x8_sum
  exact ⟨t, (st7.trans st8).trans stF, by rw [pt, m78], joinV r78 rF, fun z => (mF z).trans (m78 z), nt⟩

theorem accumPreV {s : MachineState} {a b : BitVec 256} {j : Nat}
    (pc : s.pc = 0x2320#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ s4, Steps verifyImage s 25 25 s4 ∧ s4.pc = 0x2334#64 ∧
      RegsPreserved workV s s4 ∧ (∀ z, s4.getMem z = s.getMem z) ∧
      abc s4 = accum a b := by
  have st1 := vblk 57 1 vsAcc1 rfl (by decide) s pc (by simp [Result.obligs, vsAcc1.res, Oblig.all])
  set s1 := vsAcc1.res.toState s with hs1
  have r1 : RegsPreserved workV s s1 := resRegs rfl s
  have m1 : ∀ z, s1.getMem z = s.getMem z := resMem rfl s
  have s1_28 : s1.getReg .x28 = 0x2324#64 := rfl
  have s1_x : abc s1 = rx b := by
    simp only [hs1, abc, Result.toState_getReg, vsAcc1.res, RegFile.get, E.eval]; exact hx
  have s1_y : xyz s1 = rq b := by
    simp only [hs1, xyz, Result.toState_getReg, vsAcc1.res, RegFile.get, E.eval]; exact hy
  have s1_pc : s1.pc = 0x22cc#64 := rfl
  clear_value s1
  obtain ⟨s2, st2, p2, r2, m2, x2, _⟩ := add3RunV (s := s1) s1_pc
  rw [s1_28] at p2
  have r12 := joinV r1 r2
  have m12 : ∀ z, s2.getMem z = s.getMem z := fun z => (m2 z).trans (m1 z)
  have sp2 := (r12 .x2 (by decide)).trans sp
  have st3 := vblk 58 4 vsAcc2 rfl (by decide) s2 (p2.trans rfl) (by
    simp only [Result.obligs, vsAcc2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp2, and_true]
    exact ⟨e.slotOk (k := 48) (by decide) (by decide), e.slotOk (k := 40) (by decide) (by decide),
      e.slotOk (k := 32) (by decide) (by decide)⟩)
  set s3 := vsAcc2.res.toState s2 with hs3
  have r3 : RegsPreserved workV s2 s3 := resRegs rfl s2
  have m3 : ∀ z, s3.getMem z = s2.getMem z := resMem rfl s2
  have s3_28 : s3.getReg .x28 = 0x2334#64 := rfl
  have s3_x : abc s3 = plus (rx b) (rq b) := by
    simp only [hs3, abc, Result.toState_getReg, vsAcc2.res, RegFile.get, E.eval]
    rw [← s1_x, ← s1_y]; exact x2
  have s3_y : xyz s3 = rx a := by
    simp only [hs3, xyz, Result.toState_getReg, vsAcc2.res, RegFile.get, E.eval, BinOp.eval, sp2, m12, mem.l, mem.m, mem.h]
  have s3_pc : s3.pc = 0x22cc#64 := rfl
  clear_value s3
  obtain ⟨s4, st4, p4, r4, m4, x4, _⟩ := add3RunV (s := s3) s3_pc
  rw [s3_28] at p4
  refine ⟨s4, ((st1.trans st2).trans st3).trans st4, p4.trans rfl, joinV (joinV r12 r3) r4,
    fun z => (m4 z).trans ((m3 z).trans (m12 z)), by rw [x4, s3_x, s3_y]; rfl⟩

theorem accumRunV {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x2320#64) (sp : s.getReg .x2 = e.sp)
    (mem : Saved e s a j) (hx : abc s = rx b) (hy : xyz s = rq b) :
    ∃ t, Steps verifyImage s 64 73 t ∧ t.pc = s.getMem (e.sp + 8#64) &&& ~~~1#64 ∧
      RegsPreserved workV s t ∧ (∀ z, t.getMem z = s.getMem z) ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  obtain ⟨s4, st14, p4, r14, m14, x4_acc⟩ := accumPreV pc sp mem hx hy
  have sp4 := (r14 .x2 (by decide)).trans sp
  have st5 := vblk 62 3 vsJChk rfl (by decide) s4 p4 (by
    simp only [Result.obligs, vsJChk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp4, and_true]
    exact e.slotOk (k := 24) (by decide) (by decide))
  set s5 := vsJChk.res.toState s4 with hs5
  have r5 : RegsPreserved workV s4 s5 := resRegs rfl s4
  have m5 : ∀ z, s5.getMem z = s4.getMem z := resMem rfl s4
  have r15 := joinV r14 r5
  have m15 : ∀ z, s5.getMem z = s.getMem z := fun z => (m5 z).trans (m14 z)
  have sp5 := (r15 .x2 (by decide)).trans sp
  have p5 : s5.pc = if j = 1 then 0x2350#64 else 0x2340#64 := by
    simp only [hs5, Result.toState_pc, vsJChk.res, E.eval, BinOp.eval, CmpOp.eval, sp4, m14, mem.lane]
    clear * - hj; revert j; decide
  have s5_acc : abc s5 = accum a b := by
    simp only [hs5, abc, Result.toState_getReg, vsJChk.res, RegFile.get, E.eval]; exact x4_acc
  clear_value s5
  split at p5
  · rename_i h1
    have st6 := vblk 69 4 vsJ1 rfl (by decide) s5 p5 (by
      simp only [Result.obligs, vsJ1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp5, and_true]
      exact e.slotOk (k := 64) (by decide) (by decide))
    set s6 := vsJ1.res.toState s5 with hs6
    have r6 : RegsPreserved workV s5 s6 := resRegs rfl s5
    have m6 : ∀ z, s6.getMem z = s.getMem z := fun z => (resMem rfl s5 z).trans (m15 z)
    have s6_6 : s6.getReg .x6 = (if j = 1 then (rq a).m else (rq a).l) := by
      simp only [hs6, Result.toState_getReg, vsJ1.res, RegFile.get, E.eval, BinOp.eval, sp5, m15, mem.qm, if_pos h1]
    have s6_7 : s6.getReg .x7 = (if j = 1 then 18225#64 else 135#64) := by
      simp only [hs6, Result.toState_getReg, vsJ1.res, RegFile.get, E.eval, BinOp.eval, if_pos h1]
    have s6_30 : s6.getReg .x30 = (if j = 1 then 14#64 else 7#64) := by
      simp only [hs6, Result.toState_getReg, vsJ1.res, RegFile.get, E.eval, BinOp.eval, if_pos h1]
    have s6_pc : s6.pc = 0x2360#64 := rfl
    have s6_acc : abc s6 = accum a b := by
      simp only [hs6, abc, Result.toState_getReg, vsJ1.res, RegFile.get, E.eval]; exact s5_acc
    clear_value s6
    obtain ⟨t, stT, pt, rt, mt, nt⟩ := scaleFinRunV (a := a) (b := b) (j := j) s6_pc ((r6 .x2 (by decide)).trans sp5) s6_acc s6_6 s6_7 s6_30
    exact ⟨t, ((st14.trans st5).trans st6).trans stT, by rw [pt, m6],
      joinV (joinV r15 r6) rt, fun z => (mt z).trans (m6 z), nt⟩
  · rename_i h1
    have st6 := vblk 65 4 vsJ0 rfl (by decide) s5 p5 (by
      simp only [Result.obligs, vsJ0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp5, and_true]
      exact e.slotOk (k := 56) (by decide) (by decide))
    set s6 := vsJ0.res.toState s5 with hs6
    have r6 : RegsPreserved workV s5 s6 := resRegs rfl s5
    have m6 : ∀ z, s6.getMem z = s.getMem z := fun z => (resMem rfl s5 z).trans (m15 z)
    have s6_6 : s6.getReg .x6 = (if j = 1 then (rq a).m else (rq a).l) := by
      simp only [hs6, Result.toState_getReg, vsJ0.res, RegFile.get, E.eval, BinOp.eval, sp5, m15, mem.ql, if_neg h1]
    have s6_7 : s6.getReg .x7 = (if j = 1 then 18225#64 else 135#64) := by
      simp only [hs6, Result.toState_getReg, vsJ0.res, RegFile.get, E.eval, BinOp.eval, if_neg h1]
    have s6_30 : s6.getReg .x30 = (if j = 1 then 14#64 else 7#64) := by
      simp only [hs6, Result.toState_getReg, vsJ0.res, RegFile.get, E.eval, BinOp.eval, if_neg h1]
    have s6_pc : s6.pc = 0x2360#64 := rfl
    have s6_acc : abc s6 = accum a b := by
      simp only [hs6, abc, Result.toState_getReg, vsJ0.res, RegFile.get, E.eval]; exact s5_acc
    clear_value s6
    obtain ⟨t, stT, pt, rt, mt, nt⟩ := scaleFinRunV (a := a) (b := b) (j := j) s6_pc ((r6 .x2 (by decide)).trans sp5) s6_acc s6_6 s6_7 s6_30
    exact ⟨t, ((st14.trans st5).trans st6).trans stT, by rw [pt, m6],
      joinV (joinV r15 r6) rt, fun z => (mt z).trans (m6 z), nt⟩

theorem synRunV {s : MachineState} {a b : BitVec 256} {j : Nat} (hj : j < 3)
    (pc : s.pc = 0x22f4#64) (sp : s.getReg .x2 = e.sp)
    (h10 : s.getReg .x10 = e.sp + 72#64) (h11 : s.getReg .x11 = ADDR_HOUT)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 j) (ma : Raw s (e.sp + 72#64) a) (mb : Raw s ADDR_HOUT b) :
    ∃ t, Steps verifyImage s 147 192 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved workV s t ∧ MemEqOutside (scratch e) s t ∧
      NodeRegs t .x10 .x11 .x12 (smSyn (smA j) a b) := by
  have st := vblk 46 4 vsSave1 rfl (by decide) s pc (by
    simp only [Result.obligs, vsSave1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, sp]
    exact ⟨e.slotOk (k := 24) (by decide) (by decide), e.slotOk (k := 16) (by decide) (by decide),
      e.slotOk (k := 8) (by decide) (by decide)⟩)
  set u := vsSave1.res.toState s with hu
  have ur : RegsPreserved workV s u := resRegs rfl s
  have um : MemEqOutside (scratch e) s u := by
    intro z hz
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [vsSave1.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, sp]
    exact stackNe hz 24 (by decide) (by decide)
    exact stackNe hz 16 (by decide) (by decide)
    exact stackNe hz 8 (by decide) (by decide)
  have ua : Raw u (e.sp + 72#64) a := by
    constructor
    all_goals
      rw [um _ (by
        intro r hr
        simp only [scratch, List.mem_singleton] at hr; subst hr
        right
        try simp only [BitVec.add_assoc, BitVec.reduceAdd]
        first
        | exact le_of_eq (e.slot (k := 72) (by decide)).symm
        | rw [e.slot (k := 80) (by decide)]; omega
        | rw [e.slot (k := 88) (by decide)]; omega
        | rw [e.slot (k := 96) (by decide)]; omega)]
    exact ma.w0
    exact ma.w1
    exact ma.w2
    exact ma.w3
  have us : u.getMem (e.sp + 8#64) = s.getReg .x1 ∧ u.getMem (e.sp + 16#64) = ADDR_HOUT ∧
      u.getMem (e.sp + 24#64) = BitVec.ofNat 64 j := by
    simp [hu, Result.toState_getMem, vsSave1.res, memEval, Addr.eval, E.eval, sp, h11, h12, BitVec.add_right_inj]
  have up : u.pc = 0x223c#64 := rfl
  have u1 : u.getReg .x1 = 0x2304#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := h10
  clear_value u
  obtain ⟨v, st1, vp, vr, vm, vx, vy⟩ := redRunV up u10 (savedRead e) ua
  rw [u1] at vp
  have v2 := (vr .x2 (by decide)).trans ((ur _ (by decide)).trans sp)
  have v16 := (vm _).trans us.2.1
  have st2 := vblk 50 7 vsSave2 rfl (by decide) v (vp.trans rfl) (by
    simp only [Result.obligs, vsSave2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v2]
    exact ⟨e.slotOk (k := 16) (by decide) (by decide), e.slotOk (k := 64) (by decide) (by decide),
      e.slotOk (k := 56) (by decide) (by decide), e.slotOk (k := 48) (by decide) (by decide),
      e.slotOk (k := 40) (by decide) (by decide), e.slotOk (k := 32) (by decide) (by decide)⟩)
  set w := vsSave2.res.toState v with hw
  have wr : RegsPreserved workV v w := resRegs rfl v
  have wm : MemEqOutside (scratch e) v w := by
    intro z hz
    rw [hw, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [vsSave2.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, v2]
    exact stackNe hz 64 (by decide) (by decide)
    exact stackNe hz 56 (by decide) (by decide)
    exact stackNe hz 48 (by decide) (by decide)
    exact stackNe hz 40 (by decide) (by decide)
    exact stackNe hz 32 (by decide) (by decide)
  have wp : w.pc = 0x223c#64 := rfl
  have w1 : w.getReg .x1 = 0x2320#64 := rfl
  have w10 : w.getReg .x10 = ADDR_HOUT := by
    simp only [hw, Result.toState_getReg, vsSave2.res, RegFile.get, E.eval, BinOp.eval, v2, v16]
  have ws : w.getMem (e.sp + 8#64) = s.getReg .x1 ∧ Saved e w a j := by
    rw [show s.getReg .x1 = v.getMem (e.sp + 8#64) from ((vm _).trans us.1).symm]
    have v24 := (vm _).trans us.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hw, Result.toState_getMem, vsSave2.res, memEval, Addr.eval, E.eval, v2, BitVec.add_right_inj, v24,
        ← vx, ← vy, abc, xyz]
  clear_value w
  have sw := (um.trans (memAll vm)).trans wm
  obtain ⟨x, st3, xp, xr, xm, xx, xy⟩ := redRunV wp w10 (by unfold Readable; decide) (keepOut sw mb)
  rw [w1] at xp
  have x2 := (xr .x2 (by decide)).trans ((wr _ (by decide)).trans v2)
  have xs : Saved e x a j := by
    obtain ⟨i,l,m,h,q,r⟩ := ws.2
    exact ⟨(xm _).trans i, (xm _).trans l, (xm _).trans m, (xm _).trans h, (xm _).trans q, (xm _).trans r⟩
  obtain ⟨t, st4, tp, tr, tm, tn⟩ := accumRunV hj (xp.trans rfl) x2 xs xx xy
  exact ⟨t, (((st.trans st1).trans st2).trans st3).trans st4, by rw [tp, xm, ws.1],
    joinV (joinV (joinV (joinV ur vr) wr) xr) tr, (sw.trans (memAll xm)).trans (memAll tm), tn⟩

/-! ### Packet, copy, lane synthesis, and merge dispatch -/

/-- The state needed when the merge returns to the climb. -/
structure Live (e : Env gd p) (r : Nat) (s : MachineState) : Prop extends Lv e r s where
  leaf : s.getReg .x23 = BitVec.ofNat 64 (gd.ch.leaf r)

variable {r : Nat} {s t : MachineState} {c : List Reg}

theorem Live.step (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside hashBufRange s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: allClob := by decide) : Live e r t :=
  ⟨h.toLv.step hr hm (fun i hi => hc i (by simp only [List.mem_cons, List.not_mem_nil, or_false] at *; tauto)) hg,
    (hr _ (hc _ (by simp))).trans h.leaf⟩

theorem Live.stack (h : Live e r s) (hr : RegsPreserved c s t) (hm : MemEqOutside (mergeRg e) s t)
    (hc : ∀ i ∈ [Reg.x2,.x8,.x9,.x24,.x21,.x23], i ∉ c := by decide)
    (hg : ∀ i ∈ c, i ∈ Reg.x2 :: allClob := by decide) : Live e r t := by
  have lo := e.lo
  have eq : ∀ a : Word, (a.toNat < 4096 ∨ 4192 ≤ a.toNat) →
      (a.toNat < e.sp.toNat + 8 ∨ e.sp.toNat + 104 ≤ a.toNat) → t.getMem a = s.getMem a := by
    intro a ha hb
    apply hm
    simp only [mergeRg, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    exact ha
    exact hb
  refine ⟨⟨⟨(hr _ (hc _ (by simp))).trans h.x2, (hr _ (hc _ (by simp))).trans h.x8, ?_,
    (eq _ (by omega) (by omega)).trans h.ra, h.gp.trans hr (fun _ x => x) hg⟩,
    (hr _ (hc _ (by simp))).trans h.x9, (hr _ (hc _ (by simp))).trans h.x24,
    (hr _ (hc _ (by simp))).trans h.x21, ?_, ?_⟩, (hr _ (hc _ (by simp))).trans h.leaf⟩
  · intro a ha
    have hh := ha (e.sp.toNat, e.sp.toNat + 144) (by simp [Env.rg])
    simp only at hh
    exact (eq _ (ha (4096,4192) (by simp [Env.rg])) (by omega)).trans (h.mem a ha)
  · have := e.slot (k := 104) (by decide)
    exact (eq _ (by omega) (by omega)).trans h.rnd
  · intro d hd
    have := caps_le r
    refine (eq _ ?_ ?_).trans (h.digs _ hd) <;>
      rw [BitVec.ofNat_add_ofNat, bv_ofNat_toNat_of_lt (by omega)] <;> omega

/-- Return point of `mergeRunV` is `bgs_verify_72` (`0x173c#64`). -/
def Done (e : Env gd p) (r : Nat) (s : MachineState) (nd : Node) : Prop :=
  Live e r s ∧ s.pc = 0x173c#64 ∧ NodeRegs s .x10 .x11 .x12 nd

def ask (gd : GoodDigest) (r ow : Nat) (q : Node × Node) :=
  hQuery (wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2)

structure PacketAt (gd : GoodDigest) (r ow : Nat) (q : Node × Node) (s : MachineState) : Prop where
  x5 : s.getReg .x5 = 0#64
  x10 : s.getReg .x10 = ADDR_HBUF
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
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
    Sim s (ask gd r ow q) 20 1 (fun t a => Live e r t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      Raw t ADDR_HOUT a ∧ PacketAt gd r ow q t ∧ RegsPreserved hashMergeMClob s t) := by
  refine (hashMergeN_specV_full codeAt_VF_hash_merge_m s pc ((h.gp .x3 (by decide)).trans e.hgp)
    KIND_BGS_LEAF r _ _ 0 0 q.1 q.2 arg.hdr word arg.l.1 arg.l.2.1 arg.l.2.2 arg.h.1 arg.h.2.1 arg.h.2.2).conseq (by decide) ?_
  rintro t a c ⟨p, x5, x10, x11, x12, buf, _, m0, m1, m2, m3, hr, hm, rfl⟩ _
  exact ⟨⟨h.step hr hm, p, ⟨m0, m1, m2, m3⟩, ⟨x5, x10, x11, x12, buf⟩, hr⟩, by simp only [Cost]; constructor <;> omega⟩

theorem secondCallV (pc : s.pc = 0x2474#64) (h : PacketAt gd r ow q s) :
    Sim s (ask gd r ow q) 1 1 (fun t a => t.pc = 0x2478#64 ∧ Raw t ADDR_HOUT a ∧
      RegsPreserved [] s t ∧ MemEqOutside hashBufRange s t) := by
  have hf : fetch verifyImage s = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_VF_smV 142 0x00000073#32 rfl s pc, decode_ecall]
  have hv := hashArgumentsValid_of s ADDR_HBUF ADDR_HOUT 1 h.x10 h.x11 h.x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s = wireBgsMerge gd.pos.nat r ow (gd.ch.leaf r) q.1 q.2 :=
    hashInput_eq_mkQuery s ADDR_HBUF 1 le_rfl _ h.x10 h.x11 (by decide) (by decide) h.buf
  refine (SimRun.of_hash hf h.x5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl,rfl⟩ _
  have hw := writeHash_getMem_words s a
  rw [h.x12] at hw
  refine ⟨⟨by rw [writeHash_pc,pc]; rfl, ⟨hw.1,hw.2.1,hw.2.2.1,hw.2.2.2⟩,
    writeHash_regsPreserved _ _ _, ?_⟩, by simp [Cost, wireBgsMerge, wireCircuit, mkQuery_blocks]⟩
  intro z hz
  have := hz (0x1000,0x1060) (by simp [hashBufRange])
  apply writeHash_getMem_ne
  all_goals rw [h.x12]; intro eq; have he := congrArg BitVec.toNat eq; simp [ADDR_HOUT] at he; omega

shrincs_block vCpAns   := symRun { noAlias := true } (vcut 131 11) 0x2448#64 40
shrincs_block vToSyn   := symRun {} (vcut 143 4)  0x2478#64 16
shrincs_block vExitSyn := symRun {} (vcut 147 1)  0x2488#64 8

theorem stackFar (e : Env gd p) (k : Nat) (hk : k < 144) (z : Word) (hz : z.toNat < 0x200000) :
    z ≠ e.sp + BitVec.ofNat 64 k := by
  intro h
  have := e.lo
  rw [h, e.slot hk] at hz
  omega

theorem copyRunV (pc : s.pc = 0x2448#64) (h : Live e r s) {a : BitVec 256} (ha : Raw s ADDR_HOUT a)
    (buf : PacketAt gd r ow q s) (x26 : s.getReg .x26 = BitVec.ofNat 64 ow') (ho : ow' < 2^16) :
    ∃ t, Steps verifyImage s 11 11 t ∧ t.pc = 0x2474#64 ∧ Live e r t ∧
      t.getReg .x25 = s.getReg .x25 ∧ Raw t (e.sp + 72#64) a ∧ PacketAt gd r ow' q t := by
  have fs := stackFar e
  have st := vblk 131 11 vCpAns rfl (by decide) s pc (by
    simp only [Result.obligs, vCpAns.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.x2,
      buf.x10, buf.x12, BitVec.add_zero]
    repeat' first
      | exact e.slotOk (k := 72) (by decide) (by decide)
      | exact e.slotOk (k := 80) (by decide) (by decide)
      | exact e.slotOk (k := 88) (by decide) (by decide)
      | exact e.slotOk (k := 96) (by decide) (by decide)
      | exact fs 72 (by decide) _ (by decide)
      | exact fs 80 (by decide) _ (by decide)
      | decide
      | constructor)
  set t := vCpAns.res.toState s with ht
  have tr : RegsPreserved [.x6,.x7,.x26] s t := resRegs rfl s
  have tm : MemEqOutside (mergeRg e) s t := by
    intro z hz
    have hh := hz (0x1000,0x1060) (by simp [mergeRg])
    have hs := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh hs
    rw [ht, Result.toState_getMem]
    refine memEval_eq_of_ne _ _ _ fun kv hk => ?_
    simp only [vCpAns.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h.x2, buf.x10] <;> intro eq <;> rw [eq] at hh hs
    · simp [ADDR_HBUF] at hh
    · rw [e.slot (k := 96) (by decide)] at hs; omega
    · rw [e.slot (k := 88) (by decide)] at hs; omega
    · rw [e.slot (k := 80) (by decide)] at hs; omega
    · rw [e.slot (k := 72) (by decide)] at hs; omega
  have d72 := fs 72 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d80 := fs 80 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d88 := fs 88 (by decide) (ADDR_HBUF + 8#64) (by decide)
  have d96 := fs 96 (by decide) (ADDR_HBUF + 8#64) (by decide)
  refine ⟨_, st, rfl, h.stack tr tm, tr _ (by decide), ?_, buf.x5, buf.x10, buf.x11, buf.x12, ?_⟩
  · constructor <;> simp [ht, Result.toState_getMem, vCpAns.res, memEval, Addr.eval,
      E.eval, BinOp.eval, h.x2, buf.x10, buf.x12, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd, Ne.symm d72, Ne.symm d80, Ne.symm d88, Ne.symm d96,
      if_true, ha.w0, ha.w1, ha.w2, ha.w3, BitVec.add_right_inj]
  · intro i hi
    have bound : (ADDR_HBUF + BitVec.ofNat 64 (8*i)).toNat < 0x200000 := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.reduceToNat]; omega
    have addr := word1 gd.pos.nat ow' (lt_trans (posNat_lt gd.pos) (by decide)) ho
    rw [ht, Result.toState_getMem]
    simp only [vCpAns.res, memEval, Addr.eval, E.eval, BinOp.eval, h.x2, buf.x10, h.x8, x26,
      BitVec.reduceToNat, Nat.reduceMod, addr, if_neg (fs 72 (by decide) _ bound),
      if_neg (fs 80 (by decide) _ bound), if_neg (fs 88 (by decide) _ bound), if_neg (fs 96 (by decide) _ bound),
      BitVec.add_right_inj, buf.buf i hi]
    have hi1 : BitVec.ofNat 64 (8*i) = 8#64 ↔ i = 1 := by clear * - hi; revert i; decide
    simp only [hi1, packet]
    split_ifs <;> first | rfl | omega

theorem keepSaved {t : MachineState} {a : BitVec 256} (hm : MemEqOutside hashBufRange s t) (ha : Raw s (e.sp + 72#64) a) :
    Raw t (e.sp + 72#64) a := by
  have := e.lo
  constructor
  all_goals
    rw [hm _ (by
      intro r hr
      simp only [hashBufRange, List.mem_singleton] at hr; subst hr
      right
      try simp only [BitVec.add_assoc, BitVec.reduceAdd]
      first
      | rw [e.slot (k := 72) (by decide)]; omega
      | rw [e.slot (k := 80) (by decide)]; omega
      | rw [e.slot (k := 88) (by decide)]; omega
      | rw [e.slot (k := 96) (by decide)]; omega)]
  exact ha.w0
  exact ha.w1
  exact ha.w2
  exact ha.w3

theorem synthEndV (h : Live e r s) (pc : s.pc = 0x2478#64) {j : Nat} (hj : j < 3)
    (x12 : s.getReg .x12 = ADDR_HOUT) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    {a b : BitVec 256} (ha : Raw s (e.sp + 72#64) a) (hb : Raw s ADDR_HOUT b) :
    ∃ t, Steps verifyImage s 152 197 t ∧ Done e r t (smSyn (smA j) a b) := by
  have st := vblk 143 4 vToSyn rfl (by decide) s pc (by simp [Result.obligs, vToSyn.res, Oblig.all])
  set u := vToSyn.res.toState s with hu
  have ur : RegsPreserved workV s u := resRegs rfl s
  have um : ∀ z, u.getMem z = s.getMem z := resMem rfl s
  have u1 : u.getReg .x1 = 0x2488#64 := rfl
  have u10 : u.getReg .x10 = e.sp + 72#64 := by
    simp only [hu, Result.toState_getReg, vToSyn.res, RegFile.get, E.eval, BinOp.eval, h.x2]
  have ul := h.step ur (memAll um)
  obtain ⟨v, st1, vp, vr, vm, vn⟩ := synRunV hj (s := u) rfl ul.x2 u10 x12 x25
    (keepSaved (memAll um) ha) (keepOut (e := e) (memAll um) hb)
  have vm' : MemEqOutside (mergeRg e) u v := by
    intro z hz
    have hh := hz (e.sp.toNat + 8,e.sp.toNat + 104) (by simp [mergeRg])
    simp only at hh
    apply vm
    intro i hi
    simp only [scratch, List.mem_singleton] at hi
    subst hi; simp only; omega
  rw [u1] at vp
  have st2 := vblk 147 1 vExitSyn rfl (by decide) v (vp.trans rfl) (by simp [Result.obligs, vExitSyn.res, Oblig.all])
  have tr : RegsPreserved [] v (vExitSyn.res.toState v) := resRegs rfl v
  exact ⟨_, (st.trans st1).trans st2, (ul.stack vr vm').step tr (memAll (resMem rfl v)), rfl, vn⟩

shrincs_block vSel     := symRun {} (vcut 118 3) 0x2414#64 16
shrincs_block vPair01  := symRun {} (vcut 121 5) 0x2420#64 16
shrincs_block vPair2   := symRun {} (vcut 126 2) 0x2434#64 16
shrincs_block vToFirst := symRun {} (vcut 128 3) 0x243c#64 16

def ownerPair (s : MachineState) (u j : Nat) : Prop :=
  s.getReg .x7 = BitVec.ofNat 64 (smOwner u (smFst j)) ∧ s.getReg .x26 = BitVec.ofNat 64 (smOwner u (smSnd j))

def selRegs : List Reg := [.x5,.x6,.x7,.x26]

theorem pairRunV (pc : s.pc = 0x2414#64) {j u : Nat} (hj : j < 3)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    ∃ t k, k ≤ 8 ∧ Steps verifyImage s k k t ∧ t.pc = 0x243c#64 ∧ RegsPreserved selRegs s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ ownerPair t u j := by
  have st := vblk 118 3 vSel rfl (by decide) s pc (by simp [Result.obligs, vSel.res, Oblig.all])
  set v := vSel.res.toState s with hv
  have vr : RegsPreserved selRegs s v := resRegs rfl s
  have vm : ∀ a, v.getMem a = s.getMem a := resMem rfl s
  have vp : v.pc = if j = 2 then 0x2434#64 else 0x2420#64 := by
    simp only [hv, Result.toState_pc, vSel.res, E.eval, CmpOp.eval, x25]
    clear * - hj; revert j; decide
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (u/8) := by
    simp only [hv, Result.toState_getReg, vSel.res, RegFile.get, E.eval, BinOp.eval, x22]
    rw [show (63#64 : Word) = BitVec.ofNat 64 (2^6-1) from rfl, bv_and_mask_eq _ 6 (by decide),
      bv_ofNat_toNat_of_lt (by have := owner_lt gd r; omega), hc]; rfl
  have v25 := (vr _ (by decide)).trans x25
  clear_value v
  split at vp
  · rename_i h
    subst j
    have st1 := vblk 126 2 vPair2 rfl (by decide) v vp (by simp [Result.obligs, vPair2.res, Oblig.all])
    have tr : RegsPreserved selRegs v (vPair2.res.toState v) := resRegs rfl v
    refine ⟨_, 5, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := vPair2.res) rfl v z).trans (vm z), ?_⟩
    constructor <;> simp only [Result.toState_getReg, vPair2.res, RegFile.get, E.eval, BinOp.eval, v5]
    exact bv_ofNat_add (u/8) 384
    exact bv_ofNat_add (u/8) 448
  · rename_i h
    have st1 := vblk 121 5 vPair01 rfl (by decide) v vp (by simp [Result.obligs, vPair01.res, Oblig.all])
    have tr : RegsPreserved selRegs v (vPair01.res.toState v) := resRegs rfl v
    refine ⟨_, 8, by decide, st.trans st1, rfl, vr.trans tr (by decide) (by decide),
      fun z => (resMem (r := vPair01.res) rfl v z).trans (vm z), ?_⟩
    have ha : BitVec.ofNat 64 (u/8) + 256#64 = BitVec.ofNat 64 (u/8 + 256) := bv_ofNat_add _ 256
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
      constructor <;> simp only [Result.toState_getReg, vPair01.res, RegFile.get, E.eval, BinOp.eval, v5, v25, ha]
    · exact bv_ofNat_add (u/8) 192
    · exact bv_ofNat_add (u/8 + 256) 0
    · exact bv_ofNat_add (u/8) 192
    · exact bv_ofNat_add (u/8 + 256) 64

theorem synthRunV (pc : s.pc = 0x2414#64) {j u : Nat} (hj : j < 3) (_hu : u < 512)
    (h : Live e r s) (arg : Args gd r q s)
    (x22 : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)) (x25 : s.getReg .x25 = BitVec.ofNat 64 j)
    (hc : u / 8 = gd.owner r % 64) :
    Sim s (do
      let a ← ask gd r (smOwner u (smFst j)) q
      let b ← ask gd r (smOwner u (smSnd j)) q
      pure (smSyn (smA j) a b)) 240 2 (Done e r) := by
  have hb := smFst_snd j
  have hf : smOwner u (smFst j) < 2^16 := by unfold smOwner; omega
  have hs : smOwner u (smSnd j) < 2^16 := by unfold smOwner; omega
  obtain ⟨v,k,hk,st,vp,vr,vm,v7,v26⟩ := pairRunV pc hj x22 x25 hc
  have st1 := vblk 128 3 vToFirst rfl (by decide) v vp (by simp [Result.obligs, vToFirst.res, Oblig.all])
  set w := vToFirst.res.toState v with hw
  have wr : RegsPreserved [.x1,.x7,.x11] v w := resRegs rfl v
  have wl := (h.step vr (memAll vm)).step wr (memAll (resMem rfl v))
  have w1 : w.getReg .x1 = 0x2448#64 := rfl
  have w11 : w.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (smOwner u (smFst j))) := by
    have v8 := (vr _ (by decide)).trans h.x8
    simp only [hw, Result.toState_getReg, vToFirst.res, RegFile.get, E.eval, BinOp.eval, v7, v8, BitVec.reduceToNat, Nat.reduceMod]
    exact word1 _ _ (lt_trans (posNat_lt gd.pos) (by decide)) hf
  have wp : w.pc = VF_PC_hash_merge_m := rfl
  clear_value w
  refine Sim.mono (K := 8 + (3 + (20 + (11 + (1 + (197 + 0)))))) (B := 1 + (1 + 0)) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 8 hk hk (Sim.steps st1 3 le_rfl le_rfl ?_)
  refine Sim.bind (firstCall wp wl ((arg.step vr).step wr) w11) ?_
  rintro x a ⟨xl,xp,xa,buf,xr⟩
  rw [w1] at xp
  have x26 := (xr _ (by decide)).trans ((wr _ (by decide)).trans v26)
  have xj := (xr _ (by decide)).trans ((wr _ (by decide)).trans ((vr _ (by decide)).trans x25))
  obtain ⟨y,st2,yp,yl,y25,ya,yb⟩ := copyRunV (xp.trans rfl) xl xa buf x26 hs
  refine Sim.steps st2 11 le_rfl le_rfl (Sim.bind (secondCallV yp yb) ?_)
  rintro z b ⟨zp,zb,zr,zm⟩
  obtain ⟨t, st3, done⟩ := synthEndV (yl.step zr zm) zp hj ((zr _ (by decide)).trans yb.x12)
    ((zr _ (by decide)).trans (y25.trans xj)) (keepSaved zm ya) zb
  exact Sim.steps st3 197 (by decide) le_rfl (Sim.pure done)

shrincs_block vm0         := symRun {} (vcut 88 3)   0x239c#64 16
shrincs_block vm1         := symRun {} (vcut 91 3)   0x23a8#64 16
shrincs_block vm2         := symRun {} (vcut 94 10)  0x23b4#64 20
shrincs_block vm3         := symRun {} (vcut 104 3)  0x23dc#64 16
shrincs_block vmChk       := symRun {} (vcut 107 2)  0x23e8#64 16
shrincs_block vBranchLane := symRun {} (vcut 109 3)  0x23f0#64 16
shrincs_block vRawCall    := symRun {} (vcut 112 1)  0x23fc#64 8
shrincs_block vRawRed     := symRun {} (vcut 113 2)  0x2400#64 8
shrincs_block vRawRet     := symRun {} (vcut 115 1)  0x2408#64 8
shrincs_block vOldCall    := symRun {} (vcut 116 1)  0x240c#64 8
shrincs_block vOldRed     := symRun {} (vcut 117 1)  0x2410#64 8
shrincs_block vOldNode    := symRun {} ((CODE_bgs_verify.drop 71).take 1) 0x1738#64 8

structure Ready (e : Env gd p) (r : Nat) (q : Node × Node) (s : MachineState) : Prop where
  live : Live e r s
  arg : Args gd r q s
  word : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.nat 0 (gd.owner r))
  ow : s.getReg .x22 = BitVec.ofNat 64 (gd.owner r)

def prepRegs : List Reg := [.x1,.x5,.x6,.x7,.x25,.x28]
theorem Ready.step (h : Ready e r q s) (hr : RegsPreserved prepRegs s t) (hm : ∀ a, t.getMem a = s.getMem a) :
    Ready e r q t :=
  ⟨h.live.step hr (memAll hm), h.arg.step hr, (hr _ (by decide)).trans h.word, (hr _ (by decide)).trans h.ow⟩

theorem plainRunV (pc : s.pc = 0x240c#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (chainNodeOf ans)) 40 1 (Done e r) := by
  have st := vblk 116 1 vOldCall rfl (by decide) s pc (by simp [Result.obligs, vOldCall.res, Oblig.all])
  set v := vOldCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x2410#64 := rfl
  have vp : v.pc = VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (20 + (1 + (1 + (17 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,_,_⟩
  rw [v1] at wp
  have st1 := vblk 117 1 vOldRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, vOldRed.res, Oblig.all])
  set u := vOldRed.res.toState w
  have ur : RegsPreserved [] w u := resRegs rfl w
  have um : ∀ z, u.getMem z = w.getMem z := resMem rfl w
  have ul := wl.step ur (memAll um)
  have st2 := blk 71 1 vOldNode rfl (by decide) u rfl (by simp [Result.obligs, vOldNode.res, Oblig.all])
  set x := vOldNode.res.toState u
  have xr : RegsPreserved [.x1] u x := resRegs rfl u
  have xm : ∀ z, x.getMem z = u.getMem z := resMem rfl u
  have xl := ul.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x173c#64 := rfl
  have xm0 : x.getMem ADDR_HOUT = wordAt a 0 := (xm _).trans ((um _).trans wa.w0)
  have xm1 : x.getMem (ADDR_HOUT + 8#64) = wordAt a 64 := (xm _).trans ((um _).trans wa.w1)
  have xm2 : x.getMem (ADDR_HOUT + 16#64) = wordAt a 128 := (xm _).trans ((um _).trans wa.w2)
  obtain ⟨y, st3, yp, y1, y2, y3, yr, ym⟩ :=
    houtNodeChain_specV codeAt_VF_hout_node_c1 codeAt_VF_hout_nodem x rfl ((xl.gp .x3 (by decide)).trans e.hgp) a xm0 xm1 xm2
  rw [x1] at yp
  exact Sim.steps st1 1 le_rfl le_rfl (Sim.steps st2 1 le_rfl le_rfl (Sim.steps st3 17 (by decide) le_rfl
    (Sim.pure ⟨xl.step yr (memAll ym), yp.trans rfl, y1, y2, y3⟩)))

theorem rawRunV (pc : s.pc = 0x23fc#64) (h : Ready e r q s) :
    Sim s (do let ans ← ask gd r (gd.owner r) q; pure (mergeNodeOf ans)) 78 1 (Done e r) := by
  have st := vblk 112 1 vRawCall rfl (by decide) s pc (by simp [Result.obligs, vRawCall.res, Oblig.all])
  set v := vRawCall.res.toState s
  have vh := h.step (t := v) (resRegs rfl s) (resMem rfl s)
  have v1 : v.getReg .x1 = 0x2400#64 := rfl
  have vp : v.pc = VF_PC_hash_merge_m := rfl
  clear_value v
  refine Sim.mono (K := 1 + (20 + (2 + (54 + (1 + 0))))) (B := 1 + 0) ?_ le_rfl le_rfl (fun _ _ h => h)
  refine Sim.steps st 1 le_rfl le_rfl (Sim.bind (firstCall vp vh.live vh.arg vh.word) ?_)
  rintro w a ⟨wl,wp,wa,buf,_⟩
  rw [v1] at wp
  have st1 := vblk 113 2 vRawRed rfl (by decide) w (wp.trans rfl) (by simp [Result.obligs, vRawRed.res, Oblig.all])
  set x := vRawRed.res.toState w
  have xr : RegsPreserved workV w x := resRegs rfl w
  have xm : ∀ z, x.getMem z = w.getMem z := resMem rfl w
  have xl := wl.step xr (memAll xm)
  have x1 : x.getReg .x1 = 0x2408#64 := rfl
  obtain ⟨y, st2, yp, yr, ym, yx, _⟩ := redRunV (s := x) rfl buf.x12 (by unfold Readable; decide)
    (keepOut (e := e) (memAll xm) wa)
  rw [x1] at yp
  have st3 := vblk 115 1 vRawRet rfl (by decide) y (yp.trans rfl) (by simp [Result.obligs, vRawRet.res, Oblig.all])
  have tr : RegsPreserved [] y (vRawRet.res.toState y) := resRegs rfl y
  have tl := (xl.step yr (memAll ym)).step tr (memAll (resMem rfl y))
  exact Sim.steps st1 2 le_rfl le_rfl (Sim.steps st2 54 (by decide) le_rfl (Sim.steps st3 1 le_rfl le_rfl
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

theorem dispatchV (hr : r < 15) (pc : s.pc = 0x239c#64) (h : Ready e r q s) :
    ∃ t k, k ≤ (if 2 ≤ r ∧ r < 14 then 21 else 3) ∧ Steps verifyImage s k k t ∧ Ready e r q t ∧
      t.pc = if smMasked r (child r (gd.owner r) (gd.ch.leaf r)) then 0x23f0#64 else 0x240c#64 := by
  have st0 := vblk 88 3 vm0 rfl (by decide) s pc (by simp [Result.obligs, vm0.res, Oblig.all])
  set u := vm0.res.toState s with hu
  have ur : RegsPreserved prepRegs s u := resRegs rfl s
  have um : ∀ a, u.getMem a = s.getMem a := resMem rfl s
  have uh := h.step ur um
  have up : u.pc = if 2 ≤ r ∧ r < 14 then 0x23a8#64 else 0x240c#64 := by
    simp only [hu, Result.toState_pc, vm0.res, E.eval, BinOp.eval, CmpOp.eval, h.live.x9]
    clear * - hr; revert r; decide +kernel
  by_cases mid : 2 ≤ r ∧ r < 14
  case neg =>
    rw [if_neg mid] at up
    have hsm : smMasked r (child r (gd.owner r) (gd.ch.leaf r)) = false :=
      Bool.eq_false_iff.mpr fun hm => mid (smMasked_round hm)
    exact ⟨u, 3, by simp [mid], st0, uh, by rw [hsm]; exact up⟩
  rw [if_pos mid] at up
  have u6 : u.getReg .x6 = BitVec.ofNat 64 (r - 2) := by
    simp only [hu, Result.toState_getReg, vm0.res, RegFile.get, E.eval, BinOp.eval, h.live.x9]
    rw [show (18446744073709551614#64 : Word) = BitVec.ofNat 64 (2^64-2) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
  clear_value u
  have st1 := vblk 91 3 vm1 rfl (by decide) u up (by simp [Result.obligs, vm1.res, Oblig.all])
  set v := vm1.res.toState u with hv
  have vr : RegsPreserved prepRegs u v := resRegs rfl u
  have vm : ∀ a, v.getMem a = u.getMem a := resMem rfl u
  have vh := uh.step vr vm
  have vp : v.pc = if smRest r < 2 then 0x23f0#64 else 0x23b4#64 := by
    simp only [hv, Result.toState_pc, vm1.res, E.eval, BinOp.eval, CmpOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  have hsmEq : smMasked r (child r (gd.owner r) (gd.ch.leaf r)) = decide (smAhead (child r (gd.owner r) (gd.ch.leaf r)) (smRest r) < 2) := by
    simp [smMasked, mid.1, mid.2]
  by_cases few : smRest r < 2
  · rw [if_pos few] at vp
    rw [hsmEq, decide_eq_true (maskFew _ _ few)]
    exact ⟨v, 6, by simp [mid], st0.trans st1, vh, vp⟩
  rw [if_neg few] at vp
  have v6 : v.getReg .x6 = BitVec.ofNat 64 ((r - 2) % 4) := by
    simp only [hv, Result.toState_getReg, vm1.res, RegFile.get, E.eval, BinOp.eval, u6]
    clear * - hr; revert r; decide +kernel
  clear_value v
  set tc := child r (gd.owner r) (gd.ch.leaf r) with htc
  have htc_lt : tc < 512 := Nat.mod_lt _ (by decide : 0 < 512)
  have hcb := (childBits gd r mid.1 mid.2).1
  have st2 := vblk 94 10 vm2 rfl (by decide) v vp (by simp [Result.obligs, vm2.res, Oblig.all])
  set w := vm2.res.toState v with hw
  have wr : RegsPreserved prepRegs v w := resRegs rfl v
  have wm : ∀ a, w.getMem a = v.getMem a := resMem rfl v
  have wh := vh.step wr wm
  have wp : w.pc = if smRest r = 3 then 0x23dc#64 else 0x23e8#64 := by
    simp only [hw, Result.toState_pc, vm2.res, E.eval, BinOp.eval, CmpOp.eval, v6]
    clear * - hr; revert r; decide +kernel
  have w5 : w.getReg .x5 = BitVec.ofNat 64 tc := by
    simp only [hw, Result.toState_getReg, vm2.res, RegFile.get, E.eval, BinOp.eval, vh.ow, vh.live.leaf]
    exact hcb
  have w7 : w.getReg .x7 = countW (BitVec.ofNat 64 tc) := by
    simp only [hw, Result.toState_getReg, vm2.res, RegFile.get, E.eval, BinOp.eval, vh.ow, vh.live.leaf,
      BitVec.reduceToNat, Nat.reduceMod]
    rw [hcb]; rfl
  clear_value w
  have chkTail : ∀ (x : MachineState), x.pc = 0x23e8#64 → Ready e r q x →
      testW (x.getReg .x7) 2#64 = flag (decide (smAhead tc (smRest r) < 2)) →
      ∃ t, Steps verifyImage x 2 2 t ∧ Ready e r q t ∧
        t.pc = if smMasked r tc then 0x23f0#64 else 0x240c#64 := by
    intro x xp xh x7
    have stc := vblk 107 2 vmChk rfl (by decide) x xp (by simp [Result.obligs, vmChk.res, Oblig.all])
    refine ⟨vmChk.res.toState x, stc, xh.step (resRegs rfl x) (resMem rfl x), ?_⟩
    rw [hsmEq]
    simp only [Result.toState_pc, vmChk.res, E.eval, BinOp.eval, CmpOp.eval]
    change (if (testW (x.getReg .x7) 2#64 == 0#64) = true then 0x240c#64 else 0x23f0#64) = _
    rw [x7]
    cases decide (smAhead tc (smRest r) < 2) <;> rfl
  split at wp
  · rename_i h3
    have st3 := vblk 104 3 vm3 rfl (by decide) w wp (by simp [Result.obligs, vm3.res, Oblig.all])
    set x := vm3.res.toState w with hx
    have xh := wh.step (resRegs rfl w) (resMem (r := vm3.res) rfl w)
    have x7 : testW (x.getReg .x7) 2#64 = flag (decide (smAhead tc (smRest r) < 2)) := by
      simp only [hx, Result.toState_getReg, vm3.res, RegFile.get, E.eval, BinOp.eval, w7, w5, h3]
      exact (maskDigits tc htc_lt).2
    obtain ⟨t, stc, th, tp⟩ := chkTail x rfl xh x7
    exact ⟨t, 21, by simp [mid], (((st0.trans st1).trans st2).trans st3).trans stc, th, tp⟩
  · rename_i h3
    have h2 : smRest r = 2 := by unfold smRest at *; omega
    have w7' : testW (w.getReg .x7) 2#64 = flag (decide (smAhead tc (smRest r) < 2)) := by
      rw [w7, h2]; exact (maskDigits tc htc_lt).1
    obtain ⟨t, stc, th, tp⟩ := chkTail w wp wh w7'
    exact ⟨t, 18, by simp [mid], ((st0.trans st1).trans st2).trans stc, th, tp⟩

theorem mergeRunV (hr : r < 15) (pc : s.pc = 0x239c#64) (h : Ready e r q s) :
    Sim s (ftsVerifyMergeM gd.pos.nat r (gd.owner r) (gd.ch.leaf r) q)
      (if 2 ≤ r ∧ r < 14 then 264 else 43) (if 2 ≤ r ∧ r < 14 then 2 else 1) (Done e r) := by
  obtain ⟨v, k, hk, st, vh, vp⟩ := dispatchV hr pc h
  by_cases mid : 2 ≤ r ∧ r < 14
  case neg =>
    have hsm : smMasked r (child r (gd.owner r) (gd.ch.leaf r)) = false :=
      Bool.eq_false_iff.mpr fun hm => mid (smMasked_round hm)
    simp only [if_neg mid] at hk ⊢
    rw [hsm] at vp
    unfold ftsVerifyMergeM smExtra
    simp only [hsm, Bool.false_and, Bool.false_eq_true, if_false]
    exact Sim.steps st 3 hk hk (plainRunV vp vh)
  simp only [if_pos mid] at hk ⊢
  refine Sim.steps (K := 243) st 21 hk hk ?_
  unfold ftsVerifyMergeM smExtra
  dsimp only
  split at vp
  · rename_i hm
    have st1 := vblk 109 3 vBranchLane rfl (by decide) v vp (by simp [Result.obligs, vBranchLane.res, Oblig.all])
    set w := vBranchLane.res.toState v with hw
    have wh := vh.step (t := w) (resRegs rfl v) (resMem rfl v)
    have hl := owner_lt gd r
    have w25 : w.getReg .x25 = BitVec.ofNat 64 (smLane (gd.owner r)) := by
      simp only [hw, Result.toState_getReg, vBranchLane.res, RegFile.get, E.eval, BinOp.eval, vh.ow, BitVec.reduceToNat, Nat.reduceMod]
      exact bv_shr_ofNat_eq _ 6 (by omega)
    have wp : w.pc = if smLane (gd.owner r) < 3 then 0x2414#64 else 0x23fc#64 := by
      simp only [hw, Result.toState_pc, vBranchLane.res, E.eval, CmpOp.eval, BinOp.eval, vh.ow,
        BitVec.reduceToNat, Nat.reduceMod, bv_shr_ofNat_eq _ 6 (by omega : gd.owner r < 2^64)]
      have bound : smLane (gd.owner r) < 8 := by unfold smLane; omega
      change (if ((if (BitVec.ofNat 64 (smLane (gd.owner r))).ult 3#64 then 1#64 else 0#64) != 0#64)
        then 0x2414#64 else 0x23fc#64) = _
      generalize smLane (gd.owner r) = j at bound ⊢
      clear * - bound; revert j; decide
    clear_value w
    refine Sim.steps (K := 240) st1 3 le_rfl le_rfl ?_
    split at wp
    · rename_i hj
      obtain ⟨lo, hi⟩ := smMasked_round hm
      simp only [hm, hj, decide_true, Bool.and_self, if_true]
      exact synthRunV wp hj (Nat.mod_lt _ (by decide : 0 < 512)) wh.live wh.arg wh.ow w25 (childBits gd r lo hi).2
    · rename_i hj
      simp only [hm, hj, decide_false, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      exact (rawRunV wp wh).mono (by decide) (by decide) (fun _ _ x => x)
  · rename_i hm
    have hn := Bool.eq_false_iff.mpr hm
    simp only [hn, Bool.false_and, Bool.false_eq_true, if_false]
    exact (plainRunV vp vh).mono (by decide) (by decide) (fun _ _ x => x)

end ShrincsGolfCandidate.S2769.Machine.FtsVerP

end SmVerify
