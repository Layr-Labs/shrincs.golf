-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.Machine.SmRed

/-! Three-word arithmetic used by the shared-merge synthesizer. -/
namespace ShrincsGolfCandidate.S2769.Machine.SM
open RiscvZkvm.Rv64 ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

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
