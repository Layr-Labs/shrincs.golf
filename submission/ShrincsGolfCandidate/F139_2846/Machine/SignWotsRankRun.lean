import ShrincsGolfCandidate.F139_2846.Machine.WotsRank
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers
import ShrincsGolfCandidate.F139_2846.Machine.AutoLayout

namespace ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

private abbrev clobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

shrincs_block initBlock := symRun {} sign_block_2284 0x2284#64 6
shrincs_block cmpBlock := symRun {} sign_block_229c 0x229c#64 1
shrincs_block highBlock := symRun {} sign_block_22a0 0x22a0#64 2
shrincs_block lowBlock := symRun {} sign_block_22a8 0x22a8#64 1
shrincs_block subBlock := symRun {} sign_block_22ac 0x22ac#64 13

private abbrev rankBits (s : MachineState) := s.getReg .x11 ++ s.getReg .x10
private abbrev divisorBits (s : MachineState) := s.getReg .x13 ++ s.getReg .x14

private theorem append_nat (hi lo : Word) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ 64 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift lo.isLt, Nat.add_comm]

private theorem cmp_limb (a b c d : Word) :
    (if a = c then BitVec.ult b d else BitVec.ult a c) = BitVec.ult (a ++ b) (c ++ d) := by
  by_cases h : a = c
  · subst c
    simp [BitVec.ult, append_nat]
  · have hne : a.toNat ≠ c.toNat := fun he => h (BitVec.eq_of_toNat_eq he)
    simp only [if_neg h, BitVec.ult, append_nat]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have := b.isLt
    have := d.isLt
    omega

private theorem compare (s : MachineState) (hp : s.pc = 0x229c#64) :
    ∃ k t, k ≤ 3 ∧ Steps signImage s k k t ∧ t.pc = 0x22ac#64 ∧
      t.getReg .x15 = (if BitVec.ult (rankBits s) (divisorBits s) then 1#64 else 0#64) ∧
      RegsPreserved [.x15] s t ∧ t.mem = s.mem := by
  let u := cmpBlock.res.toState s
  have hsu : Steps signImage s 1 1 u :=
    symRun_sound cmpBlock codeAt_sign_block_229c s hp (by simp [Result.obligs, cmpBlock.res, Oblig.all])
  have hup : u.pc = if s.getReg .x11 = s.getReg .x13 then 0x22a8#64 else 0x22a0#64 := by
    change (if CmpOp.eval .eq (s.getReg .x11) (s.getReg .x13) then _ else _) = _
    simp [CmpOp.eval, E.eval]
  have hsuReg : RegsPreserved [.x15] s u :=
    SymState.regsPreserved (st := cmpBlock.res.st) rfl s _
  by_cases he : s.getReg .x11 = s.getReg .x13
  · rw [if_pos he] at hup
    have hut := symRun_sound lowBlock codeAt_sign_block_22a8 u hup
      (by simp [Result.obligs, lowBlock.res, Oblig.all])
    refine ⟨2, _, by decide, hsu.trans hut, rfl, ?_,
      hsuReg.trans (SymState.regsPreserved (st := lowBlock.res.st) rfl u _) (fun _ h => h) (fun _ h => h), rfl⟩
    change (if BitVec.ult (s.getReg .x10) (s.getReg .x14) then 1#64 else 0#64) = _
    rw [← cmp_limb, if_pos he]
  · rw [if_neg he] at hup
    have hut := symRun_sound highBlock codeAt_sign_block_22a0 u hup
      (by simp [Result.obligs, highBlock.res, Oblig.all])
    refine ⟨3, _, le_rfl, hsu.trans hut, rfl, ?_,
      hsuReg.trans (SymState.regsPreserved (st := highBlock.res.st) rfl u _) (fun _ h => h) (fun _ h => h), rfl⟩
    change (if BitVec.ult (s.getReg .x11) (s.getReg .x13) then 1#64 else 0#64) = _
    rw [← cmp_limb, if_neg he]

private theorem twoLimbMod (high low : Nat) (hl : low < 2 ^ 64) :
    (high * 2 ^ 64 + low) % 2 ^ (64 + 64) = (high % 2 ^ 64) * 2 ^ 64 + low := by
  have hh := Nat.mod_add_div high (2 ^ 64)
  have he : high * 2 ^ 64 + low =
      (high % 2 ^ 64) * 2 ^ 64 + low + 2 ^ (64 + 64) * (high / 2 ^ 64) := by
    calc
      high * 2 ^ 64 + low =
          (high % 2 ^ 64 + 2 ^ 64 * (high / 2 ^ 64)) * 2 ^ 64 + low :=
        congrArg (fun x => x * 2 ^ 64 + low) hh.symm
      _ = _ := by rw [pow_add]; ring
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have := Nat.mod_lt high (by decide : 0 < 2 ^ 64)
  omega

private theorem sub_limb (a b c d : Word) :
    ((a - c - (if BitVec.ult b d then 1#64 else 0#64)) ++ (b - d)) =
      (a ++ b) - (c ++ d) := by
  let borrow : Word := if b.ult d then 1#64 else 0#64
  let high := a - c - borrow
  let low := b - d
  change (high ++ low) = (a ++ b) - (c ++ d)
  apply BitVec.eq_sub_iff_add_eq.mpr
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, append_nat]
  have hh : high + borrow + c = a := by
    dsimp only [high]
    rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have hhigh := congrArg BitVec.toNat hh
  simp only [BitVec.toNat_add, Nat.mod_add_mod] at hhigh
  have hlow : low.toNat + d.toNat = b.toNat + borrow.toNat * 2 ^ 64 := by
    have hb := b.isLt
    have hd := d.isLt
    simp only [low, borrow, BitVec.toNat_sub, BitVec.ult, decide_eq_true_eq]
    split <;> (simp only [BitVec.toNat_ofNat]; omega)
  rw [show high.toNat * 2 ^ 64 + low.toNat + (c.toNat * 2 ^ 64 + d.toNat) =
    (high.toNat + borrow.toNat + c.toNat) * 2 ^ 64 + b.toNat by
      calc
        _ = (high.toNat + c.toNat) * 2 ^ 64 + (low.toNat + d.toNat) := by ring
        _ = _ := by rw [hlow]; ring,
    twoLimbMod _ _ b.isLt, hhigh]

private theorem half_limb (c d : Word) :
    (c >>> 1) ++ ((d >>> 1) ||| (c <<< 63)) = (c ++ d) >>> 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases hlo : i < 63
  · simp [show i < 64 by omega, show 1 + i < 64 by omega, hlo]
  · by_cases hi : i < 64
    · have he : i = 63 := by omega
      subst i
      simp
    · simp [hi, show ¬1 + i < 64 by omega, show 1 + (i - 64) = 1 + i - 64 by omega]

private theorem shift_limb (c d : Word) :
    ((c <<< 16) ||| (d >>> 48)) ++ (d <<< 16) = (c ++ d) <<< 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h₁ : i < 64
  · simp [h₁, show i - 16 < 64 by omega]
  · have hi' : i - 64 < 64 := by omega
    by_cases h₂ : i < 80
    · simp [h₁, hi', show ¬i < 16 by omega, show i - 64 < 16 by omega,
        show i - 16 < 64 by omega, show 48 + (i - 64) = i - 16 by omega]
    · have hz := BitVec.getLsbD_of_ge d (48 + (i - 64)) (by omega)
      simp [h₁, hi', hz, show ¬i < 16 by omega, show ¬i - 64 < 16 by omega,
        show ¬i - 16 < 64 by omega, show i - 64 - 16 = i - 16 - 64 by omega]

private theorem decrement (n : Nat) (hn : n < 17) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 (n + 1)) 0xffffffffffffffff#64 =
      BitVec.ofNat 64 n := by
  interval_cases n <;> decide

private theorem round (s : MachineState) (n : Nat) (hn : n < 17)
    (hp : s.pc = 0x229c#64) (hc : s.getReg .x12 = BitVec.ofNat 64 (n + 1)) :
    ∃ k t, k ≤ 16 ∧ Steps signImage s k k t ∧
      t.pc = (if n = 0 then 0x22e0#64 else 0x229c#64) ∧
      t.getReg .x12 = BitVec.ofNat 64 n ∧
      rankBits t = (if (rankBits s).ult (divisorBits s) then rankBits s else rankBits s - divisorBits s) ∧
      divisorBits t = divisorBits s >>> 1 ∧ RegsPreserved clobbers s t ∧ t.mem = s.mem := by
  obtain ⟨k, u, hk, hsu, hup, huCmp, huReg, huMem⟩ := compare s hp
  let t := subBlock.res.toState u
  have hut : Steps signImage u 13 13 t :=
    symRun_sound subBlock codeAt_sign_block_22ac u hup (by simp [Result.obligs, subBlock.res, Oblig.all])
  have hu₁₂ : u.getReg .x12 = BitVec.ofNat 64 (n + 1) := (huReg _ (by decide)).trans hc
  have hcnt : t.getReg .x12 = BitVec.ofNat 64 n := by
    change BinOp.eval (.w .add) (u.getReg .x12) 0xffffffffffffffff#64 = _
    rw [hu₁₂, decrement n hn]
  have hRegs : RegsPreserved clobbers u t :=
    SymState.regsPreserved (st := subBlock.res.st) rfl u _
  have hpc : t.pc = (if n = 0 then 0x22e0#64 else 0x229c#64) := by
    change (if CmpOp.eval .ne (t.getReg .x12) 0#64 then _ else _) = _
    have hz : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
      interval_cases n <;> decide
    simp [hcnt, CmpOp.eval, hz, E.eval]
  have hrank : rankBits t =
      (if (rankBits s).ult (divisorBits s) then rankBits s else rankBits s - divisorBits s) := by
    let mask := u.getReg .x15 + 0xffffffffffffffff#64
    change ((u.getReg .x11 - (mask &&& u.getReg .x13) -
      (if BitVec.ult (u.getReg .x10) (mask &&& u.getReg .x14) then 1#64 else 0#64)) ++
      (u.getReg .x10 - (mask &&& u.getReg .x14))) =
      (if (rankBits s).ult (divisorBits s) then rankBits s else rankBits s - divisorBits s)
    rw [sub_limb]
    have hu₁₀ := huReg .x10 (by decide)
    have hu₁₁ := huReg .x11 (by decide)
    have hu₁₃ := huReg .x13 (by decide)
    have hu₁₄ := huReg .x14 (by decide)
    simp only [hu₁₀, hu₁₁, hu₁₃, hu₁₄, mask, huCmp]
    have hmask (w : Word) : 0xffffffffffffffff#64 &&& w = w := BitVec.allOnes_and
    split <;> simp [hmask, divisorBits]
  have hdiv : divisorBits t = divisorBits s >>> 1 := by
    change ((u.getReg .x13 >>> 1) ++ ((u.getReg .x14 >>> 1) ||| (u.getReg .x13 <<< 63))) =
      divisorBits s >>> 1
    rw [half_limb, huReg .x13 (by decide), huReg .x14 (by decide)]
  exact ⟨k + 13, t, by omega, hsu.trans hut, hpc, hcnt, hrank, hdiv,
    huReg.trans hRegs (fun r hr => reg_mem_of_subset (by decide) hr) (fun _ h => h), huMem⟩

private theorem loop (s : MachineState) (n m : Nat) (hn : n ≤ 17)
    (hp : s.pc = (if n = 0 then 0x22e0#64 else 0x229c#64))
    (hc : s.getReg .x12 = BitVec.ofNat 64 n)
    (hd : 0 < n → (divisorBits s).toNat = m * 2 ^ (n - 1)) :
    ∃ k t, k ≤ 16 * n ∧ Steps signImage s k k t ∧ t.pc = 0x22e0#64 ∧
      (rankBits t).toNat = WotsRank.reduceRank m n (rankBits s).toNat ∧
      RegsPreserved clobbers s t ∧ t.mem = s.mem := by
  induction n generalizing s with
  | zero =>
    exact ⟨0, s, le_rfl, Steps.refl s, hp, rfl, RegsPreserved.refl _ _, rfl⟩
  | succ n ih =>
    simp only [Nat.succ_ne_zero, if_false] at hp
    obtain ⟨k, u, hk, hsu, hup, huc, huRank, huDiv, huReg, huMem⟩ :=
      round s n (by omega) hp hc
    have hsDiv : (divisorBits s).toNat = m * 2 ^ n := hd (by omega)
    have huDiv' (h : 0 < n) : (divisorBits u).toNat = m * 2 ^ (n - 1) := by
      rw [huDiv, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hsDiv,
        show n = n - 1 + 1 by omega, pow_succ, ← Nat.mul_assoc]
      simp
    obtain ⟨j, t, hj, hut, htp, htRank, htReg, htMem⟩ := ih u (by omega) hup huc huDiv'
    refine ⟨k + j, t, by omega, hsu.trans hut, htp, ?_,
      huReg.trans htReg (fun _ h => h) (fun _ h => h), htMem.trans huMem⟩
    rw [htRank, huRank, WotsRank.reduceRank]
    rw [← hsDiv]
    rw [show (rankBits s).ult (divisorBits s) =
      decide ((rankBits s).toNat < (divisorBits s).toNat) from rfl]
    simp only [decide_eq_true_eq]
    by_cases hlt : (rankBits s).toNat < (divisorBits s).toNat
    · rw [if_pos hlt, if_neg (Nat.not_le_of_lt hlt)]
    · have hle := Nat.le_of_not_gt hlt
      have hsub : ((rankBits s) - (divisorBits s)).toNat =
          (rankBits s).toNat - (divisorBits s).toNat := by
        rw [BitVec.toNat_sub]
        have hr := (rankBits s).isLt
        rw [show 2 ^ (64 + 64) - (divisorBits s).toNat + (rankBits s).toNat =
          ((rankBits s).toNat - (divisorBits s).toNat) + 2 ^ 128 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [if_neg hlt, if_pos hle, hsub]

/-- The signer reduces its accepted 128-bit rank using exactly 17 shifted divisors. -/
theorem reduce_rank_spec (s : MachineState) (m : Nat) (hp : s.pc = 0x2284#64)
    (hm : (s.getReg .x13 ++ s.getReg .x12).toNat = m)
    (hfit : m * 2 ^ 16 < 2 ^ 128)
    (hn : (rankBits s).toNat < m * 2 ^ 17) :
    ∃ k t, k ≤ 279 ∧ Steps signImage s k k t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      (rankBits t).toNat = (rankBits s).toNat % m ∧
      RegsPreserved clobbers s t ∧ t.mem = s.mem := by
  let u := initBlock.res.toState s
  have hsu' : Steps signImage s 6 6 u :=
    symRun_sound initBlock codeAt_sign_block_2284 s hp (by simp [Result.obligs, initBlock.res, Oblig.all])
  have hup : u.pc = 0x229c#64 := rfl
  have huc : u.getReg .x12 = 17#64 := rfl
  have hud (_ : 0 < 17) : (divisorBits u).toNat = m * 2 ^ (17 - 1) := by
    change (((s.getReg .x13 <<< 16) ||| (s.getReg .x12 >>> 48)) ++
      (s.getReg .x12 <<< 16)).toNat = _
    rw [shift_limb, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hm, Nat.mod_eq_of_lt hfit]
  obtain ⟨k, t, hk, hut, htp, htr, htreg, htmem⟩ :=
    loop u 17 m le_rfl hup huc hud
  have hur : RegsPreserved clobbers s u :=
    SymState.regsPreserved (st := initBlock.res.st) rfl s _
  have hk' : k ≤ 272 := hk
  have hret := Steps.of_ret codeAt_sign_block_22e0 0 rfl t htp
  refine ⟨6 + k + 1, _, by omega, (hsu'.trans hut).trans hret,
    congrArg (fun w : Word => w &&& ~~~1#64) ((htreg .x1 (by decide)).trans (hur .x1 (by decide))),
    htr.trans (WotsRank.reduceRank_eq_mod m 17 (rankBits s).toNat hn),
    hur.trans htreg (fun _ h => h) (fun _ h => h), htmem⟩

/-- An accepted digest produces the rank consumed by the fixed-sum unranker. -/
theorem reduce_accepted_rank_spec (s : MachineState) (l : Fin 4) (a : BitVec 256)
    (hp : s.pc = 0x2284#64) (valid : wotsValidAns l a = true)
    (hm : (s.getReg .x13 ++ s.getReg .x12).toNat = layerCount l)
    (ha : (rankBits s).toNat = lo128 a) :
    ∃ k t, k ≤ 279 ∧ Steps signImage s k k t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ (rankBits t).toNat = (wotsRank l a).val ∧
      RegsPreserved clobbers s t ∧ t.mem = s.mem := by
  have hv := (wotsValidAns_iff l a).mp valid
  have hk : htKr l ≤ 2 ^ 17 := by fin_cases l <;> decide
  have hlimit : (rankBits s).toNat < layerCount l * 2 ^ 17 := by
    rw [ha, Nat.mul_comm]
    exact hv.1.trans_le (Nat.mul_le_mul_right _ hk)
  obtain ⟨k, t, hsteps, hst, hpc, hrank, hregs, hmem⟩ :=
    reduce_rank_spec s (layerCount l) hp hm (WotsRank.shifted_divisor_fits l) hlimit
  exact ⟨k, t, hsteps, hst, hpc, hrank.trans (congrArg (· % layerCount l) ha), hregs, hmem⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignWotsRankRun
