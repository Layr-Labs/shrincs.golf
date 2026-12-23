-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours)
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): shared 20w/13w mod91Sub/mod91Red subroutine in samplerCode & advanceCode; add192 & twinsDesc placed in freed holes; SFit.once (+9) & SFit.trial (250 -> 255).
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): bump SFit.fresh/hit for shared fold-walk subroutine (+2 cyc/step, +1 cyc/put).
-- Modified 2026-12-19 (Yukon, S-Wa: the signer's plain and absorbing walks merged behind one gate word; ours, after the key generator's v7)
-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S54.Sampler

namespace ShrincsGolfCandidate.S2769.Machine.StrideRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S54

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def mod91Sub : List (BitVec 32) := [
  0x01b4d313#32, 0x02549493#32, 0x0254d493#32, 0x02730333#32, 0x00640433#32,
  0x00643333#32, 0x006484b3#32, 0x407002b3#32, 0x00543333#32, 0x00134313#32,
  0x00648333#32, 0x01b35313#32, 0x40600333#32, 0x00737333#32, 0x00640433#32,
  0x00643333#32, 0x006484b3#32, 0x02549493#32, 0x0254d493#32, 0x00008067#32]

def mod91Red : List (BitVec 32) := mod91Sub.drop 7

def add192Code : List (BitVec 32) := [
  0x00c787b3#32, 0x00a686b3#32, 0x00a6b333#32, 0x00b70733#32, 0x00b733b3#32,
  0x00670733#32, 0x00673333#32, 0x007787b3#32, 0x006787b3#32, 0x000f0067#32]

def twinsDescCode : List (BitVec 32) := [
  0xb54ff0ef#32, 0x00141413#32, 0x00541393#32, 0x013383b3#32, 0x00f3bc23#32,
  0x0303bc23#32, 0xd78ff06f#32]

def samplerCode : List (BitVec 32) := [
  0x01053403#32, 0x01853483#32, 0x02e00393#32, 0x02c000ef#32,
  0x00040913#32, 0x00048993#32, 0x00053403#32, 0x00853483#32, 0x02d00393#32, 0x014000ef#32,
  0x00190913#32, 0x00193313#32, 0x006989b3#32, 0x07c0006f#32] ++
  mod91Sub ++ add192Code

def advanceCode : List (BitVec 32) := [
  0x01240433#32, 0x01243333#32, 0x013484b3#32, 0x006484b3#32, 0x02d00393#32,
  0xec1ff0ef#32, 0x0240006f#32] ++ twinsDescCode ++ [0x00000013#32]

shrincs_block mod91RedBlk := symRun {} (mod91Red.take 12) 0x1000#64 12
shrincs_block mod91SubBlk := symRun {} (mod91Sub.take 19) 0x1000#64 19
shrincs_block sampHead1Blk := symRun {} (samplerCode.take 3) 0x1000#64 3
shrincs_block sampHead2Blk := symRun {} ((samplerCode.drop 4).take 5) 0x1000#64 5
shrincs_block sampTailBlk := symRun {} ((samplerCode.drop 10).take 4) 0x1000#64 4
shrincs_block advHeadBlk := symRun {} (advanceCode.take 5) 0x1000#64 5
shrincs_block advExitBlk := symRun {} ((advanceCode.drop 6).take 1) 0x1000#64 1

def value (x y : Word) : Nat := x.toNat + 2^64 * y.toNat

def carry (x y : Word) : Word := if (x+y).ult y then 1 else 0

private theorem carry_eq (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat ∧
    (carry x y).toNat ≤ 1 := by
  have := x.isLt
  have := y.isLt
  simp only [carry, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

def correction (x y : Word) (k : Nat) : Word :=
  let b : Word := if x.ult (BitVec.ofNat 64 (2^64-k)) then 1 else 0
  (0 - ((y + (b ^^^ 1)) >>> 27)) &&& BitVec.ofNat 64 k

private theorem correction_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46)
    (h : value x y < 2 * (2^91-k)) :
    correction x y k = if value x y < 2^91-k then 0 else BitVec.ofNat 64 k := by
  have := x.isLt
  let b : Word := if x.ult (BitVec.ofNat 64 (2^64-k)) then 1 else 0
  have e : (y + (b ^^^ 1)) >>> 27 =
      (if value x y < 2^91-k then (0 : Word) else 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      b, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    unfold value at *
    split_ifs <;> simp only [BitVec.reduceXOr, BitVec.reduceToNat] <;> omega
  change ((0 : Word) - ((y + (b ^^^ 1)) >>> 27)) &&& BitVec.ofNat 64 k = _
  rw [e]
  split <;> rcases hk with rfl | rfl <;> rfl

def reduce (x y : Word) (k : Nat) : Word × Word :=
  let c := correction x y k
  (x+c, ((y + carry x c) <<< 37) >>> 37)

theorem reduce_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46)
    (h : value x y < 2 * (2^91-k)) :
    value (reduce x y k).1 (reduce x y k).2 = value x y % (2^91-k) := by
  have hc := carry_eq x (correction x y k)
  simp only [reduce, value, bv_shl_shr_toNat _ _ (by decide : 37 < 64), BitVec.toNat_add
    (x := y)]
  rw [correction_eq x y k hk h] at hc ⊢
  have := x.isLt
  unfold value at *
  split_ifs at hc ⊢
  · rw [Nat.mod_eq_of_lt (by assumption : x.toNat + 2^64 * y.toNat < 2^91-k)]
    simp only [BitVec.reduceToNat] at hc
    have hb : (y.toNat + (carry x 0).toNat) % 2^64 < 2^27 := by omega
    rw [Nat.mod_eq_of_lt hb]
    omega
  · rcases hk with rfl | rfl <;> simp only [BitVec.toNat_ofNat] at hc <;> omega

def half (x y : Word) (k : Nat) : Word × Word :=
  let z := (y >>> 27) * BitVec.ofNat 64 k
  reduce (x+z) (((y <<< 37) >>> 37) + carry x z) k

theorem half_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46) :
    value (half x y k).1 (half x y k).2 = value x y % (2^91-k) := by
  let z := (y >>> 27) * BitVec.ofNat 64 k
  let high := ((y <<< 37) >>> 37) + carry x z
  have hz : z.toNat = y.toNat / 2^27 * k := by
    have := y.isLt
    simp only [z, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    rcases hk with rfl | rfl <;> omega
  have hc := carry_eq x z
  rw [hz] at hc
  have hx := x.isLt
  have hy := y.isLt
  have hh : high.toNat = y.toNat % 2^27 + (carry x z).toNat := by
    rw [show high = _ from rfl, BitVec.toNat_add, bv_shl_shr_toNat _ 37 (by decide)]
    omega
  have h : value (x+z) high < 2 * (2^91-k) := by
    unfold value
    rcases hk with rfl | rfl <;> omega
  have he : value x y = value (x+z) high + (2^91-k) * (y.toNat / 2^27) := by
    unfold value
    rcases hk with rfl | rfl <;> omega
  exact (reduce_eq _ _ _ hk h).trans (by rw [he, Nat.add_mul_mod_self_left])

def advance (x y u v : Word) : Word × Word :=
  reduce (x+u) (y+v+carry x u) 45

theorem advance_eq (x y u v : Word) (hx : value x y < modulus) (hu : value u v < modulus) :
    value (advance x y u v).1 (advance x y u v).2 = (value x y + value u v) % modulus := by
  have hc := carry_eq x u
  have he : value (x+u) (y+v+carry x u) = value x y + value u v := by
    unfold value modulus at *
    rw [BitVec.toNat_add (y+v), BitVec.toNat_add y]
    omega
  have h : value (x+u) (y+v+carry x u) < 2 * modulus := by omega
  exact (reduce_eq _ _ 45 (Or.inl rfl) h).trans (by rw [he]; rfl)

def Holds (s : MachineState) (seed : Seed) (i : Nat) : Prop :=
  value (s.getReg .x8) (s.getReg .x9) = (lineG seed i).val ∧
  value (s.getReg .x18) (s.getReg .x19) = seed.2.val.val

private theorem jal1_step {im : Image} {pc : Word} {w : BitVec 32} {d : BitVec 21}
    (hc : CodeAt im pc [w]) (hd : decodeInstruction w = some (.base (.JAL .x1 d)))
    (s : MachineState) (hp : s.pc = pc) :
    Steps im s 1 1 ((s.setReg .x1 (pc + 4#64)).setPC (pc + signExtend21 d)) := by
  have hf : fetch im s = some (.base (.JAL .x1 d)) :=
    (CodeAt.fetch_at hc 0 w rfl s (hp.trans (BitVec.add_zero pc).symm)).trans hd
  have hs : ordinaryStep s (.base (.JAL .x1 d)) =
      some ((s.setReg .x1 (pc + 4#64)).setPC (pc + signExtend21 d)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hp]
  exact Steps.step hf hs (Steps.refl _)

private theorem jalr1_step {im : Image} {pc : Word}
    (hc : CodeAt im pc [0x00008067#32]) (s : MachineState) (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x1 0)) :=
    (CodeAt.fetch_at hc 0 0x00008067#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x1 0)) =
      some (s.setPC (s.getReg .x1 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem setReg_setPC_x1_ne (st : MachineState) (v p : Word) :
    RegsPreserved [.x1] st ((st.setReg .x1 v).setPC p) := fun r hr => by
  have hne : r ≠ .x1 := fun h => hr (by simp [h])
  cases r <;> first | exact absurd rfl hne | rfl

private theorem pc_even_off {im : Image} {pc : Word} {xs : List (BitVec 32)}
    (hc : CodeAt im pc xs) (off : Nat) (ho : off % 2 = 0) :
    (pc + BitVec.ofNat 64 off) &&& ~~~1#64 = pc + BitVec.ofNat 64 off := by
  have ha : pc.toNat % 4 = 0 := hc.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (pc + BitVec.ofNat 64 off).toNat &&& (2 * (2 ^ 63 - 1)) = _
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero => simp [Nat.testBit_zero]; omega
  | succ j =>
    rw [Nat.testBit_succ (2 * (2 ^ 63 - 1)), Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 63
    · simp [hj]
    · have hlt := (pc + BitVec.ofNat 64 off).isLt
      have hf : (pc + BitVec.ofNat 64 off).toNat.testBit (j + 1) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]; simp

theorem mod91Red_run {im : Image} {pc : Word} (code : CodeAt im pc mod91Red)
    (s : MachineState) (hp : s.pc = pc) (k : Nat) (hk : k = 45 ∨ k = 46)
    (rk : s.getReg .x7 = BitVec.ofNat 64 k) :
    ∃ t, Steps im s 13 13 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x8 = (reduce (s.getReg .x8) (s.getReg .x9) k).1 ∧
      t.getReg .x9 = (reduce (s.getReg .x8) (s.getReg .x9) k).2 ∧
      RegsPreserved [.x5, .x6, .x8, .x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c0 : CodeAt im pc (mod91Red.take 12) := by
    have h := CodeAt.sub code 0 12 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have c1 : CodeAt im (pc + 48#64) [0x00008067#32] := CodeAt.sub code 12 1 (by decide)
  have r0 := symRun_reloc mod91RedBlk (by decide) c0 s hp trivial
  let u := mod91RedBlk.res.st.toState s (mod91RedBlk.res.pc.eval s + (pc - 0x1000#64))
  have pu : u.pc = pc + 48#64 := bv_reloc_pc0 pc 48
  have r1 := jalr1_step c1 u pu
  have gu : RegsPreserved [.x5, .x6, .x8, .x9] s u := SymState.regsPreserved rfl s _
  have hneg : (0#64 : Word) - BitVec.ofNat 64 k = BitVec.ofNat 64 (2^64 - k) := by
    rcases hk with rfl | rfl <;> rfl
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), r0.trans r1,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [gu .x1 (by decide)], ?_, ?_, gu, fun _ => rfl⟩
  · rw [MachineState.getReg_setPC]
    simp only [u, SymState.toState_getReg, mod91RedBlk.res, RegFile.get, E.eval, BinOp.eval, rk, hneg]
    rfl
  · rw [MachineState.getReg_setPC]
    simp only [u, SymState.toState_getReg, mod91RedBlk.res, RegFile.get, E.eval, BinOp.eval, rk, hneg]
    rfl

theorem mod91Sub_run {im : Image} {pc : Word} (code : CodeAt im pc mod91Sub)
    (s : MachineState) (hp : s.pc = pc) (k : Nat) (hk : k = 45 ∨ k = 46)
    (rk : s.getReg .x7 = BitVec.ofNat 64 k) :
    ∃ t, Steps im s 20 23 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x8 = (half (s.getReg .x8) (s.getReg .x9) k).1 ∧
      t.getReg .x9 = (half (s.getReg .x8) (s.getReg .x9) k).2 ∧
      RegsPreserved [.x5, .x6, .x8, .x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c0 : CodeAt im pc (mod91Sub.take 19) := by
    have h := CodeAt.sub code 0 19 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have c1 : CodeAt im (pc + 76#64) [0x00008067#32] := CodeAt.sub code 19 1 (by decide)
  have r0 := symRun_reloc mod91SubBlk (by decide) c0 s hp trivial
  let u := mod91SubBlk.res.st.toState s (mod91SubBlk.res.pc.eval s + (pc - 0x1000#64))
  have pu : u.pc = pc + 76#64 := bv_reloc_pc0 pc 76
  have r1 := jalr1_step c1 u pu
  have gu : RegsPreserved [.x5, .x6, .x8, .x9] s u := SymState.regsPreserved rfl s _
  have hneg : (0#64 : Word) - BitVec.ofNat 64 k = BitVec.ofNat 64 (2^64 - k) := by
    rcases hk with rfl | rfl <;> rfl
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), r0.trans r1,
    by change u.getReg .x1 &&& ~~~1#64 = _; rw [gu .x1 (by decide)], ?_, ?_, gu, fun _ => rfl⟩
  · rw [MachineState.getReg_setPC]
    simp only [u, SymState.toState_getReg, mod91SubBlk.res, RegFile.get, E.eval, BinOp.eval, rk, hneg]
    rfl
  · rw [MachineState.getReg_setPC]
    simp only [u, SymState.toState_getReg, mod91SubBlk.res, RegFile.get, E.eval, BinOp.eval, rk, hneg]
    rfl

theorem advance_run {im : Image} {pc : Word} (code : CodeAt im pc advanceCode)
    (hmod : CodeAt im (pc - 300#64) mod91Red)
    (s : MachineState) (hp : s.pc = pc) (seed : Seed) (i : Nat) (hs : Holds s seed i) :
    ∃ t, Steps im s 20 20 t ∧ t.pc = pc + 60 ∧ Holds t seed (i+1) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c0 : CodeAt im pc (advanceCode.take 5) := by
    have h := CodeAt.sub code 0 5 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have c1 : CodeAt im (pc + 20#64) [0xec1ff0ef#32] := CodeAt.sub code 5 1 (by decide)
  have c2 : CodeAt im (pc + 24#64) ((advanceCode.drop 6).take 1) := CodeAt.sub code 6 1 (by decide)
  have r0 := symRun_reloc advHeadBlk (by decide) c0 s hp trivial
  let u0 := advHeadBlk.res.st.toState s (advHeadBlk.res.pc.eval s + (pc - 0x1000#64))
  have pu0 : u0.pc = pc + 20#64 := bv_reloc_pc0 pc 20
  have g0 : RegsPreserved [.x6, .x7, .x8, .x9] s u0 := SymState.regsPreserved rfl s _
  have r1 := jal1_step c1 (d := BitVec.ofInt 21 (-320)) rfl u0 pu0
  let u1 := (u0.setReg .x1 (pc + 20#64 + 4#64)).setPC (pc + 20#64 + signExtend21 (BitVec.ofInt 21 (-320)))
  have g1 : RegsPreserved [.x1] u0 u1 := setReg_setPC_x1_ne u0 _ _
  have pu1 : u1.pc = pc - 300#64 := by
    change pc + 20#64 + signExtend21 (BitVec.ofInt 21 (-320)) = pc - 300#64
    rw [show signExtend21 (BitVec.ofInt 21 (-320)) = -320#64 from rfl, BitVec.add_assoc,
      show (20#64 : Word) + -320#64 = -300#64 from rfl, BitVec.sub_eq_add_neg]
  have u1r7 : u1.getReg .x7 = BitVec.ofNat 64 45 := rfl
  obtain ⟨u2, r2, pu2, u2r8, u2r9, g2, m2⟩ := mod91Red_run hmod u1 pu1 45 (Or.inl rfl) u1r7
  have pu2' : u2.pc = pc + 24#64 := by
    rw [pu2]
    change (pc + 20#64 + 4#64) &&& ~~~1#64 = pc + 24#64
    rw [BitVec.add_assoc, show (20#64 : Word) + 4#64 = 24#64 from rfl]
    exact pc_even_off code 24 rfl
  have r3 := symRun_reloc advExitBlk (by decide) c2 u2 pu2' trivial
  let t := advExitBlk.res.st.toState u2 (advExitBlk.res.pc.eval u2 + (pc + 24#64 - 0x1000#64))
  have pt : t.pc = pc + 60#64 :=
    (bv_reloc_pc0 (pc + 24#64) 36).trans (by rw [BitVec.add_assoc]; rfl)
  have g3 : RegsPreserved [] u2 t := SymState.regsPreserved rfl u2 _
  have gt : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9] s t :=
    (((g0.trans g1 (by decide) (by decide) : RegsPreserved [.x1, .x6, .x7, .x8, .x9] s u1).trans
      g2 (by decide) (by decide) : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9] s u2).trans
      g3 (by decide) (by decide))
  refine ⟨t, ((r0.trans r1).trans r2).trans r3, pt, ⟨?_, ?_⟩, gt, fun a => m2 a⟩
  · have he : lineG seed (i+1) = lineG seed i + seed.2.val := by
      simp [lineG, add_mul, add_assoc]
    have h := advance_eq (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) (s.getReg .x19)
      (hs.1.trans_lt (ZMod.val_lt _)) (hs.2.trans_lt (ZMod.val_lt _))
    rw [hs.1, hs.2, ← ZMod.val_add, ← he] at h
    rw [g3 .x8 (by simp), g3 .x9 (by simp), u2r8, u2r9]
    have e8 : u1.getReg .x8 = s.getReg .x8 + s.getReg .x18 := rfl
    have e9 : u1.getReg .x9 = s.getReg .x9 + s.getReg .x19 + carry (s.getReg .x8) (s.getReg .x18) := rfl
    rw [e8, e9]; exact h
  · rw [gt .x18 (by decide), gt .x19 (by decide)]; exact hs.2

structure Answer (s : MachineState) (x : BitVec 256) : Prop where
  w0 : s.getMem 0x1040#64 = x.extractLsb' 0 64
  w1 : s.getMem 0x1048#64 = x.extractLsb' 64 64
  w2 : s.getMem 0x1050#64 = x.extractLsb' 128 64
  w3 : s.getMem 0x1058#64 = x.extractLsb' 192 64

structure Reply (s : MachineState) (x : BitVec 256) : Prop extends Answer s x where
  ptr : s.getReg .x10 = 0x1040#64

private theorem seed_eq (x : BitVec 256) (a b c d : Word)
    (lo : value a b = x.toNat % 2^128) (hi : value c d = x.toNat / 2^128) :
    let r := half a b 45
    let u := half c d 46
    value r.1 r.2 = (lineG (seedOf x) 0).val ∧
    value (u.1+1) (u.2+carry u.1 1) = (seedOf x).2.val.val := by
  intro r u
  constructor
  · rw [half_eq _ _ _ (Or.inl rfl), lo]
    simp only [lineG, seedOf, Nat.cast_zero, zero_mul, add_zero, ZMod.val_natCast]; rfl
  · have hh : value u.1 u.2 = (x.toNat / 2^128) % (modulus - 1) := by
      rw [half_eq _ _ _ (Or.inr rfl), hi]; rfl
    have hc := carry_eq u.1 1
    change _ = (ShrincsGolfCandidate.S54.step (x.toNat / 2^128)).val.val
    rw [step_val, ← hh]
    have hn := Nat.mod_lt (x.toNat / 2^128) (show 0 < modulus - 1 by decide)
    unfold value modulus at *
    rw [BitVec.toNat_add u.2]
    simp only [BitVec.reduceToNat] at hc
    omega

theorem sampler_run {im : Image} {pc : Word} (code : CodeAt im pc samplerCode)
    (s : MachineState) (hp : s.pc = pc) (x : BitVec 256) (hx : Reply s x) :
    ∃ t, Steps im s 54 60 t ∧ t.pc = pc + 176 ∧ Holds t (seedOf x) 0 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c0 : CodeAt im pc (samplerCode.take 3) := by
    have h := CodeAt.sub code 0 3 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
  have cj1 : CodeAt im (pc + 12#64) [0x02c000ef#32] := CodeAt.sub code 3 1 (by decide)
  have c2 : CodeAt im (pc + 16#64) ((samplerCode.drop 4).take 5) := CodeAt.sub code 4 5 (by decide)
  have cj2 : CodeAt im (pc + 36#64) [0x014000ef#32] := CodeAt.sub code 9 1 (by decide)
  have c4 : CodeAt im (pc + 40#64) ((samplerCode.drop 10).take 4) := CodeAt.sub code 10 4 (by decide)
  have csub : CodeAt im (pc + 56#64) mod91Sub := by
    have h := CodeAt.sub code 14 20 (by decide)
    rwa [show (samplerCode.drop 14).take 20 = mod91Sub by decide] at h
  have ho0 : sampHead1Blk.res.obligs s := by
    simp only [Result.obligs, sampHead1Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx.ptr]
    decide
  have r0 := symRun_reloc sampHead1Blk (by decide) c0 s hp ho0
  let u0 := sampHead1Blk.res.st.toState s (sampHead1Blk.res.pc.eval s + (pc - 0x1000#64))
  have pu0 : u0.pc = pc + 12#64 := bv_reloc_pc0 pc 12
  have g0 : RegsPreserved [.x7, .x8, .x9] s u0 := SymState.regsPreserved rfl s _
  have r1 := jal1_step cj1 (d := 44#21) rfl u0 pu0
  let u1 := (u0.setReg .x1 (pc + 12#64 + 4#64)).setPC (pc + 12#64 + signExtend21 44#21)
  have g1 : RegsPreserved [.x1] u0 u1 := setReg_setPC_x1_ne u0 _ _
  have pu1 : u1.pc = pc + 56#64 := by
    change pc + 12#64 + signExtend21 44#21 = pc + 56#64
    rw [show signExtend21 44#21 = 44#64 from rfl, BitVec.add_assoc]; rfl
  obtain ⟨u2, r2, pu2, u2r8, u2r9, g2, m2⟩ := mod91Sub_run csub u1 pu1 46 (Or.inr rfl) rfl
  have pu2' : u2.pc = pc + 16#64 := by
    rw [pu2]
    change (pc + 12#64 + 4#64) &&& ~~~1#64 = pc + 16#64
    rw [BitVec.add_assoc, show (12#64 : Word) + 4#64 = 16#64 from rfl]
    exact pc_even_off code 16 rfl
  have u2r10 : u2.getReg .x10 = 0x1040#64 := by
    rw [g2 .x10 (by decide)]
    change u0.getReg .x10 = 0x1040#64
    rw [g0 .x10 (by decide), hx.ptr]
  have ho2 : sampHead2Blk.res.obligs u2 := by
    simp only [Result.obligs, sampHead2Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2r10]
    decide
  have r3 := symRun_reloc sampHead2Blk (by decide) c2 u2 pu2' ho2
  let u3 := sampHead2Blk.res.st.toState u2 (sampHead2Blk.res.pc.eval u2 + (pc + 16#64 - 0x1000#64))
  have pu3 : u3.pc = pc + 36#64 :=
    (bv_reloc_pc0 (pc + 16#64) 20).trans (by rw [BitVec.add_assoc]; rfl)
  have g3 : RegsPreserved [.x7, .x8, .x9, .x18, .x19] u2 u3 := SymState.regsPreserved rfl u2 _
  have r4 := jal1_step cj2 (d := 20#21) rfl u3 pu3
  let u4 := (u3.setReg .x1 (pc + 36#64 + 4#64)).setPC (pc + 36#64 + signExtend21 20#21)
  have g4 : RegsPreserved [.x1] u3 u4 := setReg_setPC_x1_ne u3 _ _
  have pu4 : u4.pc = pc + 56#64 := by
    change pc + 36#64 + signExtend21 20#21 = pc + 56#64
    rw [show signExtend21 20#21 = 20#64 from rfl, BitVec.add_assoc]; rfl
  obtain ⟨u5, r5, pu5, u5r8, u5r9, g5, m5⟩ := mod91Sub_run csub u4 pu4 45 (Or.inl rfl) rfl
  have pu5' : u5.pc = pc + 40#64 := by
    rw [pu5]
    change (pc + 36#64 + 4#64) &&& ~~~1#64 = pc + 40#64
    rw [BitVec.add_assoc, show (36#64 : Word) + 4#64 = 40#64 from rfl]
    exact pc_even_off code 40 rfl
  have r6 := symRun_reloc sampTailBlk (by decide) c4 u5 pu5' trivial
  let t := sampTailBlk.res.st.toState u5 (sampTailBlk.res.pc.eval u5 + (pc + 40#64 - 0x1000#64))
  have pt : t.pc = pc + 176#64 :=
    (bv_reloc_pc0 (pc + 40#64) 136).trans (by rw [BitVec.add_assoc]; rfl)
  have g6 : RegsPreserved [.x6, .x18, .x19] u5 t := SymState.regsPreserved rfl u5 _
  have gt02 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9] s u2 :=
    (g0.trans g1 (by decide) (by decide) : RegsPreserved [.x1, .x7, .x8, .x9] s u1).trans g2 (by decide) (by decide)
  have gt04 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x18, .x19] s u4 :=
    (gt02.trans g3 (by decide) (by decide) : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x18, .x19] s u3).trans g4 (by decide) (by decide)
  have gt : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x18, .x19] s t :=
    (gt04.trans g5 (by decide) (by decide) : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x18, .x19] s u5).trans g6 (by decide) (by decide)
  refine ⟨t, (((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans r6, pt, ?_, gt,
    fun a => (m5 a).trans (m2 a)⟩
  have h18 : u5.getReg .x18 = (half (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24)) 46).1 := by
    rw [g5 .x18 (by decide)]
    change u3.getReg .x18 = _
    change u2.getReg .x8 = _
    exact u2r8
  have h19 : u5.getReg .x19 = (half (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24)) 46).2 := by
    rw [g5 .x19 (by decide)]
    change u3.getReg .x19 = _
    change u2.getReg .x9 = _
    exact u2r9
  have h8 : t.getReg .x8 = (half (s.getMem (s.getReg .x10)) (s.getMem (s.getReg .x10 + 8)) 45).1 := by
    rw [g6 .x8 (by decide), u5r8]
    change (half (u2.getMem (u2.getReg .x10)) (u2.getMem (u2.getReg .x10 + 8)) 45).1 = _
    rw [m2, m2, u2r10, hx.ptr]; rfl
  have h9 : t.getReg .x9 = (half (s.getMem (s.getReg .x10)) (s.getMem (s.getReg .x10 + 8)) 45).2 := by
    rw [g6 .x9 (by decide), u5r9]
    change (half (u2.getMem (u2.getReg .x10)) (u2.getMem (u2.getReg .x10 + 8)) 45).2 = _
    rw [m2, m2, u2r10, hx.ptr]; rfl
  have ht18 : t.getReg .x18 = (half (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24)) 46).1 + 1 := by
    change u5.getReg .x18 + 1#64 = _; rw [h18]; rfl
  have ht19 : t.getReg .x19 = (half (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24)) 46).2 +
      carry (half (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24)) 46).1 1 := by
    change u5.getReg .x19 + (if (u5.getReg .x18 + 1#64).ult 1#64 then 1#64 else 0#64) = _
    rw [h18, h19]; rfl
  unfold Holds
  rw [h8, h9, ht18, ht19]
  apply seed_eq x (s.getMem (s.getReg .x10)) (s.getMem (s.getReg .x10 + 8))
    (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24))
  · rw [hx.ptr, hx.w0, show 0x1040#64 + 8 = 0x1048#64 by rfl, hx.w1]
    simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [hx.ptr, show 0x1040#64 + 16 = 0x1050#64 by rfl,
      show 0x1040#64 + 24 = 0x1058#64 by rfl, hx.w2, hx.w3]
    have := x.isLt
    simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem salt_eq (x : BitVec 256) (i : Nat) :
    (saltAt (saltSeed x) i).toNat = (lineG (seedOf x) i).val := by
  let z := saltSeed x
  have he : lineG (seedOf x) i = ((z.start + i * z.step : Nat) : Salt) := by
    rw [Nat.cast_add, Nat.cast_mul]
    unfold lineG
    congr 1
    · apply ZMod.val_injective
      change ((↑(x.toNat % 2^128 : Nat) : Salt)).val = ((↑z.start : Salt)).val
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt
        (show z.start < modulus from Nat.mod_lt _ (by decide))]
      rfl
    · congr 1
      apply ZMod.val_injective
      change (ShrincsGolfCandidate.S54.step (x.toNat / 2^128)).val.val = ((↑z.step : Salt)).val
      rw [step_val, ZMod.val_natCast]
      have h := Nat.mod_lt (x.toNat / 2^128) (show 0 < modulus - 1 by decide)
      change _ = (1 + x.toNat / 2^128 % (modulus - 1)) % modulus
      rw [Nat.mod_eq_of_lt (by omega : 1 + x.toNat / 2^128 % (modulus - 1) < modulus)]
      omega
  rw [he, ZMod.val_natCast, saltAt, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (show 0 < SALT_P by decide)).trans (by decide))

theorem Holds.words {s : MachineState} {x : BitVec 256} {i : Nat} (hs : Holds s (seedOf x) i) :
    let r := saltAt (saltSeed x) i
    s.getReg .x8 = r.extractLsb' 0 64 ∧
    s.getReg .x9 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  intro r
  have he : value (s.getReg .x8) (s.getReg .x9) = r.toNat := hs.1.trans (salt_eq x i).symm
  have hl := (s.getReg .x8).isLt
  have hr : r.toNat < 2^91 := r.isLt
  unfold value at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      SALT_HI, SALT_BITS] <;> omega

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def trialCode : List (BitVec 32) := [
  0x00300313#32, 0x006b3023#32, 0x008b3423#32, 0x009b3823#32, 0x000b0513#32,
  0x04000593#32, 0x040b0613#32, 0x00000293#32, 0x00000073#32]

shrincs_block trialBlock := symRun {} (trialCode.take 8) 0x1000#64 10

def Suffix (s : MachineState) (msg : Message) : Prop :=
  (∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1018 + 8*i)) = msg.extractLsb' (64*i) 64) ∧
  s.getMem 0x1038#64 = 0

def trialWrites : List (Nat × Nat) := [(0x1000,0x1018),(0x1040,0x1060)]

theorem trial_run {im : Image} {pc : Word} (code : CodeAt im pc trialCode)
    (s : MachineState) (hp : s.pc = pc) (base : s.getReg .x22 = 0x1000#64)
    (x : BitVec 256) (i : Nat) (hs : Holds s (seedOf x) i) (msg : Message) (hm : Suffix s msg) :
    SimRun im s (hQuery (wireHMsg (widen (saltAt (saltSeed x) i)) msg)) 9
      (fun t ans c => c = ⟨9,138,1,1⟩ ∧ t.pc = pc + 36 ∧ Answer t ans ∧
        Holds t (seedOf x) i ∧ Suffix t msg ∧
        RegsPreserved [.x5,.x6,.x10,.x11,.x12] s t ∧ MemEqOutside trialWrites s t) := by
  have hc : CodeAt im pc (trialCode.take 8) := by
    have h := CodeAt.sub code 0 8 (by decide)
    rw [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
    exact h
  have ho : trialBlock.res.obligs s := by
    simp only [Result.obligs, trialBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  let u := trialBlock.res.st.toState s (trialBlock.res.pc.eval s + (pc - 0x1000#64))
  have st : Steps im s 8 8 u := symRun_reloc trialBlock (by decide) hc s hp ho
  have pu : u.pc = pc + 32 := bv_reloc_pc0 pc 32
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at code 8 0x73#32 rfl u pu).trans decode_ecall
  have h10 : u.getReg .x10 = 0x1000#64 := base
  have h12 : u.getReg .x12 = 0x1040#64 := congrArg (· + 64#64) base
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ _ 1 h10 rfl h12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have mem : ∀ a, u.getMem a =
      if a = 0x1010#64 then s.getReg .x9 else if a = 0x1008#64 then s.getReg .x8
      else if a = 0x1000#64 then 3 else s.getMem a := by
    intro a
    simp only [u, SymState.toState_getMem, trialBlock.res, memEval, Addr.eval, E.eval, base]
    rfl
  have hq : hashInput u = wireHMsg (widen (saltAt (saltSeed x) i)) msg := by
    unfold wireHMsg
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ h10 rfl (by decide) (by decide)
    intro j hj
    rw [mem]
    obtain ⟨lo,hi⟩ := hs.words
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, lo.trans (widen_lo _).symm, hi.trans (widen_hi _).symm,
      hm.1 0 (by decide), hm.1 1 (by decide), hm.1 2 (by decide), hm.1 3 (by decide), hm.2]
  refine (SimRun.steps_then st (SimRun.of_hash hf rfl hv hq)).conseq le_rfl ?_
  rintro _ ans _ ⟨_, ⟨rfl,rfl⟩, _, rfl⟩ _
  have wr := writeHash_getMem_words u ans
  rw [h12] at wr
  have frame : MemEqOutside trialWrites s (writeHash u ans) := by
    intro a ha
    have h1 := ha (0x1000,0x1018) (by decide)
    have h2 := ha (0x1040,0x1060) (by decide)
    rw [writeHash_getMem_ne, mem]
    · split_ifs <;> first | rfl | subst a; exact absurd h1 (by decide)
    all_goals rw [h12]; rintro rfl; revert h2; decide
  refine ⟨rfl, ?_, ⟨wr.1, wr.2.1, wr.2.2.1, wr.2.2.2⟩,
    hs, ⟨?_, (frame _ (by decide)).trans hm.2⟩, ?_, frame⟩
  · rw [writeHash_pc, pu, BitVec.add_assoc]; rfl
  · intro j hj
    refine (frame _ ?_).trans (hm.1 j hj)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  · exact (SymState.regsPreserved (st := trialBlock.res.st)
      (clob := [.x5,.x6,.x10,.x11,.x12]) rfl s _).trans
      (writeHash_regsPreserved [] u ans) (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.StrideRun

namespace ShrincsGolfCandidate.S2769.Machine.SFit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def activeBase (l : Nat) : Nat :=
  0x28000 + 24 * (match l with | 0 => 0 | 1 => 1133 | 2 => 2077 | _ => 3210)
def points : Nat := htN 3 * htL 3 * htW 3
def bitmap : Nat := 0x100000 + 16 * points
def cacheEnd : Nat := bitmap + 8 * ((points + 63) / 64)
def retry (i : Nat) := 0xb80000 + i * 0x21000

theorem cache_room (i : Nat) (hi : i < points) :
    0x100000 + 16*i + 16 ≤ bitmap ∧
    bitmap + 8*(i/64) + 8 ≤ cacheEnd ∧ cacheEnd = 0x6fe5d0 ∧ cacheEnd ≤ 0x700000 := by
  unfold cacheEnd bitmap
  rw [show points = 389752 by rfl] at hi ⊢
  omega

def activeCount (l : Nat) := htL l * htW l - htCut l

theorem active_room (l : Nat) (hl : l < 3) :
    activeBase l + 24 * activeCount l = activeBase (l+1) ∧
    activeBase l % 8 = 0 ∧ activeBase (l+1) ≤ 0x3acf0 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> decide

theorem retry_room {i j : Nat} (h : i < j) (hj : j ≤ 26) :
    retry i % 8 = 0 ∧ retry i + 512 * 64 ≤ retry i + 0x8000 ∧
    retry i + 0x8000 + 992 * 64 ≤ retry i + 0x18000 ∧
    retry i + 0x18000 + 512 * 64 + 4096 ≤ retry j ∧ retry j ≤ 0xeda000 := by
  unfold retry
  omega

def fresh : Nat → Nat
  | 0 => 19866 + 7982140 + 8190039 + 87437779 + 512 * 512 + 1200000
  | 1 => 42547 + 36580444 + 19048849 + 140621794 + 512 * 992 + 1900000
  | 2 => 19056 + 7345530 + 8154124 + 87437778 + 512 * 512 + 1200000
  | _ => 22431 + 10174664 + 7119941 + 61662568 + 512 * 412 + 1200000
def hit : Nat → Nat
  | 0 => 19866 + 7982140 + 8190422 + 175331 + 512 + 4000
  | 1 => 42547 + 36580444 + 19049250 + 145562 + 512 + 4000
  | 2 => 19056 + 7345530 + 8154507 + 175330 + 512 + 4000
  | _ => 0
def lists : Nat → Nat
  | 0 => 322 * 85606 + 16506008 + 2000000 + 130
  | 1 => 322 * 90146 + 17267000 + 2000000 + 130
  | 2 => 322 * 86164 + 16679456 + 2000000 + 130
  | _ => (130 + 512 + 14 * 32) * 111744 + 58709136 + 10000000

def treeFrame (l : Nat) (cached : Bool) : List (Nat × Nat) :=
  [(0x1000,0x1060), (0x3600,0x38d0), (0x40000,0x100000), (0xf9fec0,0xfa0000),
   if l = 3 then (0x100000,cacheEnd) else (activeBase l,activeBase (l+1))] ++
    if cached then [(0x3c000,0x3c210)] else []

def treePost (l : Nat) (cached : Bool) (s t : MachineState) (cycles : Nat) : Prop :=
  t.getReg .x2 = s.getReg .x2 ∧ cycles ≤ (if cached then hit l else fresh l) ∧
  ∀ a : Word, (∀ p ∈ treeFrame l cached, a.toNat < p.1 ∨ p.2 ≤ a.toNat) →
    t.getMem a = s.getMem a

def layer (l : Nat) := max (fresh l + lists l) (hit l)
def once := layer 3 + 1000000 + 130 + 60
def offers := mTop 0 + mTop 1 + mTop 2 + mTop 4
def few := max (232499940 + 32320820) (max (241584120 + 36126996) (242772984 + 44415636))
def attempt := layer 2 + layer 1 + layer 0 + few + offers * (130 + 104) + 4 * 14 * 13000 + 3000000
def fuel := M_FTS
def trial := 255

theorem sg_prices : once = 271900834 ∧ offers = 4808321 ∧
    attempt = 1965065678 ∧ 8 + 130 + 22 + 70 + 20 + 2 ≤ trial := by
  repeat' constructor <;> decide

theorem envelope : once + 26 * attempt + fuel * trial + 5482204079 = CYCLE_LIMIT := by
  rw [sg_prices.1, sg_prices.2.2.1]
  decide

theorem sg_sum {startup tries trials n m : Nat}
    (hs : startup ≤ once) (hn : n ≤ 26) (hm : m ≤ fuel)
    (ht : tries ≤ n * attempt) (hd : trials ≤ m * trial) :
    startup + tries + trials < CYCLE_LIMIT := by
  have ht' := ht.trans (Nat.mul_le_mul_right attempt hn)
  have hd' := hd.trans (Nat.mul_le_mul_right trial hm)
  have := envelope
  omega

end ShrincsGolfCandidate.S2769.Machine.SFit
