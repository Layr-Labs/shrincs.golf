import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem

/-!
# `Cubic3S` (`S = 2,851 B`) Signature Codec Kernels (`SigMem.lean`)

Exact RV64IM specifications for the 4 codec kernels tied to `Lib.FracCodec`:
1. `divModLimbs_spec` (`divmod_limbs`, `15` insns, `303` steps / `525` cycles): `LIMBS /= a0`, `a0 ← rem`.
2. `mulAddLimbs_spec` (`muladd_limbs`, `12` insns, `264` steps / `375` cycles): `LIMBS = LIMBS * a0 + a1`, `a1 ← carry`.
3. `getBits_spec` (`get_bits`, `17` insns, `≤ 17` steps): extract `[pos, pos + n)` from `SIG` (`0x50`).
4. `putBits_spec` (`put_bits`, `21` insns, `≤ 21` steps): OR low `n` bits of `v` into `SIG` (`0x50`) at `pos`.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SigMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Lib
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem

/-! ### 1. Limb Array (`37` `UInt32` limbs at `ADDR_LIMBS = 0x1600`) -/

def limbA (i : Nat) : Word := BitVec.ofNat 64 (0x1600 + 4 * i)

def N_LIMBS : Nat := SMALL_LIMBS -- 37

def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ∀ i < N_LIMBS, (s.getWord32 (limbA i)).toNat = ls.getD i 0

theorem limbA_toNat {i : Nat} (hi : i < 64) : (limbA i).toNat = 0x1600 + 4 * i := by
  unfold limbA; rw [BitVec.toNat_ofNat]; omega

theorem limbA_ne {i j : Nat} (hi : i < 64) (hj : j < 64) (h : i ≠ j) : limbA i ≠ limbA j := by
  intro he; have := congrArg BitVec.toNat he; rw [limbA_toNat hi, limbA_toNat hj] at this; omega

theorem limbA_valid {i : Nat} (hi : i < 64) : accessValid (limbA i) 4 = true :=
  accessValid_of_nat _ 4 (by rw [limbA_toNat hi]; unfold MEMORY_BYTES; omega) (by rw [limbA_toNat hi]; omega)

theorem limbA_align {i : Nat} (hi : i < 64) : (limbA i).toNat % 4 = 0 := by rw [limbA_toNat hi]; omega

theorem limbA_frame {i : Nat} (hi : i < 64) (wa : Word) (h : wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) :
    wa ≠ alignToDword (limbA i) := by
  intro he; rw [he, alignToDword_toNat, limbA_toNat hi] at h; omega

theorem getD_drop_cons {ls : List Nat} {k : Nat} (hk : k < ls.length) :
    ls.drop k = ls.getD k 0 :: ls.drop (k + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.drop_eq_getElem_cons hk

theorem limbsOK_drop {ls : List Nat} (h : FracCodec.LimbsOK ls) (k : Nat) :
    FracCodec.LimbsOK (ls.drop k) := fun x hx => h x (List.mem_of_mem_drop hx)

theorem limbsOK_getD {ls : List Nat} (h : FracCodec.LimbsOK ls) (k : Nat) : ls.getD k 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : ls[k]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hk)

private theorem decode_lwu_x28_x5 : decodeInstruction 0x0002ee03#32 = some (.base (.LWU .x28 .x5 0#12)) := rfl
private theorem decode_sw_x5_x29  : decodeInstruction 0x01d2a023#32 = some (.base (.SW .x5 .x29 0#12)) := rfl
private theorem decode_sw_x5_x28  : decodeInstruction 0x01c2a023#32 = some (.base (.SW .x5 .x28 0#12)) := rfl

/-! ### 2. `divmod_limbs` (`15` insns, verify) -/

private def dmBlkInit  : List (BitVec 32) := (divModLimbsCode.drop 0).take 5
private def dmBlkArith : List (BitVec 32) := (divModLimbsCode.drop 6).take 4
private def dmBlkNext  : List (BitVec 32) := (divModLimbsCode.drop 11).take 2
private def dmBlkFin   : List (BitVec 32) := (divModLimbsCode.drop 13).take 1

set_option maxRecDepth 100000 in shrincs_block dmSymInit  := symRun {} dmBlkInit  0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block dmSymArith := symRun {} dmBlkArith 0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block dmSymNext  := symRun {} dmBlkNext  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block dmSymFin   := symRun {} dmBlkFin   0x1000#64 4

private theorem dmIndepInit  : allPcIndep dmBlkInit  = true := rfl
private theorem dmIndepArith : allPcIndep dmBlkArith = true := rfl
private theorem dmIndepNext  : allPcIndep dmBlkNext  = true := rfl
private theorem dmIndepFin   : allPcIndep dmBlkFin   = true := rfl

def divModLimbsClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]
private theorem dmPresInit  : regFilePreserved [.x5, .x6, .x7] dmSymInit.res.st.regs = true := rfl
private theorem dmPresArith : regFilePreserved [.x6, .x28, .x29] dmSymArith.res.st.regs = true := rfl
private theorem dmPresNext  : regFilePreserved [.x5] dmSymNext.res.st.regs = true := rfl
private theorem dmPresFin   : regFilePreserved [.x10] dmSymFin.res.st.regs = true := rfl
private theorem dmMemInit   : dmSymInit.res.st.mem = [] := rfl
private theorem dmMemArith  : dmSymArith.res.st.mem = [] := rfl
private theorem dmMemNext   : dmSymNext.res.st.mem = [] := rfl
private theorem dmMemFin    : dmSymFin.res.st.mem = [] := rfl

def DmInv (D : Nat) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x1600 + 4 * k - 4) ∧
  u.getReg .x6 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D (ls.drop k)).2 ∧
  u.getReg .x7 = 0x1600#64 ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = ls.getD i 0) ∧
  (∀ i, k ≤ i → i < N_LIMBS →
    (u.getWord32 (limbA i)).toNat = (FracCodec.divModLimbs32 D (ls.drop k)).1.getD (i - k) 0)

private theorem dm_iter {image : Image} {base : Word} (hcode : CodeAt image base divModLimbsCode)
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ N_LIMBS)
    (u : MachineState) (hpc : u.pc = base + 20#64) (hinv : DmInv D ls k u) :
    ∃ w : MachineState, Steps image u 8 14 w ∧
      w.pc = (if k - 1 = 0 then base + 52#64 else base + 20#64) ∧
      DmInv D ls (k - 1) w ∧
      RegsPreserved [.x5, .x6, .x28, .x29] u w ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  obtain ⟨h5, h6, h7, h10, hlow, hhigh⟩ := hinv
  unfold N_LIMBS SMALL_LIMBS at hlen hk
  set rest := ls.drop k with hrest
  set l := ls.getD (k - 1) 0 with hl
  have hdrop : ls.drop (k - 1) = l :: rest := by
    rw [hrest, show k = (k - 1) + 1 by omega]; exact getD_drop_cons (by omega)
  set r := (FracCodec.divModLimbs32 D rest).2 with hr
  have hrD : r < D := (FracCodec.divModLimbs32_ok hD0 hD (limbsOK_drop hok k)).2
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨hcur, hq⟩ := FracCodec.divStep_noOverflow hrD hD hl32
  have haddr : BitVec.ofNat 64 (0x1600 + 4 * k - 4) = limbA (k - 1) := by
    unfold limbA; congr 1; omega
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 5 0x0002ee03#32 (by decide) u (by rw [hpc]), decode_lwu_x28_x5]
  have hse0 : signExtend12 0#12 = 0#64 := rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [h5, hse0, BitVec.add_zero, haddr]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x28 ((u.getWord32 (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 l := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h5, hse0, BitVec.add_zero, haddr]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, hlow (k - 1) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr1 : RegsPreserved [.x28] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1pc : u1.pc = base + 24#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hsubA : CodeAt image (base + 24#64) dmBlkArith := CodeAt.sub hcode 6 4 (by decide)
  have hst2 := symRun_reloc dmSymArith dmIndepArith hsubA u1 hu1pc trivial
  set u2 := dmSymArith.res.st.toState u1 (dmSymArith.res.pc.eval u1 + (base + 24#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x6, .x28, .x29] u1 u2 := SymState.regsPreserved dmPresArith u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil dmMemArith u1 _
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 r := by rw [hr1 .x6 (by decide), h6]
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 D := by rw [hr1 .x10 (by decide), h10]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hcomb : BitVec.ofNat 64 l ||| (BitVec.ofNat 64 r <<< 32) = BitVec.ofNat 64 (r * 2 ^ 32 + l) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_or_shl_toNat _ _ 32 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hl32),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega : r < 2 ^ (64 - 32)),
      bv_ofNat_toNat_of_lt hcur]
    omega
  have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 ((r * 2 ^ 32 + l) / D) := by
    simp only [hu2, SymState.toState_getReg, dmSymArith.res, RegFile.get, E.eval, BinOp.eval,
      hu1_28, hu1_6, hu1_10, hsh32, hcomb]
    exact rv64_divu_ofNat' _ _ hcur hD0 (by omega)
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 ((r * 2 ^ 32 + l) % D) := by
    simp only [hu2, SymState.toState_getReg, dmSymArith.res, RegFile.get, E.eval, BinOp.eval,
      hu1_28, hu1_6, hu1_10, hsh32, hcomb]
    exact rv64_remu_ofNat' _ _ hcur hD0 (by omega)
  have hu2_5 : u2.getReg .x5 = limbA (k - 1) := by
    rw [hr2 .x5 (by decide), hr1 .x5 (by decide), h5, haddr]
  have hu2pc : u2.pc = base + 40#64 := by
    simp only [hu2, SymState.toState_pc, dmSymArith.res, E.eval]
    exact bv_reloc_pc base 24#64 16#64
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode 10 0x01d2a023#32 (by decide) u2 (by rw [hu2pc]), decode_sw_x5_x29]
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hu2_5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x29).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + 44#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hr3 : RegsPreserved [] u2 u3 :=
    (setWord32_regsPreserved [] u2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hq32 : ((BitVec.ofNat 64 ((r * 2 ^ 32 + l) / D)).truncate 32).toNat = (r * 2 ^ 32 + l) / D := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hq (by norm_num)), Nat.mod_eq_of_lt hq]
  have hu3_word : ∀ i < N_LIMBS, u3.getWord32 (limbA i) =
      if i = k - 1 then (u2.getReg .x29).truncate 32 else u.getWord32 (limbA i) := by
    intro i hi
    unfold N_LIMBS SMALL_LIMBS at hi
    have hget : u3.getWord32 (limbA i) = (u2.setWord32 (limbA (k - 1)) ((u2.getReg .x29).truncate 32)).getWord32 (limbA i) := by
      rw [hu3, hu2_5, hse0, BitVec.add_zero]; rfl
    rw [hget]
    split_ifs with hik
    · subst hik; exact getWord32_setWord32_eq _ _ _
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega)) (limbA_ne (by omega) (by omega) hik)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  have hsubN : CodeAt image (base + 44#64) dmBlkNext := CodeAt.sub hcode 11 2 (by decide)
  have hst4 := symRun_reloc dmSymNext dmIndepNext hsubN u3 hu3pc trivial
  set w := dmSymNext.res.st.toState u3 (dmSymNext.res.pc.eval u3 + (base + 44#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5] u3 w := SymState.regsPreserved dmPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil dmMemNext u3 _
  have hu3_5 : u3.getReg .x5 = limbA (k - 1) := by rw [hr3 .x5 (by simp), hu2_5]
  have hu3_7 : u3.getReg .x7 = 0x1600#64 := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]
  have hw5 : w.getReg .x5 = BitVec.ofNat 64 (0x1600 + 4 * (k - 1) - 4) := by
    simp only [hw, SymState.toState_getReg, dmSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, limbA_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  have hwpc : w.pc = (if k - 1 = 0 then base + 52#64 else base + 20#64) := by
    simp only [hw, SymState.toState_pc, dmSymNext.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult, hu3_5, hu3_7]
    have hnext_toNat : (limbA (k - 1) + 0xfffffffffffffffc#64).toNat = 0x1600 + 4 * (k - 1) - 4 := by
      rw [BitVec.toNat_add, limbA_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega
    rw [hnext_toNat]
    by_cases h0 : k - 1 = 0
    · rw [h0]; simp only [show (0x1600#64).toNat = 0x1600 from rfl,
        show (!(decide (0x1600 + 4 * 0 - 4 < 0x1600))) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 44#64 8#64
    · have hge : (!(decide (0x1600 + 4 * (k - 1) - 4 < 0x1600))) = true := by
        rw [decide_eq_false (by omega)]; rfl
      simp only [show (0x1600#64).toNat = 0x1600 from rfl, hge, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 44#64 0xffffffffffffffe8#64
  have hstAll : Steps image u 8 14 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
  have hregs : RegsPreserved [.x5, .x6, .x28, .x29] u w :=
    ((hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)).trans hr4 (fun _ h => h) (by decide)
  refine ⟨w, hstAll, hwpc, ⟨hw5, ?_, ?_, ?_, ?_, ?_⟩, hregs, ?_⟩
  · rw [hr4 .x6 (by decide), hr3 .x6 (by simp), hu2_6, hdrop]; rfl
  · rw [hr4 .x7 (by decide), hu3_7]
  · rw [hr4 .x10 (by decide), hr3 .x10 (by simp), hr2 .x10 (by decide), hu1_10]
  · intro i hi
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by unfold N_LIMBS SMALL_LIMBS; omega), if_neg (by omega)]
    exact hlow i (by omega)
  · intro i hi1 hi2
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i hi2, hdrop]
    by_cases hik : i = k - 1
    · rw [if_pos hik, hu2_29, hq32, hik, Nat.sub_self]; rfl
    · rw [if_neg hik, hhigh i (by omega) hi2]
      simp only [FracCodec.divModLimbs32]
      rw [show i - (k - 1) = (i - k) + 1 by omega]; rfl
  · intro wa hwa
    rw [hm4, hu3, MachineState.getMem_setPC, hu2_5, hse0, BitVec.add_zero,
      getMem_setWord32_ne _ _ _ _ (limbA_frame (by omega) wa hwa), hm2]
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem dm_loop {image : Image} {base : Word} (hcode : CodeAt image base divModLimbsCode)
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) :
    ∀ k, 1 ≤ k → k ≤ N_LIMBS → ∀ u : MachineState, u.pc = base + 20#64 → DmInv D ls k u →
      ∃ w : MachineState, Steps image u (8 * k) (14 * k) w ∧ w.pc = base + 52#64 ∧ DmInv D ls 0 w ∧
        RegsPreserved [.x5, .x6, .x28, .x29] u w ∧
        (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk u hpc hinv
    obtain ⟨w1, hst1, hpc1, hinv1, hr1, hm1⟩ := dm_iter hcode D hD0 hD ls hlen hok (k + 1) (by omega) hk u hpc hinv
    simp only [Nat.add_sub_cancel] at hpc1 hinv1
    cases k with
    | zero =>
      rw [if_pos rfl] at hpc1
      exact ⟨w1, by simpa using hst1, hpc1, hinv1, hr1, hm1⟩
    | succ k' =>
      rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hst2, hpc2, hinv2, hr2, hm2⟩ := ih (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, hinv2,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun wa hwa => (hm2 wa hwa).trans (hm1 wa hwa)⟩

theorem divModLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base divModLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ t : MachineState, Steps image s 303 525 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAt t (FracCodec.divModLimbs32 D ls).1 ∧
      t.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved divModLimbsClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hsub0 : CodeAt image base dmBlkInit := by
    have := CodeAt.sub hcode 0 5 (by decide); simpa [dmBlkInit] using this
  have hst0 := symRun_reloc dmSymInit dmIndepInit hsub0 s hpc trivial
  set u := dmSymInit.res.st.toState s (dmSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved dmPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil dmMemInit s _
  have hupc : u.pc = base + 20#64 := by
    simp only [hu, SymState.toState_pc, dmSymInit.res, E.eval]; exact bv_reloc_pc0 base 20#64
  have hdropN : ls.drop N_LIMBS = [] := by rw [List.drop_eq_nil_iff, hlen]
  have hinv : DmInv D ls N_LIMBS u := by
    refine ⟨?_, ?_, ?_, by rw [hr0 .x10 (by decide), ha0], ?_, fun i hi1 hi2 => by omega⟩
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval]; rfl
    · rw [hdropN]; simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval]; rfl
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval]
    · intro i hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i hi
  obtain ⟨w, hstL, hwpc, ⟨_, hw6, _, _, _, hwH⟩, hrL, hmL⟩ :=
    dm_loop hcode D hD0 hD ls hlen hok N_LIMBS (by decide) le_rfl u hupc hinv
  have hsubF : CodeAt image (base + 52#64) dmBlkFin := CodeAt.sub hcode 13 1 (by decide)
  have hstF := symRun_reloc dmSymFin dmIndepFin hsubF w hwpc trivial
  set v := dmSymFin.res.st.toState w (dmSymFin.res.pc.eval w + (base + 52#64 - 0x1000#64)) with hv
  have hrF : RegsPreserved [.x10] w v := SymState.regsPreserved dmPresFin w _
  have hmF : ∀ a, v.getMem a = w.getMem a := SymState.memEq_of_nil dmMemFin w _
  have hvpc : v.pc = base + 56#64 := by
    simp only [hv, SymState.toState_pc, dmSymFin.res, E.eval]; exact bv_reloc_pc base 52#64 4#64
  have hret := Steps.of_ret hcode 14 rfl v hvpc
  have hregs : RegsPreserved divModLimbsClob s v :=
    (hr0.trans hrL (by decide) (by decide)).trans hrF (fun _ h => h) (by decide)
  refine ⟨_, Steps.of_eq (((hst0.trans hstL).trans hstF).trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_⟩
  · change v.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro i hi
    have : (v.setPC (v.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC, hmF]
    rw [this]; simpa using hwH i (Nat.zero_le _) hi
  · rw [MachineState.getReg_setPC]
    simp only [hv, SymState.toState_getReg, dmSymFin.res, RegFile.get, E.eval, hw6, List.drop_zero]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro wa hwa; rw [MachineState.getMem_setPC, hmF, hmL wa hwa, hm0]

/-! ### 3. `muladd_limbs` (`12` insns, sign) -/

private def maBlkInit  : List (BitVec 32) := (mulAddLimbsCode.drop 0).take 4
private def maBlkArith : List (BitVec 32) := (mulAddLimbsCode.drop 5).take 2
private def maBlkNext  : List (BitVec 32) := (mulAddLimbsCode.drop 8).take 3

set_option maxRecDepth 100000 in shrincs_block maSymInit  := symRun {} maBlkInit  0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block maSymArith := symRun {} maBlkArith 0x1000#64 6
set_option maxRecDepth 100000 in shrincs_block maSymNext  := symRun {} maBlkNext  0x1000#64 6

private theorem maIndepInit  : allPcIndep maBlkInit  = true := rfl
private theorem maIndepArith : allPcIndep maBlkArith = true := rfl
private theorem maIndepNext  : allPcIndep maBlkNext  = true := rfl

def mulAddLimbsClob : List Reg := [.x5, .x7, .x11, .x28]
private theorem maPresInit  : regFilePreserved [.x5, .x7] maSymInit.res.st.regs = true := rfl
private theorem maPresArith : regFilePreserved [.x28] maSymArith.res.st.regs = true := rfl
private theorem maPresNext  : regFilePreserved [.x5, .x11] maSymNext.res.st.regs = true := rfl
private theorem maMemInit   : maSymInit.res.st.mem = [] := rfl
private theorem maMemArith  : maSymArith.res.st.mem = [] := rfl
private theorem maMemNext   : maSymNext.res.st.mem = [] := rfl

def MaInv (D : Nat) (ls : List Nat) (j c : Nat) (pre : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = limbA j ∧
  u.getReg .x7 = BitVec.ofNat 64 (0x1600 + 4 * N_LIMBS) ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  u.getReg .x11 = BitVec.ofNat 64 c ∧
  pre.length = j ∧
  (∀ i < j, (u.getWord32 (limbA i)).toNat = pre.getD i 0) ∧
  (∀ i, j ≤ i → i < N_LIMBS → (u.getWord32 (limbA i)).toNat = ls.getD i 0)

private theorem ma_iter {image : Image} {base : Word} (hcode : CodeAt image base mulAddLimbsCode)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (_hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (j c : Nat) (hc : c < 2 ^ 32) (pre : List Nat) (hj : j < N_LIMBS)
    (u : MachineState) (hpc : u.pc = base + 16#64) (hinv : MaInv D ls j c pre u) :
    let l := ls.getD j 0
    let t := l * D + c
    ∃ w : MachineState, Steps image u 7 10 w ∧
      w.pc = (if j + 1 = N_LIMBS then base + 44#64 else base + 16#64) ∧
      MaInv D ls (j + 1) (t / 2 ^ 32) (pre ++ [t % 2 ^ 32]) w ∧
      RegsPreserved [.x5, .x11, .x28] u w ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro l t
  obtain ⟨h5, h7, h10, h11, hpl, hlow, hhigh⟩ := hinv
  unfold N_LIMBS SMALL_LIMBS at hj
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨ht64, _⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 4 0x0002ee03#32 (by decide) u (by rw [hpc]), decode_lwu_x28_x5]
  have hse0 : signExtend12 0#12 = 0#64 := rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [h5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x28 ((u.getWord32 (u.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 l := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), h5, hse0, BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, hhigh j le_rfl (by unfold N_LIMBS SMALL_LIMBS; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr1 : RegsPreserved [.x28] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1pc : u1.pc = base + 20#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hsubA : CodeAt image (base + 20#64) maBlkArith := CodeAt.sub hcode 5 2 (by decide)
  have hst2 := symRun_reloc maSymArith maIndepArith hsubA u1 hu1pc trivial
  set u2 := maSymArith.res.st.toState u1 (maSymArith.res.pc.eval u1 + (base + 20#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved maPresArith u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil maMemArith u1 _
  have hmul : BitVec.ofNat 64 l * BitVec.ofNat 64 D = BitVec.ofNat 64 (l * D) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 t := by
    simp only [hu2, SymState.toState_getReg, maSymArith.res, RegFile.get, E.eval, BinOp.eval,
      hu1_28, hr1 .x10 (by decide), hr1 .x11 (by decide), h10, h11, hmul, bv_ofNat_add]
    rfl
  have hu2_5 : u2.getReg .x5 = limbA j := by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), h5]
  have hu2pc : u2.pc = base + 28#64 := by
    simp only [hu2, SymState.toState_pc, maSymArith.res, E.eval]; exact bv_reloc_pc base 20#64 8#64
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x28 0#12)) := by
    rw [CodeAt.fetch_at hcode 7 0x01c2a023#32 (by decide) u2 (by rw [hu2pc]), decode_sw_x5_x28]
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hu2_5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x28).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + 32#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hr3 : RegsPreserved [] u2 u3 :=
    (setWord32_regsPreserved [] u2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have ht32 : ((BitVec.ofNat 64 t).truncate 32).toNat = t % 2 ^ 32 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hu3_word : ∀ i < N_LIMBS, u3.getWord32 (limbA i) =
      if i = j then (u2.getReg .x28).truncate 32 else u.getWord32 (limbA i) := by
    intro i hi
    unfold N_LIMBS SMALL_LIMBS at hi
    have hget : u3.getWord32 (limbA i) = (u2.setWord32 (limbA j) ((u2.getReg .x28).truncate 32)).getWord32 (limbA i) := by
      rw [hu3, hu2_5, hse0, BitVec.add_zero]; rfl
    rw [hget]
    split_ifs with hij
    · subst hij; exact getWord32_setWord32_eq _ _ _
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega)) (limbA_ne (by omega) (by omega) hij)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  have hsubN : CodeAt image (base + 32#64) maBlkNext := CodeAt.sub hcode 8 3 (by decide)
  have hst4 := symRun_reloc maSymNext maIndepNext hsubN u3 hu3pc trivial
  set w := maSymNext.res.st.toState u3 (maSymNext.res.pc.eval u3 + (base + 32#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5, .x11] u3 w := SymState.regsPreserved maPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil maMemNext u3 _
  have hu3_5 : u3.getReg .x5 = limbA j := by rw [hr3 .x5 (by simp), hu2_5]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 (0x1600 + 4 * N_LIMBS) := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]
  have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 t := by rw [hr3 .x28 (by simp), hu2_28]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hw11 : w.getReg .x11 = BitVec.ofNat 64 (t / 2 ^ 32) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_28, hsh32]
    exact bv_ofNat_shr ht64
  have hw5 : w.getReg .x5 = limbA (j + 1) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hwpc : w.pc = (if j + 1 = N_LIMBS then base + 44#64 else base + 16#64) := by
    simp only [hw, SymState.toState_pc, maSymNext.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult, hu3_5, hu3_7]
    have ha : (limbA j + 4#64).toNat = 0x1600 + 4 * (j + 1) := by
      rw [BitVec.toNat_add, limbA_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega
    have hb : (BitVec.ofNat 64 (0x1600 + 4 * N_LIMBS)).toNat = 0x1600 + 4 * 37 := by
      unfold N_LIMBS SMALL_LIMBS; decide
    rw [ha, hb]
    by_cases hlast : j + 1 = 37
    · rw [hlast]; simp only [show decide (0x1600 + 4 * 37 < 0x1600 + 4 * 37) = false by decide,
        Bool.false_eq_true, ↓reduceIte, if_pos (show 37 = N_LIMBS by rfl)]
      exact bv_reloc_pc base 32#64 12#64
    · have hlt : decide (0x1600 + 4 * (j + 1) < 0x1600 + 4 * 37) = true := decide_eq_true (by omega)
      simp only [hlt, ↓reduceIte, if_neg (show j + 1 ≠ N_LIMBS by unfold N_LIMBS SMALL_LIMBS; omega)]
      simpa using bv_reloc_pc base 32#64 0xfffffffffffffff0#64
  have hstAll : Steps image u 7 10 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
  have hregs : RegsPreserved [.x5, .x11, .x28] u w :=
    ((hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)).trans hr4 (fun _ h => h) (by decide)
  refine ⟨w, hstAll, hwpc, ⟨hw5, ?_, ?_, hw11, by simp [hpl], ?_, ?_⟩, hregs, ?_⟩
  · rw [hr4 .x7 (by decide), hu3_7]
  · rw [hr4 .x10 (by decide), hr3 .x10 (by simp), hr2 .x10 (by decide), hr1 .x10 (by decide), h10]
  · intro i hi
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by unfold N_LIMBS SMALL_LIMBS; omega)]
    by_cases hij : i = j
    · rw [if_pos hij, hu2_28, ht32, hij, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hpl, Nat.sub_self]; rfl
    · rw [if_neg hij, hlow i (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  · intro i hi1 hi2
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i hi2, if_neg (by omega)]
    exact hhigh i (by omega) hi2
  · intro wa hwa
    rw [hm4, hu3, MachineState.getMem_setPC, hu2_5, hse0, BitVec.add_zero,
      getMem_setWord32_ne _ _ _ _ (limbA_frame (by omega) wa hwa), hm2]
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem ma_loop {image : Image} {base : Word} (hcode : CodeAt image base mulAddLimbsCode)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) :
    ∀ m j c pre (u : MachineState), m + j = N_LIMBS → 1 ≤ m → c < 2 ^ 32 →
      u.pc = base + 16#64 → MaInv D ls j c pre u →
      ∃ w : MachineState, Steps image u (7 * m) (10 * m) w ∧ w.pc = base + 44#64 ∧
        (∀ i < N_LIMBS, (w.getWord32 (limbA i)).toNat = (pre ++ (FracCodec.mulAddLimbs32 D (ls.drop j) c).1).getD i 0) ∧
        w.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D (ls.drop j) c).2 ∧
        RegsPreserved [.x5, .x11, .x28] u w ∧
        (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ hm; omega
  | succ m ih =>
    intro j c pre u hsum _ hc hpc hinv
    have hj : j < N_LIMBS := by omega
    have hl32 : ls.getD j 0 < 2 ^ 32 := limbsOK_getD hok _
    obtain ⟨_, htc⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
    obtain ⟨w1, hst1, hpc1, hinv1, hr1, hm1⟩ := ma_iter hcode D hD ls hlen hok j c hc pre hj u hpc hinv
    have hdrop : ls.drop j = ls.getD j 0 :: ls.drop (j + 1) := getD_drop_cons (by rw [hlen]; exact hj)
    have hmal : FracCodec.mulAddLimbs32 D (ls.drop j) c =
        ((ls.getD j 0 * D + c) % 2 ^ 32 :: (FracCodec.mulAddLimbs32 D (ls.drop (j + 1)) ((ls.getD j 0 * D + c) / 2 ^ 32)).1,
         (FracCodec.mulAddLimbs32 D (ls.drop (j + 1)) ((ls.getD j 0 * D + c) / 2 ^ 32)).2) := by
      rw [hdrop]; rfl
    cases m with
    | zero =>
      have hj1 : j + 1 = N_LIMBS := by omega
      rw [if_pos hj1] at hpc1
      have hdrop1 : ls.drop (j + 1) = [] := by rw [List.drop_eq_nil_iff, hlen]; omega
      obtain ⟨_, _, _, h11, _, hlow, _⟩ := hinv1
      refine ⟨w1, by simpa using hst1, hpc1, ?_, ?_, hr1, hm1⟩
      · intro i hi; rw [hlow i (by omega), hmal, hdrop1]; simp [FracCodec.mulAddLimbs32]
      · rw [h11, hmal, hdrop1]; rfl
    | succ m' =>
      rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hst2, hpc2, hwords, h11, hr2, hm2⟩ :=
        ih (j + 1) _ _ w1 (by omega) (by omega) htc hpc1 hinv1
      refine ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, ?_, ?_,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun wa hwa => (hm2 wa hwa).trans (hm1 wa hwa)⟩
      · intro i hi; rw [hwords i hi, hmal, List.append_assoc]; rfl
      · rw [h11, hmal]

theorem mulAddLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base mulAddLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t : MachineState, Steps image s 264 375 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls c).1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D ls c).2 ∧
      RegsPreserved mulAddLimbsClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x1600 ∨ 0x1700 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  have hsub0 : CodeAt image base maBlkInit := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [maBlkInit] using this
  have hst0 := symRun_reloc maSymInit maIndepInit hsub0 s hpc trivial
  set u := maSymInit.res.st.toState s (maSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x7] s u := SymState.regsPreserved maPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil maMemInit s _
  have hupc : u.pc = base + 16#64 := by
    simp only [hu, SymState.toState_pc, maSymInit.res, E.eval]; exact bv_reloc_pc0 base 16#64
  have hinv : MaInv D ls 0 c [] u := by
    refine ⟨?_, ?_, by rw [hr0 .x10 (by decide), ha0], by rw [hr0 .x11 (by decide), ha1], rfl,
      fun i hi => by omega, ?_⟩
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval]; rfl
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval]; rfl
    · intro i _ hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i hi
  obtain ⟨w, hstL, hwpc, hwords, hw11, hrL, hmL⟩ :=
    ma_loop hcode D hD ls hlen hok N_LIMBS 0 c [] u (by rfl) (by decide) hc hupc hinv
  have hret := Steps.of_ret hcode 11 rfl w hwpc
  have hregs : RegsPreserved mulAddLimbsClob s w := hr0.trans hrL (by decide) (by decide)
  refine ⟨_, Steps.of_eq ((hst0.trans hstL).trans hret) (by rfl) (by rfl), ?_, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro i hi
    have : (w.setPC (w.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC]
    rw [this, hwords i hi]; simp
  · rw [MachineState.getReg_setPC, hw11]; simp
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro wa hwa; rw [MachineState.getMem_setPC, hmL wa hwa, hm0]

/-! ### 4. `get_bits` (`17` insns, verify) & `put_bits` (`21` insns, sign) on `SIG` (`0x50`) -/

def sigW (k : Nat) : Word := BitVec.ofNat 64 (0x50 + 8 * k)
def SigBit (s : MachineState) (b : Nat) : Bool := (s.getMem (sigW (b / 64))).getLsbD (b % 64)

theorem sigW_toNat {k : Nat} (hk : k < 2 ^ 40) : (sigW k).toNat = 0x50 + 8 * k := by
  unfold sigW; rw [BitVec.toNat_ofNat]; omega

private theorem and63 (pos : Nat) (hpos : pos < 2 ^ 64) :
    BitVec.ofNat 64 pos &&& 63#64 = BitVec.ofNat 64 (pos % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hpos, BitVec.toNat_ofNat (w := 64) (x := pos % 64),
    Nat.mod_eq_of_lt (show pos % 64 < 2 ^ 64 by omega)]
  have := Nat.and_two_pow_sub_one_eq_mod pos 6; simpa using this

private theorem window_nat (A B r n : Nat) (_hA : A < 2 ^ 64) (hr : r < 64) (hn : n ≤ 64) :
    (A / 2 ^ r + (B % 2 ^ r) * 2 ^ (64 - r)) % 2 ^ n = ((A + 2 ^ 64 * B) / 2 ^ r) % 2 ^ n := by
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - r) * 2 ^ r := by rw [← pow_add]; congr 1; omega
  have hsplit : (A + 2 ^ 64 * B) / 2 ^ r = A / 2 ^ r + B * 2 ^ (64 - r) := by
    rw [h64, show 2 ^ (64 - r) * 2 ^ r * B = (B * 2 ^ (64 - r)) * 2 ^ r by ring,
      Nat.add_mul_div_right _ _ (by positivity)]
  have hB : B * 2 ^ (64 - r) = (B % 2 ^ r) * 2 ^ (64 - r) + 2 ^ n * ((B / 2 ^ r) * 2 ^ (64 - n)) := by
    have h1 := Nat.mod_add_div B (2 ^ r)
    have h2 : (2 : Nat) ^ n * 2 ^ (64 - n) = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add, ← pow_add]; congr 1; omega
    calc B * 2 ^ (64 - r) = (B % 2 ^ r + 2 ^ r * (B / 2 ^ r)) * 2 ^ (64 - r) := by rw [h1]
      _ = (B % 2 ^ r) * 2 ^ (64 - r) + (B / 2 ^ r) * (2 ^ r * 2 ^ (64 - r)) := by ring
      _ = _ := by rw [← h2]; ring
  rw [hsplit, hB, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private def gbBlk0    : List (BitVec 32) := (getBitsCode.drop 0).take 7
private def gbBlkHi   : List (BitVec 32) := (getBitsCode.drop 7).take 5
private def gbBlkMask : List (BitVec 32) := (getBitsCode.drop 12).take 4

set_option maxRecDepth 100000 in shrincs_block gbSym0    := symRun {} gbBlk0    0x1000#64 10
set_option maxRecDepth 100000 in shrincs_block gbSymHi   := symRun {} gbBlkHi   0x1000#64 8
set_option maxRecDepth 100000 in shrincs_block gbSymMask := symRun {} gbBlkMask 0x1000#64 8

private theorem gbIndep0    : allPcIndep gbBlk0    = true := rfl
private theorem gbIndepHi   : allPcIndep gbBlkHi   = true := rfl
private theorem gbIndepMask : allPcIndep gbBlkMask = true := rfl

def getBitsClob : List Reg := [.x5, .x6, .x7, .x12, .x28]
private theorem gbPres0    : regFilePreserved getBitsClob gbSym0.res.st.regs    = true := rfl
private theorem gbPresHi   : regFilePreserved getBitsClob gbSymHi.res.st.regs   = true := rfl
private theorem gbPresMask : regFilePreserved getBitsClob gbSymMask.res.st.regs = true := rfl
private theorem gbMem0     : gbSym0.res.st.mem    = [] := rfl
private theorem gbMemHi    : gbSymHi.res.st.mem   = [] := rfl
private theorem gbMemMask  : gbSymMask.res.st.mem = [] := rfl

theorem getBits_spec {image : Image} {base : Word} (hcode : CodeAt image base getBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState, ∃ k, k ≤ 17 ∧ Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j < 64, (t.getReg .x12).getLsbD j = (decide (j < n) && SigBit s (pos + j))) ∧
      RegsPreserved getBitsClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 : CodeAt image base gbBlk0 := by
    have := CodeAt.sub hcode 0 7 (by decide); simpa [gbBlk0] using this
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA0 : (BitVec.ofNat 64 pos >>> 6) <<< 3 + 0x50#64 = sigW (pos / 64) := by
    rw [show (0x50#64 : Word) = BitVec.ofNat 64 0x50 from rfl, bv_ofNat_shr (by omega), bv_ofNat_shl,
      bv_ofNat_add]; unfold sigW; congr 1; omega
  have hA8 : sigW (pos / 64) + 8#64 = sigW (pos / 64 + 1) := by
    unfold sigW; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have hk0 := sigW_toNat (k := pos / 64) (by omega)
  have hk1 := sigW_toNat (k := pos / 64 + 1) (by omega)
  have hobl0 : gbSym0.res.obligs s := by
    simp only [Result.obligs, gbSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h6, h3]
    rw [hA0]
    exact accessValid_of_nat _ 8 (by rw [hk0]; unfold MEMORY_BYTES; omega) (by rw [hk0]; omega)
  have hst0 := symRun_reloc gbSym0 gbIndep0 hsub0 s hpc hobl0
  set u := gbSym0.res.st.toState s (gbSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved getBitsClob s u := SymState.regsPreserved gbPres0 s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil gbMem0 s _
  have hu5 : u.getReg .x5 = sigW (pos / 64) := by
    simp only [hu, SymState.toState_getReg, gbSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, h6, h3, hA0]
  have hu6 : u.getReg .x6 = BitVec.ofNat 64 (pos % 64) := by
    simp only [hu, SymState.toState_getReg, gbSym0.res, RegFile.get, E.eval, BinOp.eval, ha0]
    exact and63 pos (by omega)
  have hbo : (BitVec.ofNat 64 (pos % 64)).toNat % 64 = pos % 64 := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hu12 : u.getReg .x12 = s.getMem (sigW (pos / 64)) >>> (pos % 64) := by
    simp only [hu, SymState.toState_getReg, gbSym0.res, RegFile.get, E.eval, BinOp.eval,
      ha0, h6, h3, hA0, and63 pos (by omega), hbo]
  -- Produce state v at gb_mask (idx 12) whose x12 has bit j = SigBit s (pos + j) for all j < 64
  have hmid : ∃ v : MachineState, ∃ kv, kv ≤ 12 ∧ Steps image s kv kv v ∧
      v.pc = base + BitVec.ofNat 64 (4 * 12) ∧
      (∀ j < 64, (v.getReg .x12).getLsbD j = SigBit s (pos + j)) ∧
      RegsPreserved getBitsClob s v ∧ (∀ a, v.getMem a = s.getMem a) := by
    by_cases hbo0 : pos % 64 = 0
    · have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [hu, SymState.toState_pc, gbSym0.res, E.eval, CmpOp.eval, BinOp.eval, ha0,
          and63 pos (by omega), hbo0]
        exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 12))
      refine ⟨u, 7, by decide, hst0, hupc, ?_, hr0, hm0⟩
      intro j hj
      rw [hu12, hbo0]; simp only [BitVec.ushiftRight_zero, SigBit]
      have hd : (pos + j) / 64 = pos / 64 := by omega
      have hm : (pos + j) % 64 = j := by omega
      rw [hd, hm]
    · have hne0 : (BitVec.ofNat 64 (pos % 64) == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact hbo0 this
      have hupc : u.pc = base + BitVec.ofNat 64 (4 * 7) := by
        simp only [hu, SymState.toState_pc, gbSym0.res, E.eval, CmpOp.eval, BinOp.eval, ha0,
          and63 pos (by omega), hne0, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 7))
      have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) gbBlkHi := CodeAt.sub hcode 7 5 (by decide)
      have hoblHi : gbSymHi.res.obligs u := by
        simp only [Result.obligs, gbSymHi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5, hA8]
        exact accessValid_of_nat _ 8 (by rw [hk1]; unfold MEMORY_BYTES; omega) (by rw [hk1]; omega)
      have hstHi := symRun_reloc gbSymHi gbIndepHi hsubHi u hupc hoblHi
      set v := gbSymHi.res.st.toState u (gbSymHi.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 7) - 0x1000#64)) with hv
      have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [hv, SymState.toState_pc, gbSymHi.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 7)) (BitVec.ofNat 64 (4 * 5))
      have hrHi : RegsPreserved getBitsClob u v := SymState.regsPreserved gbPresHi u _
      have hmHi : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil gbMemHi u _
      have hsub64 : (64#64 : Word) - BitVec.ofNat 64 (pos % 64) = BitVec.ofNat 64 (64 - pos % 64) :=
        bv_ofNat_sub (by omega) (by decide)
      have hsh64 : (BitVec.ofNat 64 (64 - pos % 64)).toNat % 64 = 64 - pos % 64 := by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega
      refine ⟨v, 12, le_rfl, Steps.of_eq (hst0.trans hstHi) rfl rfl, hvpc, ?_,
        hr0.trans hrHi (fun _ h => h) (fun _ h => h), fun a => (hmHi a).trans (hm0 a)⟩
      intro j hj
      simp only [hv, SymState.toState_getReg, gbSymHi.res, RegFile.get, E.eval, BinOp.eval,
        hu5, hu6, hu12, hA8, hm0, hsub64, hsh64, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, SigBit]
      by_cases hlt : pos % 64 + j < 64
      · have hd : (pos + j) / 64 = pos / 64 := by omega
        have hm : (pos + j) % 64 = pos % 64 + j := by omega
        have hjl : j < 64 - pos % 64 := by omega
        simp [hd, hm, hjl, show pos % 64 + j < 64 by omega]
      · have hd : (pos + j) / 64 = pos / 64 + 1 := by omega
        have hm : (pos + j) % 64 = j - (64 - pos % 64) := by omega
        have hnot : ¬ (j < 64 - pos % 64) := by omega
        have hge : 64 ≤ pos % 64 + j := by omega
        rw [BitVec.getLsbD_of_ge _ _ hge]
        simp [hd, hm, hnot, hj]
  obtain ⟨v, kv, hkv, hstv, hvpc, hv12, hrv, hmv⟩ := hmid
  have hsubM : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) gbBlkMask := CodeAt.sub hcode 12 4 (by decide)
  have hstM := symRun_reloc gbSymMask gbIndepMask hsubM v hvpc trivial
  set w := gbSymMask.res.st.toState v (gbSymMask.res.pc.eval v + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64)) with hw
  have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 16) := by
    simp only [hw, SymState.toState_pc, gbSymMask.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (BitVec.ofNat 64 (4 * 4))
  have hret := Steps.of_ret hcode 16 rfl w hwpc
  have hrM : RegsPreserved getBitsClob v w := SymState.regsPreserved gbPresMask v _
  have hmM : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil gbMemMask v _
  have hregsAll := hrv.trans hrM (fun _ h => h) (fun _ h => h)
  have hv11 : v.getReg .x11 = BitVec.ofNat 64 n := by rw [hrv .x11 (by decide), ha1]
  have hsubn : (64#64 : Word) - BitVec.ofNat 64 n = BitVec.ofNat 64 (64 - n) :=
    bv_ofNat_sub hn (by decide)
  have hshn : (BitVec.ofNat 64 (64 - n)).toNat % 64 = 64 - n := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  refine ⟨_, kv + 5, by omega, Steps.of_eq ((hstv.trans hstM).trans hret)
      (by change kv + 4 + 1 = kv + 5; omega) (by change kv + 4 + 1 = kv + 5; omega),
    ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]
  · intro j hj
    rw [MachineState.getReg_setPC]
    simp only [hw, SymState.toState_getReg, gbSymMask.res, RegFile.get, E.eval, BinOp.eval,
      hv11, hsubn, hshn, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases hjn : j < n
    · simp only [hjn, decide_true, Bool.true_and, show 64 - n + j < 64 by omega,
        show ¬ (64 - n + j < 64 - n) by omega, show 64 - n + j - (64 - n) = j by omega]
      exact hv12 j hj
    · simp [hjn, show ¬ (64 - n + j < 64) by omega]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregsAll r hr
  · intro a; rw [MachineState.getMem_setPC, hmM, hmv]

private def pbBlk0  : List (BitVec 32) := (putBitsCode.drop 0).take 15
private def pbBlkHi : List (BitVec 32) := (putBitsCode.drop 15).take 5

set_option maxRecDepth 100000 in shrincs_block pbSym0  := symRun {} pbBlk0  0x1000#64 20
set_option maxRecDepth 100000 in shrincs_block pbSymHi := symRun {} pbBlkHi 0x1000#64 10

private theorem pbIndep0  : allPcIndep pbBlk0  = true := rfl
private theorem pbIndepHi : allPcIndep pbBlkHi = true := rfl

def putBitsClob : List Reg := [.x5, .x6, .x7, .x28, .x29, .x30]
private theorem pbPres0  : regFilePreserved putBitsClob pbSym0.res.st.regs  = true := rfl
private theorem pbPresHi : regFilePreserved putBitsClob pbSymHi.res.st.regs = true := rfl

theorem putBits_spec {image : Image} {base : Word} (hcode : CodeAt image base putBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (v : Word)
    (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : s.getReg .x12 = v) :
    ∃ t : MachineState, ∃ k, k ≤ 21 ∧ Steps image s k k t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ b < 2 ^ 20, SigBit t b =
        (SigBit s b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      MemEqOutside [(0x50 + 8 * (pos / 64), 0x50 + 8 * (pos / 64) + (if pos % 64 + n ≤ 64 then 8 else 16))] s t ∧
      RegsPreserved putBitsClob s t := by
  have hsub0 : CodeAt image base pbBlk0 := by
    have := CodeAt.sub hcode 0 15 (by decide); simpa [pbBlk0] using this
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hA0 : (BitVec.ofNat 64 pos >>> 6) <<< 3 + 0x50#64 = sigW (pos / 64) := by
    rw [show (0x50#64 : Word) = BitVec.ofNat 64 0x50 from rfl, bv_ofNat_shr (by omega), bv_ofNat_shl,
      bv_ofNat_add]; unfold sigW; congr 1; omega
  have hA8 : sigW (pos / 64) + 8#64 = sigW (pos / 64 + 1) := by
    unfold sigW; rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  have hk0 := sigW_toNat (k := pos / 64) (by omega)
  have hk1 := sigW_toNat (k := pos / 64 + 1) (by omega)
  have hobl0 : pbSym0.res.obligs s := by
    simp only [Result.obligs, pbSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h6, h3]
    rw [hA0]
    exact accessValid_of_nat _ 8 (by rw [hk0]; unfold MEMORY_BYTES; omega) (by rw [hk0]; omega)
  have hst0 := symRun_reloc pbSym0 pbIndep0 hsub0 s hpc hobl0
  set u := pbSym0.res.st.toState s (pbSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved putBitsClob s u := SymState.regsPreserved pbPres0 s _
  have hsubn : (64#64 : Word) - BitVec.ofNat 64 n = BitVec.ofNat 64 (64 - n) :=
    bv_ofNat_sub hn (by decide)
  have hshn : (BitVec.ofNat 64 (64 - n)).toNat % 64 = 64 - n := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : (BitVec.ofNat 64 (pos % 64)).toNat % 64 = pos % 64 := by
    rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  set v' := (v <<< (64 - n)) >>> (64 - n) with hv'
  have hv'_bit : ∀ j, v'.getLsbD j = (decide (j < n) && v.getLsbD j) := by
    intro j; simp only [hv', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases hj : j < n
    · simp [hj, show 64 - n + j < 64 by omega, show ¬ (64 - n + j < 64 - n) by omega,
        show 64 - n + j - (64 - n) = j by omega]
    · simp [hj, show ¬ (64 - n + j < 64) by omega]
  have humem : ∀ a, u.getMem a =
      if a = sigW (pos / 64) then s.getMem (sigW (pos / 64)) ||| (v' <<< (pos % 64)) else s.getMem a := by
    intro a; rw [hu, SymState.toState_getMem]
    simp only [pbSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha1, ha2, h6, h3,
      and63 pos (by omega), hsubn, hshn, hbo, hA0, hv']
  have hsum_toNat : (BitVec.ofNat 64 (pos % 64) + BitVec.ofNat 64 n).toNat = pos % 64 + n := by
    rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h heq => h (congrArg BitVec.toNat heq)
  by_cases hfit : pos % 64 + n ≤ 64
  · have hupc : u.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hu, SymState.toState_pc, pbSym0.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult, ha0, ha1,
        and63 pos (by omega), hsum_toNat]
      have hc : (!(decide ((64#64 : Word).toNat < pos % 64 + n))) = true := by
        rw [decide_eq_false (by simp; omega)]; rfl
      simp only [hc, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 20))
    have hret := Steps.of_ret hcode 20 rfl u hupc
    refine ⟨_, 16, by decide, Steps.of_eq (hst0.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
    · change u.getReg .x1 &&& ~~~1#64 = _; rw [hr0 .x1 (by decide)]
    · intro b hb
      simp only [SigBit, MachineState.getMem_setPC, humem]
      by_cases hw : b / 64 = pos / 64
      · rw [hw, if_pos rfl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hv'_bit]
        by_cases hge : pos % 64 ≤ b % 64
        · have h1 : pos ≤ b := by omega
          have h2 : decide (b < pos + n) = decide (b % 64 - pos % 64 < n) := by congr 1; apply propext; constructor <;> omega
          have h3 : b % 64 - pos % 64 = b - pos := by omega
          simp [h1, h2, h3, show ¬ (b % 64 < pos % 64) by omega, show b % 64 < 64 by omega]
        · have h1 : ¬ (pos ≤ b) := by omega
          simp [h1, show b % 64 < pos % 64 by omega]
      · have hneW : sigW (b / 64) ≠ sigW (pos / 64) :=
          hne _ _ (by rw [sigW_toNat (by omega), sigW_toNat (by omega)]; omega)
        rw [if_neg hneW]
        by_cases h1 : pos ≤ b
        · simp [h1, show ¬ (b < pos + n) by omega]
        · simp [h1]
    · intro a ha
      rw [MachineState.getMem_setPC, humem]
      have hdisj := ha (0x50 + 8 * (pos / 64), 0x50 + 8 * (pos / 64) + (if pos % 64 + n ≤ 64 then 8 else 16)) (by simp)
      rw [if_pos hfit] at hdisj
      rw [if_neg (hne _ _ (by rw [hk0]; omega))]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hr0 r hr
  · have hupc : u.pc = base + BitVec.ofNat 64 (4 * 15) := by
      simp only [hu, SymState.toState_pc, pbSym0.res, E.eval, CmpOp.eval, BinOp.eval, BitVec.ult, ha0, ha1,
        and63 pos (by omega), hsum_toNat]
      have hc : (!(decide ((64#64 : Word).toNat < pos % 64 + n))) = false := by
        rw [decide_eq_true (by simp; omega)]; rfl
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 15))
    have hu5 : u.getReg .x5 = sigW (pos / 64) := by
      simp only [hu, SymState.toState_getReg, pbSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, h6, h3, hA0]
    have hu6 : u.getReg .x6 = BitVec.ofNat 64 (pos % 64) := by
      simp only [hu, SymState.toState_getReg, pbSym0.res, RegFile.get, E.eval, BinOp.eval, ha0]
      exact and63 pos (by omega)
    have hu28 : u.getReg .x28 = 64#64 := by
      simp only [hu, SymState.toState_getReg, pbSym0.res, RegFile.get, E.eval]
    have hu29 : u.getReg .x29 = v' := by
      simp only [hu, SymState.toState_getReg, pbSym0.res, RegFile.get, E.eval, BinOp.eval,
        ha1, ha2, hsubn, hshn, hv']
    have hsubHi : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) pbBlkHi := CodeAt.sub hcode 15 5 (by decide)
    have hoblHi : pbSymHi.res.obligs u := by
      simp only [Result.obligs, pbSymHi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu5, hA8]
      exact accessValid_of_nat _ 8 (by rw [hk1]; unfold MEMORY_BYTES; omega) (by rw [hk1]; omega)
    have hstHi := symRun_reloc pbSymHi pbIndepHi hsubHi u hupc hoblHi
    set w := pbSymHi.res.st.toState u (pbSymHi.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hw
    have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 20) := by
      simp only [hw, SymState.toState_pc, pbSymHi.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 5))
    have hret := Steps.of_ret hcode 20 rfl w hwpc
    have hrHi : RegsPreserved putBitsClob u w := SymState.regsPreserved pbPresHi u _
    have hregsAll := hr0.trans hrHi (fun _ h => h) (fun _ h => h)
    have hsub64 : (64#64 : Word) - BitVec.ofNat 64 (pos % 64) = BitVec.ofNat 64 (64 - pos % 64) :=
      bv_ofNat_sub (by omega) (by decide)
    have hsh64 : (BitVec.ofNat 64 (64 - pos % 64)).toNat % 64 = 64 - pos % 64 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have hwmem : ∀ a, w.getMem a =
        if a = sigW (pos / 64 + 1) then s.getMem (sigW (pos / 64 + 1)) ||| (v' >>> (64 - pos % 64))
        else if a = sigW (pos / 64) then s.getMem (sigW (pos / 64)) ||| (v' <<< (pos % 64))
        else s.getMem a := by
      intro a; rw [hw, SymState.toState_getMem]
      simp only [pbSymHi.res, memEval, Addr.eval, E.eval, BinOp.eval, hu5, hu6, hu28, hu29,
        hA8, hsub64, hsh64]
      by_cases h1 : a = sigW (pos / 64 + 1)
      · rw [if_pos h1, if_pos h1, humem (sigW (pos / 64 + 1)), if_neg (hne _ _ (by rw [hk1, hk0]; omega))]
      · rw [if_neg h1, if_neg h1]; exact humem a
    refine ⟨_, 21, le_rfl, Steps.of_eq ((hst0.trans hstHi).trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]
    · intro b hb
      simp only [SigBit, MachineState.getMem_setPC, hwmem]
      by_cases hw1 : b / 64 = pos / 64 + 1
      · rw [hw1, if_pos rfl, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, hv'_bit]
        have h1 : pos ≤ b := by omega
        have h2 : decide (b < pos + n) = decide (64 - pos % 64 + b % 64 < n) := by congr 1; apply propext; constructor <;> omega
        have h3 : 64 - pos % 64 + b % 64 = b - pos := by omega
        simp [h1, h2, h3]
      · have hne1 : sigW (b / 64) ≠ sigW (pos / 64 + 1) :=
          hne _ _ (by rw [sigW_toNat (by omega), sigW_toNat (by omega)]; omega)
        rw [if_neg hne1]
        by_cases hw0 : b / 64 = pos / 64
        · rw [hw0, if_pos rfl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hv'_bit]
          by_cases hge : pos % 64 ≤ b % 64
          · have h1 : pos ≤ b := by omega
            have h2 : b < pos + n := by omega
            have h3 : b - pos < n := by omega
            have h4 : b % 64 - pos % 64 = b - pos := by omega
            simp [h1, h2, h3, h4, show ¬ (b % 64 < pos % 64) by omega, show b % 64 < 64 by omega]
          · simp [show ¬ (pos ≤ b) by omega, show b % 64 < pos % 64 by omega]
        · have hne0 : sigW (b / 64) ≠ sigW (pos / 64) :=
            hne _ _ (by rw [sigW_toNat (by omega), sigW_toNat (by omega)]; omega)
          rw [if_neg hne0]
          by_cases h1 : pos ≤ b
          · simp [h1, show ¬ (b < pos + n) by omega]
          · simp [h1]
    · intro a ha
      rw [MachineState.getMem_setPC, hwmem]
      have hdisj := ha (0x50 + 8 * (pos / 64), 0x50 + 8 * (pos / 64) + (if pos % 64 + n ≤ 64 then 8 else 16)) (by simp)
      rw [if_neg hfit] at hdisj
      rw [if_neg (hne _ _ (by rw [hk1]; omega)), if_neg (hne _ _ (by rw [hk0]; omega))]
    · intro r hr; rw [MachineState.getReg_setPC]; exact hregsAll r hr

end ShrincsGolfCandidate.Cubic3S.Machine.SigMem
