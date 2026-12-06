import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

/-!
# `S = 2,881 B` signature codec kernels (`SigMem.lean`)

Port of `SigMem.lean` onto the `bgs9l5-2883` (`9L5` Butterfly) images, gate-carry layout `S = PUB = 2,881 B`.
RV64IM specs of the split mixed-radix codec kernels, tied to `Security.WaveD.FracCodec`:
1. `LimbsAt`: the `37` `UInt32` limbs of `SMALL` (`1,183` bits: limbs `0..35` = bytes `[0, 144)`, limb `36` =
   bits `[1152, 1183)`) at `LIMBS = 0x4800` (`getWord32` view).
2. `divModLimbs_spec` (`divmod_limbs`, verify, `15` insns): `LIMBS ← (divModLimbs32 D ls).1`, `a0 ← rem`
   (one long-division pass, most significant limb first; `339` steps, `561` cycles).
3. `mulAddLimbs_spec` (`muladd_limbs`, sign, `10` insns): `LIMBS ← (mulAddLimbs32 D ls c).1`,
   `a1 ← carry` (Horner step, low limb first; `262` steps, `373` cycles).
4. `getBits_spec` (`get_bits`, verify, `13` insns): an `n ≤ 64`-bit window of the signature bit stream at
   `SIG = 80` (the raw stream starts at the unaligned bit `1183`).
5. `putBits_spec` (`put_bits`, sign, `18` insns): OR an `n`-bit value into the `WBUF = 0x5000` bit stream.
`get_bits` / `put_bits` are byte-identical to Wave D; `divmod_limbs` / `muladd_limbs` differ only in the
limb count (`37`) and start address (`0x4890`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigMem

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false

theorem rv64_divu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem rv64_remu_ofNat' (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_remu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n % d) := by
  unfold rv64_remu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1; simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ hd0) hd)]

/-! ### 1. Word32 memory lemmas and the limb array -/

theorem getWord32_setWord32_eq (s : MachineState) (a : Word) (v : BitVec 32) :
    (s.setWord32 a v).getWord32 a = v := by
  simp only [MachineState.getWord32, MachineState.setWord32, MachineState.getMem_setMem_eq]
  exact extractWord32_replaceWord32_eq _ _ _ (by have := byteOffset_lt_8 a; omega)

theorem getWord32_setWord32_ne (s : MachineState) (a a' : Word) (v : BitVec 32)
    (ha : a.toNat % 4 = 0) (ha' : a'.toNat % 4 = 0) (hne : a' ≠ a) :
    (s.setWord32 a v).getWord32 a' = s.getWord32 a' := by
  simp only [MachineState.getWord32, MachineState.setWord32]
  by_cases hal : alignToDword a' = alignToDword a
  · rw [hal, MachineState.getMem_setMem_eq]
    have hbo : byteOffset a / 4 ≠ byteOffset a' / 4 := by
      intro hdiv
      apply hne
      apply BitVec.eq_of_toNat_eq
      have h1 := alignToDword_add_byteOffset a
      have h2 := alignToDword_add_byteOffset a'
      have hb1 : byteOffset a % 4 = 0 := by rw [byteOffset_eq]; omega
      have hb2 : byteOffset a' % 4 = 0 := by rw [byteOffset_eq]; omega
      rw [hal] at h2; omega
    exact extractWord32_replaceWord32_ne _ _ _ _
      (by have := byteOffset_lt_8 a; omega) (by have := byteOffset_lt_8 a'; omega) hbo
  · rw [MachineState.getMem_setMem_ne hal]

theorem getMem_setWord32_ne (s : MachineState) (a : Word) (v : BitVec 32) (wa : Word)
    (hne : wa ≠ alignToDword a) : (s.setWord32 a v).getMem wa = s.getMem wa := by
  simp [MachineState.setWord32, MachineState.getMem_setMem_ne hne]

/-- Address of limb `i` (`LIMBS = 0x4800`). -/
def limbA (i : Nat) : Word := BitVec.ofNat 64 (0x4800 + 4 * i)

def N_LIMBS : Nat := 37

/-- The `37` `SMALL` limbs `ls` are in memory. -/
def LimbsAt (s : MachineState) (ls : List Nat) : Prop :=
  ∀ i < N_LIMBS, (s.getWord32 (limbA i)).toNat = ls.getD i 0

theorem limbA_toNat {i : Nat} (hi : i < 64) : (limbA i).toNat = 0x4800 + 4 * i := by
  unfold limbA; rw [BitVec.toNat_ofNat]; omega

theorem limbA_ne {i j : Nat} (hi : i < 64) (hj : j < 64) (h : i ≠ j) : limbA i ≠ limbA j := by
  intro he; have := congrArg BitVec.toNat he; rw [limbA_toNat hi, limbA_toNat hj] at this; omega

theorem limbA_valid {i : Nat} (hi : i < 64) : accessValid (limbA i) 4 = true :=
  accessValid_of_nat _ 4 (by rw [limbA_toNat hi]; unfold MEMORY_BYTES; omega) (by rw [limbA_toNat hi]; omega)

theorem limbA_align {i : Nat} (hi : i < 64) : (limbA i).toNat % 4 = 0 := by rw [limbA_toNat hi]; omega

/-- Limb stores never touch memory outside `[0x4800, 0x4900)`. -/
theorem limbA_frame {i : Nat} (hi : i < 64) (wa : Word) (h : wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) :
    wa ≠ alignToDword (limbA i) := by
  intro he; rw [he, alignToDword_toNat, limbA_toNat hi] at h; omega

theorem getD_drop_cons {ls : List Nat} {k : Nat} (hk : k < ls.length) :
    ls.drop k = ls.getD k 0 :: ls.drop (k + 1) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.drop_eq_getElem_cons hk

theorem limbsOK_drop {ls : List Nat} (h : FracCodec.LimbsOK ls) (k : Nat) : FracCodec.LimbsOK (ls.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem limbsOK_getD {ls : List Nat} (h : FracCodec.LimbsOK ls) (k : Nat) : ls.getD k 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : ls[k]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hk)

/-! ### 2. `divmod_limbs` (`15` insns, verify) -/

def dmCodeLit : List (BitVec 32) := [0x000052b7#32, 0x89028293#32, 0x00000313#32, 0x02500393#32,
  0x0002ee03#32, 0x02031313#32, 0x006e6e33#32, 0x02ae5eb3#32, 0x02ae7333#32, 0x01d2a023#32,
  0xffc28293#32, 0xfff38393#32, 0xfe0390e3#32, 0x00030513#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem divModLimbsCode_eq : divModLimbsCode = dmCodeLit := rfl

private def dmBlkInit : List (BitVec 32) := (dmCodeLit.drop 0).take 4
private def dmBlkArith : List (BitVec 32) := (dmCodeLit.drop 5).take 4
private def dmBlkNext : List (BitVec 32) := (dmCodeLit.drop 10).take 3
private def dmBlkFin : List (BitVec 32) := (dmCodeLit.drop 13).take 1
shrincs_block dmSymInit := symRun {} dmBlkInit 0x1000#64 6
shrincs_block dmSymArith := symRun {} dmBlkArith 0x1000#64 6
shrincs_block dmSymNext := symRun {} dmBlkNext 0x1000#64 6
shrincs_block dmSymFin := symRun {} dmBlkFin 0x1000#64 4
private theorem dmIndepInit : allPcIndep dmBlkInit = true := rfl
private theorem dmIndepArith : allPcIndep dmBlkArith = true := rfl
private theorem dmIndepNext : allPcIndep dmBlkNext = true := rfl
private theorem dmIndepFin : allPcIndep dmBlkFin = true := rfl

/-- Registers clobbered by `divmod_limbs` (`t0..t4`, `a0`). -/
def divModLimbsClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x29]
private theorem dmPresInit : regFilePreserved [.x5, .x6, .x7] dmSymInit.res.st.regs = true := rfl
private theorem dmPresArith : regFilePreserved [.x6, .x28, .x29] dmSymArith.res.st.regs = true := rfl
private theorem dmPresNext : regFilePreserved [.x5, .x7] dmSymNext.res.st.regs = true := rfl
private theorem dmPresFin : regFilePreserved [.x10] dmSymFin.res.st.regs = true := rfl
private theorem dmMemInit : dmSymInit.res.st.mem = [] := rfl
private theorem dmMemArith : dmSymArith.res.st.mem = [] := rfl
private theorem dmMemNext : dmSymNext.res.st.mem = [] := rfl
private theorem dmMemFin : dmSymFin.res.st.mem = [] := rfl

private theorem decode_lwu_x28_x5 : decodeInstruction 0x0002ee03#32 = some (.base (.LWU .x28 .x5 0#12)) := rfl
private theorem decode_sw_x5_x29 : decodeInstruction 0x01d2a023#32 = some (.base (.SW .x5 .x29 0#12)) := rfl

/-- Loop invariant of `dml_loop` (`base + 16`) with `k` limbs left. -/
def DmInv (D : Nat) (ls : List Nat) (k : Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * k - 4) ∧
  u.getReg .x6 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D (ls.drop k)).2 ∧
  u.getReg .x7 = BitVec.ofNat 64 k ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  (∀ i < k, (u.getWord32 (limbA i)).toNat = ls.getD i 0) ∧
  (∀ i, k ≤ i → i < N_LIMBS →
    (u.getWord32 (limbA i)).toNat = (FracCodec.divModLimbs32 D (ls.drop k)).1.getD (i - k) 0)

private theorem dm_iter {image : Image} {base : Word} (hcode : CodeAt image base dmCodeLit)
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (k : Nat) (hk1 : 1 ≤ k) (hk : k ≤ N_LIMBS)
    (u : MachineState) (hpc : u.pc = base + 16#64) (hinv : DmInv D ls k u) :
    ∃ w : MachineState, Steps image u 9 15 w ∧
      w.pc = (if k - 1 = 0 then base + 52#64 else base + 16#64) ∧
      DmInv D ls (k - 1) w ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29] u w ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  obtain ⟨h5, h6, h7, h10, hlow, hhigh⟩ := hinv
  unfold N_LIMBS at hlen hk
  set rest := ls.drop k with hrest
  set l := ls.getD (k - 1) 0 with hl
  have hdrop : ls.drop (k - 1) = l :: rest := by
    rw [hrest, show k = (k - 1) + 1 by omega]; exact getD_drop_cons (by omega)
  set r := (FracCodec.divModLimbs32 D rest).2 with hr
  have hrD : r < D := (FracCodec.divModLimbs32_ok hD0 hD (limbsOK_drop hok k)).2
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨hcur, hq⟩ := FracCodec.divStep_noOverflow hrD hD hl32
  have haddr : BitVec.ofNat 64 (0x4800 + 4 * k - 4) = limbA (k - 1) := by
    unfold limbA; congr 1; omega
  -- lwu t3, 0(t0)
  have hlwu_code : dmCodeLit[4]? = some 0x0002ee03#32 := rfl
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 4 _ hlwu_code u (by rw [hpc]), decode_lwu_x28_x5]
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
  have hu1pc : u1.pc = base + 20#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  -- slli, or, divu, remu
  have hsubA : CodeAt image (base + 20#64) dmBlkArith := CodeAt.sub hcode 5 4 (by decide)
  have hst2 := symRun_reloc dmSymArith dmIndepArith hsubA u1 hu1pc trivial
  set u2 := dmSymArith.res.st.toState u1 (dmSymArith.res.pc.eval u1 + (base + 20#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x6, .x28, .x29] u1 u2 := SymState.regsPreserved dmPresArith u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil dmMemArith u1 _
  have hu1_6 : u1.getReg .x6 = BitVec.ofNat 64 r := by rw [hr1 .x6 (by decide), h6]
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 D := by rw [hr1 .x10 (by decide), h10]
  have hcurbv : BitVec.ofNat 64 l ||| (BitVec.ofNat 64 r <<< 32) = BitVec.ofNat 64 (r * 2 ^ 32 + l) := by
    rw [bv_or_shift_eq_add (a := l) (b := r) (k := 32) hl32 (by norm_num) (lt_of_le_of_lt (Nat.le_add_right _ _) hcur)]; rw [Nat.add_comm l]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hu2_29 : u2.getReg .x29 = BitVec.ofNat 64 ((r * 2 ^ 32 + l) / D) := by
    simp only [hu2, SymState.toState_getReg, dmSymArith.res, RegFile.get, E.eval, BinOp.eval, hu1_28, hu1_6,
      hu1_10, hsh32, hcurbv]
    exact rv64_divu_ofNat' _ _ hcur hD0 (by omega)
  have hu2_6 : u2.getReg .x6 = BitVec.ofNat 64 ((r * 2 ^ 32 + l) % D) := by
    simp only [hu2, SymState.toState_getReg, dmSymArith.res, RegFile.get, E.eval, BinOp.eval, hu1_28, hu1_6,
      hu1_10, hsh32, hcurbv]
    exact rv64_remu_ofNat' _ _ hcur hD0 (by omega)
  have hu2pc : u2.pc = base + 36#64 := by
    simp only [hu2, SymState.toState_pc, dmSymArith.res, E.eval]; exact bv_reloc_pc base 20#64 16#64
  -- sw t4, 0(t0)
  have hsw_code : dmCodeLit[9]? = some 0x01d2a023#32 := rfl
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode 9 _ hsw_code u2 (by rw [hu2pc]), decode_sw_x5_x29]
  have hu2_5 : u2.getReg .x5 = limbA (k - 1) := by rw [hr2 .x5 (by decide), hr1 .x5 (by decide), h5, haddr]
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hu2_5, hse0, BitVec.add_zero]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0#12) ((u2.getReg .x29).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + 40#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hr3 : RegsPreserved [] u2 u3 :=
    (setWord32_regsPreserved [] u2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hq32 : ((BitVec.ofNat 64 ((r * 2 ^ 32 + l) / D)).truncate 32).toNat = (r * 2 ^ 32 + l) / D := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_trans hq (by norm_num)), Nat.mod_eq_of_lt hq]
  have hu3_word : ∀ i < N_LIMBS, u3.getWord32 (limbA i) =
      if i = k - 1 then (u2.getReg .x29).truncate 32 else u.getWord32 (limbA i) := by
    intro i hi
    unfold N_LIMBS at hi
    have hget : u3.getWord32 (limbA i) = (u2.setWord32 (limbA (k - 1)) ((u2.getReg .x29).truncate 32)).getWord32 (limbA i) := by
      rw [hu3, hu2_5, hse0, BitVec.add_zero]; rfl
    rw [hget]
    split_ifs with hik
    · subst hik; exact getWord32_setWord32_eq _ _ _
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega)) (limbA_ne (by omega) (by omega) hik)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  -- addi t0; addi t2; bnez
  have hsubN : CodeAt image (base + 40#64) dmBlkNext := CodeAt.sub hcode 10 3 (by decide)
  have hst4 := symRun_reloc dmSymNext dmIndepNext hsubN u3 hu3pc trivial
  set w := dmSymNext.res.st.toState u3 (dmSymNext.res.pc.eval u3 + (base + 40#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5, .x7] u3 w := SymState.regsPreserved dmPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil dmMemNext u3 _
  have hu3_5 : u3.getReg .x5 = limbA (k - 1) := by rw [hr3 .x5 (by simp), hu2_5]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 k := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]
  have hk1bv : BitVec.ofNat 64 k + 0xffffffffffffffff#64 = BitVec.ofNat 64 (k - 1) := by
    rw [show k = (k - 1) + 1 by omega, bv_ofNat_add_neg1 (by omega)]; simp
  have hw7 : w.getReg .x7 = BitVec.ofNat 64 (k - 1) := by
    simp only [hw, SymState.toState_getReg, dmSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_7, hk1bv]
  have hw5 : w.getReg .x5 = BitVec.ofNat 64 (0x4800 + 4 * (k - 1) - 4) := by
    simp only [hw, SymState.toState_getReg, dmSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, limbA_toNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega
  have hwpc : w.pc = (if k - 1 = 0 then base + 52#64 else base + 16#64) := by
    simp only [hw, SymState.toState_pc, dmSymNext.res, E.eval, CmpOp.eval, BinOp.eval, hu3_7, hk1bv]
    by_cases h0 : k - 1 = 0
    · rw [h0]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, if_pos rfl]
      exact bv_reloc_pc base 40#64 12#64
    · have hne : BitVec.ofNat 64 (k - 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 40#64 0xffffffffffffffe8#64
  have hstAll : Steps image u 9 15 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
  have hregs : RegsPreserved [.x5, .x6, .x7, .x28, .x29] u w :=
    ((hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)).trans hr4 (fun _ h => h) (by decide)
  refine ⟨w, hstAll, hwpc, ⟨hw5, ?_, hw7, ?_, ?_, ?_⟩, hregs, ?_⟩
  · rw [hr4 .x6 (by decide), hr3 .x6 (by simp), hu2_6, hdrop]; rfl
  · rw [hr4 .x10 (by decide), hr3 .x10 (by simp), hr2 .x10 (by decide), hu1_10]
  · intro i hi
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by unfold N_LIMBS; omega), if_neg (by omega)]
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

private theorem dm_loop {image : Image} {base : Word} (hcode : CodeAt image base dmCodeLit)
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) :
    ∀ k, 1 ≤ k → k ≤ N_LIMBS → ∀ u : MachineState, u.pc = base + 16#64 → DmInv D ls k u →
      ∃ w : MachineState, Steps image u (9 * k) (15 * k) w ∧ w.pc = base + 52#64 ∧ DmInv D ls 0 w ∧
        RegsPreserved [.x5, .x6, .x7, .x28, .x29] u w ∧
        (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hk u hpc hinv
    obtain ⟨w1, hst1, hpc1, hinv1, hr1, hm1⟩ := dm_iter hcode D hD0 hD ls hlen hok (k + 1) (by omega) hk u hpc hinv
    simp only [Nat.add_sub_cancel] at hpc1 hinv1
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨w1, hst1, by simpa using hpc1, hinv1, hr1, hm1⟩
    · rw [if_neg hk0] at hpc1
      obtain ⟨w2, hst2, hpc2, hinv2, hr2, hm2⟩ := ih (by omega) (by omega) w1 hpc1 hinv1
      exact ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, hinv2,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun wa hwa => (hm2 wa hwa).trans (hm1 wa hwa)⟩

/-- **`divmod_limbs` spec**: with the `37` limbs `ls` at `LIMBS` and `a0 = D` (`0 < D ≤ 2^32`), one long-division
    pass leaves `(divModLimbs32 D ls).1` in `LIMBS` and the remainder in `a0` (`339` steps, `561` cycles). -/
theorem divModLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base divModLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D : Nat) (hD0 : 0 < D) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls) (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) :
    ∃ t : MachineState, Steps image s 339 561 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAt t (FracCodec.divModLimbs32 D ls).1 ∧
      t.getReg .x10 = BitVec.ofNat 64 (FracCodec.divModLimbs32 D ls).2 ∧
      RegsPreserved divModLimbsClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  rw [divModLimbsCode_eq] at hcode
  have hsub0 : CodeAt image base dmBlkInit := by
    have := CodeAt.sub hcode 0 4 (by decide); simpa [dmBlkInit] using this
  have hst0 := symRun_reloc dmSymInit dmIndepInit hsub0 s hpc trivial
  set u := dmSymInit.res.st.toState s (dmSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x6, .x7] s u := SymState.regsPreserved dmPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil dmMemInit s _
  have hupc : u.pc = base + 16#64 := by
    simp only [hu, SymState.toState_pc, dmSymInit.res, E.eval]; exact bv_reloc_pc0 base 16#64
  have hdrop37 : ls.drop 37 = [] := by rw [List.drop_eq_nil_iff]; unfold N_LIMBS at hlen; omega
  have hinv : DmInv D ls 37 u := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval]
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval, hdrop37]; rfl
    · simp only [hu, SymState.toState_getReg, dmSymInit.res, RegFile.get, E.eval]
    · rw [hr0 .x10 (by decide), ha0]
    · intro i hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i (by unfold N_LIMBS; omega)
    · intro i hi1 hi2; unfold N_LIMBS at hi2; omega
  obtain ⟨w, hstL, hwpc, ⟨_, hw6, _, _, _, hwhigh⟩, hrL, hmL⟩ :=
    dm_loop hcode D hD0 hD ls hlen hok 37 (by decide) (by decide) u hupc hinv
  have hsubF : CodeAt image (base + 52#64) dmBlkFin := CodeAt.sub hcode 13 1 (by decide)
  have hstF := symRun_reloc dmSymFin dmIndepFin hsubF w hwpc trivial
  set w2 := dmSymFin.res.st.toState w (dmSymFin.res.pc.eval w + (base + 52#64 - 0x1000#64)) with hw2
  have hrF : RegsPreserved [.x10] w w2 := SymState.regsPreserved dmPresFin w _
  have hw2pc : w2.pc = base + BitVec.ofNat 64 (4 * 14) := by
    simp only [hw2, SymState.toState_pc, dmSymFin.res, E.eval]; exact bv_reloc_pc base 52#64 4#64
  have hret := Steps.of_ret hcode 14 rfl w2 hw2pc
  have hregs : RegsPreserved divModLimbsClob s w2 :=
    ((hr0.trans hrL (by decide) (by decide)).trans hrF (fun _ h => h) (by decide))
  refine ⟨_, Steps.of_eq (((hst0.trans hstL).trans hstF).trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change w2.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro i hi
    have : (w2.setPC (w2.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC, hw2, SymState.memEq_of_nil dmMemFin w _]
    rw [this, hwhigh i (Nat.zero_le _) hi]; simp
  · rw [MachineState.getReg_setPC]
    simp only [hw2, SymState.toState_getReg, dmSymFin.res, RegFile.get, E.eval, hw6]; rfl
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro wa hwa
    rw [MachineState.getMem_setPC, hw2, SymState.memEq_of_nil dmMemFin w _, hmL wa hwa, hm0]

/-! ### 3. `muladd_limbs` (`10` insns, sign) -/

def maCodeLit : List (BitVec 32) := [0x000052b7#32, 0x09428393#32, 0x8002ee03#32, 0x02ae0e33#32,
  0x00be0e33#32, 0x81c2a023#32, 0x020e5593#32, 0x00428293#32, 0xfe7294e3#32, 0x00008067#32]

set_option maxRecDepth 100000 in
theorem mulAddLimbsCode_eq : mulAddLimbsCode = maCodeLit := rfl

private def maBlkInit : List (BitVec 32) := (maCodeLit.drop 0).take 2
private def maBlkArith : List (BitVec 32) := (maCodeLit.drop 3).take 2
private def maBlkNext : List (BitVec 32) := (maCodeLit.drop 6).take 3
shrincs_block maSymInit := symRun {} maBlkInit 0x1000#64 6
shrincs_block maSymArith := symRun {} maBlkArith 0x1000#64 4
shrincs_block maSymNext := symRun {} maBlkNext 0x1000#64 6
private theorem maIndepInit : allPcIndep maBlkInit = true := rfl
private theorem maIndepArith : allPcIndep maBlkArith = true := rfl
private theorem maIndepNext : allPcIndep maBlkNext = true := rfl

/-- Registers clobbered by `muladd_limbs` (`t0`, `t2`, `t3`, `a1`). -/
def mulAddLimbsClob : List Reg := [.x5, .x7, .x11, .x28]
private theorem maPresInit : regFilePreserved [.x5, .x7] maSymInit.res.st.regs = true := rfl
private theorem maPresArith : regFilePreserved [.x28] maSymArith.res.st.regs = true := rfl
private theorem maPresNext : regFilePreserved [.x5, .x11] maSymNext.res.st.regs = true := rfl
private theorem maMemInit : maSymInit.res.st.mem = [] := rfl
private theorem maMemArith : maSymArith.res.st.mem = [] := rfl
private theorem maMemNext : maSymNext.res.st.mem = [] := rfl

private theorem decode_sw_x5_x28 : decodeInstruction 0x81c2a023#32 = some (.base (.SW .x5 .x28 0x800#12)) := rfl

/-- `t0 - 2048` addresses limb `j` when `t0 = 0x5000 + 4 j`. -/
private theorem ma_addr {j : Nat} (hj : j < 64) :
    BitVec.ofNat 64 (0x5000 + 4 * j) + signExtend12 0x800#12 = limbA j := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
    show (signExtend12 0x800#12).toNat = 2 ^ 64 - 2048 from rfl, limbA_toNat hj]
  omega

/-- Loop invariant of `mal_loop` (`base + 8`) after `j` limbs, carry `c`, outputs `pre`. -/
def MaInv (D : Nat) (ls : List Nat) (j c : Nat) (pre : List Nat) (u : MachineState) : Prop :=
  u.getReg .x5 = BitVec.ofNat 64 (0x5000 + 4 * j) ∧
  u.getReg .x7 = BitVec.ofNat 64 (0x5000 + 4 * N_LIMBS) ∧
  u.getReg .x10 = BitVec.ofNat 64 D ∧
  u.getReg .x11 = BitVec.ofNat 64 c ∧
  pre.length = j ∧
  (∀ i < j, (u.getWord32 (limbA i)).toNat = pre.getD i 0) ∧
  (∀ i, j ≤ i → i < N_LIMBS → (u.getWord32 (limbA i)).toNat = ls.getD i 0)

private theorem ma_iter {image : Image} {base : Word} (hcode : CodeAt image base maCodeLit)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (j c : Nat) (hc : c < 2 ^ 32) (pre : List Nat) (hj : j < N_LIMBS)
    (u : MachineState) (hpc : u.pc = base + 8#64) (hinv : MaInv D ls j c pre u) :
    let t := ls.getD j 0 * D + c
    ∃ w : MachineState, Steps image u 7 10 w ∧
      w.pc = (if j + 1 = N_LIMBS then base + 36#64 else base + 8#64) ∧
      MaInv D ls (j + 1) (t / 2 ^ 32) (pre ++ [t % 2 ^ 32]) w ∧
      RegsPreserved mulAddLimbsClob u w ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro t
  obtain ⟨h5, h7, h10, h11, hpl, hlow, hhigh⟩ := hinv
  unfold N_LIMBS at hlen hj h7
  set l := ls.getD j 0 with hl
  have hl32 : l < 2 ^ 32 := limbsOK_getD hok _
  obtain ⟨ht64, htc⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
  have haddr : u.getReg .x5 + signExtend12 0x800#12 = limbA j := by rw [h5]; exact ma_addr (by omega)
  have hlwu_code : maCodeLit[2]? = some 0x8002ee03#32 := rfl
  have hf1 : fetch image u = some (.base (.LWU .x28 .x5 0x800#12)) := by
    rw [CodeAt.fetch_at hcode 2 _ hlwu_code u (by rw [hpc])]; rfl
  have hv1 : accessValid (u.getReg .x5 + signExtend12 0x800#12) 4 = true := by
    rw [haddr]; exact limbA_valid (by omega)
  have hst1 := Steps.of_lwu hf1 hv1
  set u1 := (u.setReg .x28 ((u.getWord32 (u.getReg .x5 + signExtend12 0x800#12)).zeroExtend 64)).setPC (u.pc + 4#64) with hu1
  have hu1_28 : u1.getReg .x28 = BitVec.ofNat 64 l := by
    rw [hu1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr]
    apply BitVec.eq_of_toNat_eq
    rw [bv_ofNat_toNat_of_lt (by omega)]
    change (BitVec.setWidth 64 _).toNat = _
    rw [BitVec.toNat_setWidth, hhigh j le_rfl (by unfold N_LIMBS; omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hr1 : RegsPreserved [.x28] u u1 :=
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hu1pc : u1.pc = base + 12#64 := by change u.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; rfl
  have hsubA : CodeAt image (base + 12#64) maBlkArith := CodeAt.sub hcode 3 2 (by decide)
  have hst2 := symRun_reloc maSymArith maIndepArith hsubA u1 hu1pc trivial
  set u2 := maSymArith.res.st.toState u1 (maSymArith.res.pc.eval u1 + (base + 12#64 - 0x1000#64)) with hu2
  have hr2 : RegsPreserved [.x28] u1 u2 := SymState.regsPreserved maPresArith u1 _
  have hm2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil maMemArith u1 _
  have hmul : BitVec.ofNat 64 l * BitVec.ofNat 64 D = BitVec.ofNat 64 (l * D) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (n := l) (by omega), bv_ofNat_toNat_of_lt (n := D) (by omega),
      bv_ofNat_toNat_of_lt (n := l * D) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 t := by
    simp only [hu2, SymState.toState_getReg, maSymArith.res, RegFile.get, E.eval, BinOp.eval, hu1_28,
      hr1 .x10 (by decide), hr1 .x11 (by decide), h10, h11, hmul, bv_ofNat_add]
    rfl
  have hu2pc : u2.pc = base + 20#64 := by
    simp only [hu2, SymState.toState_pc, maSymArith.res, E.eval]; exact bv_reloc_pc base 12#64 8#64
  have hsw_code : maCodeLit[5]? = some 0x81c2a023#32 := rfl
  have hf3 : fetch image u2 = some (.base (.SW .x5 .x28 0x800#12)) := by
    rw [CodeAt.fetch_at hcode 5 _ hsw_code u2 (by rw [hu2pc]), decode_sw_x5_x28]
  have hu2_5 : u2.getReg .x5 + signExtend12 0x800#12 = limbA j := by
    rw [hr2 .x5 (by decide), hr1 .x5 (by decide), haddr]
  have hv3 : accessValid (u2.getReg .x5 + signExtend12 0x800#12) 4 = true := by
    rw [hu2_5]; exact limbA_valid (by omega)
  have hst3 := Steps.of_sw hf3 hv3
  set u3 := (u2.setWord32 (u2.getReg .x5 + signExtend12 0x800#12) ((u2.getReg .x28).truncate 32)).setPC (u2.pc + 4#64) with hu3
  have hu3pc : u3.pc = base + 24#64 := by change u2.pc + 4#64 = _; rw [hu2pc, BitVec.add_assoc]; rfl
  have hr3 : RegsPreserved [] u2 u3 :=
    (setWord32_regsPreserved [] u2 _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have ht32 : ((BitVec.ofNat 64 t).truncate 32).toNat = t % 2 ^ 32 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht64]
  have hu3_word : ∀ i < N_LIMBS, u3.getWord32 (limbA i) =
      if i = j then (u2.getReg .x28).truncate 32 else u.getWord32 (limbA i) := by
    intro i hi
    unfold N_LIMBS at hi
    have hget : u3.getWord32 (limbA i) = (u2.setWord32 (limbA j) ((u2.getReg .x28).truncate 32)).getWord32 (limbA i) := by
      rw [hu3, hu2_5]; rfl
    rw [hget]
    split_ifs with hij
    · subst hij; exact getWord32_setWord32_eq _ _ _
    · rw [getWord32_setWord32_ne _ _ _ _ (limbA_align (by omega)) (limbA_align (by omega)) (limbA_ne (by omega) (by omega) hij)]
      unfold MachineState.getWord32; rw [hm2]; rfl
  have hsubN : CodeAt image (base + 24#64) maBlkNext := CodeAt.sub hcode 6 3 (by decide)
  have hst4 := symRun_reloc maSymNext maIndepNext hsubN u3 hu3pc trivial
  set w := maSymNext.res.st.toState u3 (maSymNext.res.pc.eval u3 + (base + 24#64 - 0x1000#64)) with hw
  have hr4 : RegsPreserved [.x5, .x11] u3 w := SymState.regsPreserved maPresNext u3 _
  have hm4 : ∀ a, w.getMem a = u3.getMem a := SymState.memEq_of_nil maMemNext u3 _
  have hu3_5 : u3.getReg .x5 = BitVec.ofNat 64 (0x5000 + 4 * j) := by
    rw [hr3 .x5 (by simp), hr2 .x5 (by decide), hr1 .x5 (by decide), h5]
  have hu3_7 : u3.getReg .x7 = BitVec.ofNat 64 (0x5000 + 4 * 37) := by
    rw [hr3 .x7 (by simp), hr2 .x7 (by decide), hr1 .x7 (by decide), h7]
  have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 t := by rw [hr3 .x28 (by simp), hu2_28]
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hw11 : w.getReg .x11 = BitVec.ofNat 64 (t / 2 ^ 32) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_28, hsh32]
    exact bv_ofNat_shr ht64
  have h5' : BitVec.ofNat 64 (0x5000 + 4 * j) + 4#64 = BitVec.ofNat 64 (0x5000 + 4 * (j + 1)) := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]; congr 1
  have hw5 : w.getReg .x5 = BitVec.ofNat 64 (0x5000 + 4 * (j + 1)) := by
    simp only [hw, SymState.toState_getReg, maSymNext.res, RegFile.get, E.eval, BinOp.eval, hu3_5, h5']
  have hw7 : w.getReg .x7 = BitVec.ofNat 64 (0x5000 + 4 * N_LIMBS) := by
    rw [hr4 .x7 (by decide), hu3_7]; rfl
  have hwpc : w.pc = (if j + 1 = N_LIMBS then base + 36#64 else base + 8#64) := by
    simp only [hw, SymState.toState_pc, maSymNext.res, E.eval, CmpOp.eval, BinOp.eval, hu3_5, hu3_7, h5']
    unfold N_LIMBS
    by_cases h0 : j + 1 = 37
    · rw [h0, if_pos rfl]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base 24#64 12#64
    · have hne : BitVec.ofNat 64 (0x5000 + 4 * (j + 1)) ≠ BitVec.ofNat 64 (0x5000 + 4 * 37) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      simp only [bne_iff_ne.mpr hne, ↓reduceIte, if_neg h0]
      simpa using bv_reloc_pc base 24#64 0xfffffffffffffff0#64
  have hstAll : Steps image u 7 10 w := Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl
  have hregs : RegsPreserved mulAddLimbsClob u w :=
    ((hr1.trans hr2 (by decide) (by decide)).trans hr3 (fun _ h => h) (by simp)).trans hr4 (fun _ h => h) (by decide)
  refine ⟨w, hstAll, hwpc, ⟨hw5, hw7, ?_, hw11, by simp [hpl], ?_, ?_⟩, hregs, ?_⟩
  · rw [hr4 .x10 (by decide), hr3 .x10 (by simp), hr2 .x10 (by decide), hr1 .x10 (by decide), h10]
  · intro i hi
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i (by unfold N_LIMBS; omega)]
    by_cases hij : i = j
    · rw [if_pos hij, hu2_28, ht32, hij, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpl,
        Nat.sub_self]; rfl
    · rw [if_neg hij, hlow i (by omega)]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by rw [hpl]; omega)]
  · intro i hi1 hi2
    have : w.getWord32 (limbA i) = u3.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm4]
    rw [this, hu3_word i hi2, if_neg (by omega)]
    exact hhigh i (by omega) hi2
  · intro wa hwa
    rw [hm4, hu3, MachineState.getMem_setPC, hu2_5,
      getMem_setWord32_ne _ _ _ _ (limbA_frame (by omega) wa hwa), hm2]
    rw [hu1, MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem ma_loop {image : Image} {base : Word} (hcode : CodeAt image base maCodeLit)
    (D : Nat) (hD : D ≤ 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) :
    ∀ m j c (pre : List Nat) (u : MachineState), j + m = N_LIMBS → 1 ≤ m → c < 2 ^ 32 →
      u.pc = base + 8#64 → MaInv D ls j c pre u →
      ∃ w : MachineState, Steps image u (7 * m) (10 * m) w ∧ w.pc = base + 36#64 ∧
        (∀ i < N_LIMBS, (w.getWord32 (limbA i)).toNat =
          (pre ++ (FracCodec.mulAddLimbs32 D (ls.drop j) c).1).getD i 0) ∧
        w.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D (ls.drop j) c).2 ∧
        w.getReg .x10 = u.getReg .x10 ∧
        RegsPreserved mulAddLimbsClob u w ∧
        (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → w.getMem wa = u.getMem wa) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; omega
  | succ m ih =>
    intro j c pre u hjm _ hc hpc hinv
    have hj : j < N_LIMBS := by omega
    have hl32 : ls.getD j 0 < 2 ^ 32 := limbsOK_getD hok _
    obtain ⟨_, htc⟩ := FracCodec.mulAddStep_noOverflow hD hl32 hc
    obtain ⟨w1, hst1, hpc1, hinv1, hr1, hm1⟩ := ma_iter hcode D hD ls hlen hok j c hc pre hj u hpc hinv
    have hdrop : ls.drop j = ls.getD j 0 :: ls.drop (j + 1) := getD_drop_cons (by rw [hlen]; exact hj)
    have hmal : FracCodec.mulAddLimbs32 D (ls.drop j) c =
        ((ls.getD j 0 * D + c) % 2 ^ 32 :: (FracCodec.mulAddLimbs32 D (ls.drop (j + 1)) ((ls.getD j 0 * D + c) / 2 ^ 32)).1,
         (FracCodec.mulAddLimbs32 D (ls.drop (j + 1)) ((ls.getD j 0 * D + c) / 2 ^ 32)).2) := by
      rw [hdrop]; rfl
    have hx10 : w1.getReg .x10 = u.getReg .x10 := hr1 .x10 (by decide)
    by_cases hm0 : m = 0
    · subst hm0
      have hj1 : j + 1 = N_LIMBS := by omega
      rw [if_pos hj1] at hpc1
      have hdrop1 : ls.drop (j + 1) = [] := by rw [List.drop_eq_nil_iff, hlen]; omega
      obtain ⟨_, _, _, h11, hpl, hlow, _⟩ := hinv1
      refine ⟨w1, by simpa using hst1, hpc1, ?_, ?_, hx10, hr1, hm1⟩
      · intro i hi
        rw [hlow i (by omega), hmal, hdrop1]; simp [FracCodec.mulAddLimbs32]
      · rw [h11, hmal, hdrop1]; rfl
    · rw [if_neg (by omega)] at hpc1
      obtain ⟨w2, hst2, hpc2, hwords, h11, h10, hr2, hm2⟩ :=
        ih (j + 1) _ _ w1 (by omega) (by omega) htc hpc1 hinv1
      refine ⟨w2, Steps.of_eq (hst1.trans hst2) (by ring) (by ring), hpc2, ?_, ?_, h10.trans hx10,
        hr1.trans hr2 (fun _ h => h) (fun _ h => h), fun wa hwa => (hm2 wa hwa).trans (hm1 wa hwa)⟩
      · intro i hi; rw [hwords i hi, hmal, List.append_assoc]; rfl
      · rw [h11, hmal]

/-- **`muladd_limbs` spec**: with limbs `ls` at `LIMBS`, `a0 = D ≤ 2^32` and `a1 = c < 2^32`, one Horner step
    leaves `(mulAddLimbs32 D ls c).1` in `LIMBS` and the carry-out in `a1` (`262` steps, `373` cycles). -/
theorem mulAddLimbs_spec {image : Image} {base : Word} (hcode : CodeAt image base mulAddLimbsCode)
    (s : MachineState) (hpc : s.pc = base)
    (D c : Nat) (hD : D ≤ 2 ^ 32) (hc : c < 2 ^ 32) (ls : List Nat) (hlen : ls.length = N_LIMBS)
    (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 D) (ha1 : s.getReg .x11 = BitVec.ofNat 64 c) :
    ∃ t : MachineState, Steps image s 262 373 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      LimbsAt t (FracCodec.mulAddLimbs32 D ls c).1 ∧
      t.getReg .x11 = BitVec.ofNat 64 (FracCodec.mulAddLimbs32 D ls c).2 ∧
      RegsPreserved mulAddLimbsClob s t ∧
      (∀ wa : Word, (wa.toNat < 0x4800 ∨ 0x4900 ≤ wa.toNat) → t.getMem wa = s.getMem wa) := by
  rw [mulAddLimbsCode_eq] at hcode
  have hsub0 : CodeAt image base maBlkInit := by
    have := CodeAt.sub hcode 0 2 (by decide); simpa [maBlkInit] using this
  have hst0 := symRun_reloc maSymInit maIndepInit hsub0 s hpc trivial
  set u := maSymInit.res.st.toState s (maSymInit.res.pc.eval s + (base - 0x1000#64)) with hu
  have hr0 : RegsPreserved [.x5, .x7] s u := SymState.regsPreserved maPresInit s _
  have hm0 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil maMemInit s _
  have hupc : u.pc = base + 8#64 := by
    simp only [hu, SymState.toState_pc, maSymInit.res, E.eval]; exact bv_reloc_pc0 base 8#64
  have hinv : MaInv D ls 0 c [] u := by
    refine ⟨?_, ?_, by rw [hr0 .x10 (by decide), ha0], by rw [hr0 .x11 (by decide), ha1], rfl,
      fun i hi => by omega, ?_⟩
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval]
      try rfl
    · simp only [hu, SymState.toState_getReg, maSymInit.res, RegFile.get, E.eval, BinOp.eval]
      try rfl
    · intro i _ hi
      have : u.getWord32 (limbA i) = s.getWord32 (limbA i) := by unfold MachineState.getWord32; rw [hm0]
      rw [this]; exact hlimbs i hi
  obtain ⟨w, hstL, hwpc, hwords, hw11, _, hrL, hmL⟩ :=
    ma_loop hcode D hD ls hlen hok 37 0 c [] u (by rfl) (by decide) hc hupc hinv
  have hret := Steps.of_ret hcode 9 rfl w (by rw [hwpc]; try rfl)
  have hregs : RegsPreserved mulAddLimbsClob s w := hr0.trans hrL (by decide) (fun _ h => h)
  refine ⟨_, Steps.of_eq ((hst0.trans hstL).trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro i hi
    have : (w.setPC (w.getReg .x1 &&& ~~~1#64)).getWord32 (limbA i) = w.getWord32 (limbA i) := by
      unfold MachineState.getWord32; rw [MachineState.getMem_setPC]
    rw [this, hwords i hi]; simp
  · rw [MachineState.getReg_setPC, hw11]; simp
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro wa hwa; rw [MachineState.getMem_setPC, hmL wa hwa, hm0]

/-! ### 4. `get_bits` (`13` insns, verify): `a2 ← SIG bits [a0, a0 + a1)` -/

set_option maxRecDepth 100000 in
private def gbBlk0 : List (BitVec 32) := (getBitsCode.drop 0).take 12
set_option maxRecDepth 100000 in
shrincs_block gbSym0 := symRun {} gbBlk0 0x1000#64 20
set_option maxRecDepth 100000 in
private theorem gbIndep0 : allPcIndep gbBlk0 = true := rfl

/-- Registers clobbered by `get_bits` (`t0..t4`, `a2`; `t3` is no longer written). -/
def getBitsClob : List Reg := [.x5, .x6, .x7, .x12, .x28, .x29]
set_option maxRecDepth 100000 in
private theorem gbPres0 : regFilePreserved getBitsClob gbSym0.res.st.regs = true := rfl
set_option maxRecDepth 100000 in
private theorem gbMem0 : gbSym0.res.st.mem = [] := rfl

private theorem xor63_toNat (r : Nat) (h : r < 64) : (BitVec.ofNat 64 r ^^^ 63#64).toNat = 63 - r := by
  interval_cases r <;> rfl

/-- `xori t4, a0, 63` as a shift amount: `(pos ^ 63) mod 64 = 63 - pos mod 64`. -/
private theorem xor63_mod (pos : Nat) (hpos : pos < 2 ^ 64) :
    (BitVec.ofNat 64 pos ^^^ 63#64).toNat % 64 = 63 - pos % 64 := by
  have hr : pos % 64 < 64 := Nat.mod_lt _ (by decide)
  have h := xor63_toNat (pos % 64) hr
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega)] at h
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hpos]
  rw [show (63#64 : Word).toNat = 63 from rfl] at h ⊢
  rw [← h]; exact Nat.xor_mod_two_pow (n := 6)

private theorem and63 (pos : Nat) (hpos : pos < 2 ^ 64) : BitVec.ofNat 64 pos &&& 63#64 = BitVec.ofNat 64 (pos % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hpos, BitVec.toNat_ofNat (w := 64) (x := pos % 64),
    Nat.mod_eq_of_lt (show pos % 64 < 2 ^ 64 by omega)]
  have := Nat.and_two_pow_sub_one_eq_mod pos 6; simpa using this

/-- `neg t4, a1` as a shift amount: `(-n) mod 64 = 64 - n` for `1 ≤ n ≤ 64`. -/
private theorem neg_mod64 (n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64) :
    (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
  omega

private theorem shl_shl_toNat (B : Word) (r : Nat) (hr : r < 64) :
    ((B <<< 1) <<< (63 - r)).toNat = (B.toNat % 2 ^ r) * 2 ^ (64 - r) := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_assoc, ← pow_succ', show 63 - r + 1 = 64 - r by omega]
  have h64 : (2 : Nat) ^ 64 = 2 ^ r * 2 ^ (64 - r) := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right]

private theorem window_nat (A B r n : Nat) (hA : A < 2 ^ 64) (hr : r < 64) (hn : n ≤ 64) :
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

/-- The two signature dwords read by `get_bits` for bit position `pos` (`80 + 8 ⌊pos/64⌋`, `+ 8`). -/
def sigDwA (s : MachineState) (pos : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (80 + 8 * (pos / 64)))).toNat
def sigDwB (s : MachineState) (pos : Nat) : Nat := (s.getMem (BitVec.ofNat 64 (88 + 8 * (pos / 64)))).toNat

set_option maxRecDepth 100000 in
/-- **`get_bits` spec**: `a2 ← ((A + 2^64·B) >> (pos mod 64)) mod 2^n` for the two aligned signature dwords
    `A, B` covering bit `pos` (`1 ≤ n ≤ 64`). `13` steps, no memory writes. -/
theorem getBits_spec {image : Image} {base : Word} (hcode : CodeAt image base getBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n) :
    ∃ t : MachineState, Steps image s 13 13 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x12 = BitVec.ofNat 64 (((sigDwA s pos + 2 ^ 64 * sigDwB s pos) / 2 ^ (pos % 64)) % 2 ^ n) ∧
      RegsPreserved getBitsClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image base gbBlk0 := by
    have := CodeAt.sub hcode 0 12 (by decide); simpa [gbBlk0] using this
  have haddr : ∀ k, k < 128 → (BitVec.ofNat 64 pos >>> 6) <<< 3 + BitVec.ofNat 64 k =
      BitVec.ofNat 64 (k + 8 * (pos / 64)) := by
    intro k hk
    rw [bv_ofNat_shr (by omega), bv_ofNat_shl, bv_ofNat_add]; congr 1; omega
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have h1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hobl : gbSym0.res.obligs s := by
    simp only [Result.obligs, gbSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h6, h3]
    rw [show (88#64 : Word) = BitVec.ofNat 64 88 from rfl, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl,
      haddr 88 (by decide), haddr 80 (by decide)]
    exact ⟨accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hst := symRun_reloc gbSym0 gbIndep0 hsub s hpc hobl
  set u := gbSym0.res.st.toState s (gbSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu, SymState.toState_pc, gbSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 12))
  have hret := Steps.of_ret hcode 12 rfl u hupc
  have hregs : RegsPreserved getBitsClob s u := SymState.regsPreserved gbPres0 s _
  set A := s.getMem (BitVec.ofNat 64 (80 + 8 * (pos / 64))) with hA
  set B := s.getMem (BitVec.ofNat 64 (88 + 8 * (pos / 64))) with hB
  set r := pos % 64 with hr
  have hr64 : r < 64 := Nat.mod_lt _ (by decide)
  have hW : (A >>> r ||| ((B <<< 1) <<< (63 - r))).toNat = A.toNat / 2 ^ r + (B.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    rw [BitVec.toNat_or, shl_shl_toNat B r hr64, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hlt : A.toNat / 2 ^ r < 2 ^ (64 - r) := by
      have := A.isLt
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by omega))
    have := nat_lor_eq_add_of_shift (b := B.toNat % 2 ^ r) hlt
    rwa [Nat.shiftLeft_eq] at this
  have hu12 : u.getReg .x12 = ((A >>> r ||| ((B <<< 1) <<< (63 - r))) <<< (64 - n)) >>> (64 - n) := by
    simp only [hu, SymState.toState_getReg, gbSym0.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, h6, h3, h1]
    rw [show (88#64 : Word) = BitVec.ofNat 64 88 from rfl, show (80#64 : Word) = BitVec.ofNat 64 80 from rfl,
      haddr 88 (by decide), haddr 80 (by decide), xor63_mod pos (by omega), neg_mod64 n hn1 hn,
      bv_ofNat_toNat_of_lt (n := pos) (by omega)]
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC, hu12]
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by omega), hW, show 64 - (64 - n) = n by omega, bv_ofNat_toNat_of_lt
      (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by decide) hn))]
    exact window_nat _ _ _ _ A.isLt hr64 hn
  · intro r' hr'; rw [MachineState.getReg_setPC]; exact hregs r' hr'
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil gbMem0 s _ a

/-! ### 5. `put_bits` (`18` insns, sign): `WBUF bits [a0, a0 + a1) |= a2 mod 2^a1` -/

set_option maxRecDepth 100000 in
private def pbBlk0 : List (BitVec 32) := (putBitsCode.drop 0).take 17
set_option maxRecDepth 100000 in
shrincs_block pbSym0 := symRun {} pbBlk0 0x1000#64 25
set_option maxRecDepth 100000 in
private theorem pbIndep0 : allPcIndep pbBlk0 = true := rfl

/-- Registers clobbered by `put_bits` (`t0..t4`, `a2`; `t3` is no longer written but stays in the list). -/
def putBitsClob : List Reg := [.x5, .x6, .x7, .x12, .x28, .x29]
set_option maxRecDepth 100000 in
private theorem pbPres0 : regFilePreserved putBitsClob pbSym0.res.st.regs = true := rfl

/-- Dword `k` of the sign wire buffer `WBUF = 0x5000`. -/
def wbufW (k : Nat) : Word := BitVec.ofNat 64 (0x5000 + 8 * k)

/-- Bit `b` of the `WBUF` bit stream (little-endian: dword `⌊b/64⌋`, bit `b mod 64`). -/
def WbufBit (s : MachineState) (b : Nat) : Bool := (s.getMem (wbufW (b / 64))).getLsbD (b % 64)

theorem wbufW_toNat {k : Nat} (hk : k < 2 ^ 40) : (wbufW k).toNat = 0x5000 + 8 * k := by
  unfold wbufW; rw [BitVec.toNat_ofNat]; omega

theorem wbufW_inj {j k : Nat} (hj : j < 2 ^ 40) (hk : k < 2 ^ 40) (h : wbufW j = wbufW k) : j = k := by
  have := congrArg BitVec.toNat h; rw [wbufW_toNat hj, wbufW_toNat hk] at this; omega

private theorem v_mask_getLsbD (v : Word) (n j : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 64) :
    ((v <<< (64 - n)) >>> (64 - n)).getLsbD j = (decide (j < n) && v.getLsbD j) := by
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases hj : j < n
  · simp only [hj, decide_true, Bool.true_and]
    rw [show 64 - n + j - (64 - n) = j by omega]
    simp [show 64 - n + j < 64 by omega]
  · simp only [hj, decide_false, Bool.false_and]
    by_cases hj2 : 64 - n + j < 64
    · omega
    · simp [hj2]

/-- `xori t4, a0, 63` as a shift amount: `(pos ^ 63) mod 64 = 63 - pos mod 64` (self-contained copy for `put_bits`). -/
private theorem pb_xor63_mod (pos : Nat) (hpos : pos < 2 ^ 64) :
    (BitVec.ofNat 64 pos ^^^ 63#64).toNat % 64 = 63 - pos % 64 := by
  have hr : pos % 64 < 64 := Nat.mod_lt _ (by decide)
  have h : (BitVec.ofNat 64 (pos % 64) ^^^ 63#64).toNat = 63 - pos % 64 := by
    generalize pos % 64 = r at hr ⊢
    interval_cases r <;> rfl
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega)] at h
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hpos]
  rw [show (63#64 : Word).toNat = 63 from rfl] at h ⊢
  rw [← h]; exact Nat.xor_mod_two_pow (n := 6)

set_option maxRecDepth 100000 in
/-- **`put_bits` spec**: ORs `a2 mod 2^n` into the `WBUF` bit stream at bit `pos` (`1 ≤ n ≤ 64`), touching only
    the two dwords `wbufW (pos/64)`, `wbufW (pos/64 + 1)`. `18` steps. -/
theorem putBits_spec {image : Image} {base : Word} (hcode : CodeAt image base putBitsCode)
    (s : MachineState) (hpc : s.pc = base) (pos n : Nat) (v : Word)
    (hpos : pos < 2 ^ 20) (hn1 : 1 ≤ n) (hn : n ≤ 64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 pos) (ha1 : s.getReg .x11 = BitVec.ofNat 64 n)
    (ha2 : s.getReg .x12 = v) :
    ∃ t : MachineState, Steps image s 18 18 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ b, b < 2 ^ 20 → WbufBit t b =
        (WbufBit s b || (decide (pos ≤ b) && decide (b < pos + n) && v.getLsbD (b - pos)))) ∧
      (∀ a : Word, (a.toNat < 0x5000 + 8 * (pos / 64) ∨ 0x5000 + 8 * (pos / 64) + 16 ≤ a.toNat) →
        t.getMem a = s.getMem a) ∧
      RegsPreserved putBitsClob s t := by
  have hsub : CodeAt image base pbBlk0 := by
    have := CodeAt.sub hcode 0 17 (by decide); simpa [pbBlk0] using this
  have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have h1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hA0 : (BitVec.ofNat 64 pos >>> 6) <<< 3 + 20480#64 = wbufW (pos / 64) := by
    rw [show (20480#64 : Word) = BitVec.ofNat 64 20480 from rfl, bv_ofNat_shr (by omega), bv_ofNat_shl,
      bv_ofNat_add]
    unfold wbufW; congr 1; omega
  have hA8 : (BitVec.ofNat 64 pos >>> 6) <<< 3 + 20488#64 = wbufW (pos / 64 + 1) := by
    rw [show (20488#64 : Word) = BitVec.ofNat 64 20488 from rfl, bv_ofNat_shr (by omega), bv_ofNat_shl,
      bv_ofNat_add]
    unfold wbufW; congr 1; omega
  have hk0 := wbufW_toNat (k := pos / 64) (by omega)
  have hk1 := wbufW_toNat (k := pos / 64 + 1) (by omega)
  have hobl : pbSym0.res.obligs s := by
    simp only [Result.obligs, pbSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ha0, h6, h3]
    rw [hA0, hA8]
    exact ⟨accessValid_of_nat _ 8 (by rw [hk1]; unfold MEMORY_BYTES; omega) (by rw [hk1]; omega),
      accessValid_of_nat _ 8 (by rw [hk0]; unfold MEMORY_BYTES; omega) (by rw [hk0]; omega)⟩
  have hst := symRun_reloc pbSym0 pbIndep0 hsub s hpc hobl
  set u := pbSym0.res.st.toState s (pbSym0.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, pbSym0.res, E.eval]; exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 17))
  have hret := Steps.of_ret hcode 17 rfl u hupc
  have hregs : RegsPreserved putBitsClob s u := SymState.regsPreserved pbPres0 s _
  have hsh' : (0#64 - BitVec.ofNat 64 n).toNat % 64 = 64 - n := by
    rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (n := n) (by omega)]
    simp only [BitVec.toNat_ofNat]; omega
  have hsh : ((0 : Word) - BitVec.ofNat 64 n).toNat % 64 = 64 - n := hsh'
  have hr : (BitVec.ofNat 64 pos).toNat % 64 = pos % 64 := by rw [bv_ofNat_toNat_of_lt (by omega)]
  have hx : (BitVec.ofNat 64 pos ^^^ 63#64).toNat % 64 = 63 - pos % 64 := pb_xor63_mod pos (by omega)
  set v' := (v <<< (64 - n)) >>> (64 - n) with hv'
  have hmem : ∀ a, u.getMem a =
      if a = wbufW (pos / 64 + 1) then s.getMem (wbufW (pos / 64 + 1)) ||| ((v' >>> 1) >>> (63 - pos % 64)) else
      if a = wbufW (pos / 64) then s.getMem (wbufW (pos / 64)) ||| (v' <<< (pos % 64)) else s.getMem a := by
    intro a
    rw [hu, SymState.toState_getMem]
    simp only [pbSym0.res, memEval, Addr.eval, E.eval, BinOp.eval, ha0, ha1, ha2, h6, h3, h1, hsh, hsh',
      hr, hx]
    rw [hA0, hA8]
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · intro b hb
    unfold WbufBit
    rw [MachineState.getMem_setPC, hmem]
    by_cases hb1 : b / 64 = pos / 64 + 1
    · rw [hb1, if_pos rfl, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
        v_mask_getLsbD v n _ hn1 hn]
      congr 1
      have e1 : b - pos = 1 + (63 - pos % 64 + b % 64) := by omega
      rw [e1]
      by_cases hlt : 1 + (63 - pos % 64 + b % 64) < n
      · simp [hlt, show pos ≤ b by omega, show b < pos + n by omega]
      · simp [hlt, show ¬ b < pos + n by omega]
    · by_cases hb0 : b / 64 = pos / 64
      · rw [if_neg (fun h => hb1 (wbufW_inj (by omega) (by omega) h)), hb0, if_pos rfl, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft]
        congr 1
        by_cases hge : pos % 64 ≤ b % 64
        · rw [v_mask_getLsbD v n _ hn1 hn, show b % 64 - pos % 64 = b - pos by omega]
          have hiff : (b - pos < n) = (b < pos + n) := propext (by omega)
          simp [hiff, show b % 64 < 64 by omega, show ¬ b % 64 < pos % 64 by omega, show pos ≤ b by omega]
        · simp [show b % 64 < pos % 64 by omega, show ¬ pos ≤ b by omega]
      · rw [if_neg (fun h => hb1 (wbufW_inj (by omega) (by omega) h)),
          if_neg (fun h => hb0 (wbufW_inj (by omega) (by omega) h))]
        by_cases h1 : pos ≤ b
        · simp [h1, show ¬ b < pos + n by omega]
        · simp [h1]
  · intro a ha
    rw [MachineState.getMem_setPC, hmem,
      if_neg (fun h => by rw [h, hk1] at ha; omega), if_neg (fun h => by rw [h, hk0] at ha; omega)]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr

end ShrincsGolfCandidate.Bgs4.Machine.SigMem
