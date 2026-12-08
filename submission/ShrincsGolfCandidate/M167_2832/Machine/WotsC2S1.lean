import ShrincsGolfCandidate.M167_2832.Machine.VfCumAProof
import ShrincsGolfCandidate.M167_2832.Machine.MemPreds

/-!
# `M167_2832` W19 Shared `C = 2` Step-1 Index Helper (`WotsC2S1.lean`)

Proves `wots_s1_idxs_spec` for `CODE_wots_s1_idxs` (26 instructions, shared verbatim between
`verifyImage` at `0x2c7c` and `signImage` at `0x3884`):
- Scans `ADDR_WOTS_DIGS[0..htL ly - 1]` for digits equal to `htW ly - 2`.
- Stores `(step1Idx0 ly digs, step1Idx1 ly digs)` at `176(s11) = 0x1310` and `184(s11) = 0x1318`.
- Clobbers ONLY `[.x5, .x6, .x7, .x28, .x29]` and writes ONLY `[(0x1310, 0x1320)]`.
- Sharp bounds: `st ≤ 10 * htL ly + 12 ≤ 232`, `cyc ≤ 11 * htL ly + 14 ≤ 256`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.WotsC2S1

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

def wotsS1Clob : List Reg := [.x5, .x6, .x7, .x28, .x29]

private def s1Init     : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 0  3
private def s1Load     : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 3  3
private def s1BneBad   : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 6  1
private def s1BgeB0    : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 7  1
private def s1SetB0    : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 8  2
private def s1SetB1    : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 10 1
private def s1Next     : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 11 2
private def s1PostB0   : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 13 1
private def s1NoBad    : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 14 3
private def s1PostB1   : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 17 1
private def s1PostEq0  : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 18 1
private def s1B0Zero   : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 19 2
private def s1B0Nz     : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 21 2
private def s1Store    : List (BitVec 32) := sliceCode CODE_wots_s1_idxs 23 2

shrincs_block s1SymInit    := symRun {} s1Init    0x1000#64 4
shrincs_block s1SymLoad    := symRun {} s1Load    0x1000#64 4
shrincs_block s1SymBneBad  := symRun {} s1BneBad  0x1000#64 2
shrincs_block s1SymBgeB0   := symRun {} s1BgeB0   0x1000#64 2
shrincs_block s1SymSetB0   := symRun {} s1SetB0   0x1000#64 4
shrincs_block s1SymSetB1   := symRun {} s1SetB1   0x1000#64 2
shrincs_block s1SymNext    := symRun {} s1Next    0x1000#64 4
shrincs_block s1SymPostB0  := symRun {} s1PostB0  0x1000#64 2
shrincs_block s1SymNoBad   := symRun {} s1NoBad   0x1000#64 4
shrincs_block s1SymPostB1  := symRun {} s1PostB1  0x1000#64 2
shrincs_block s1SymPostEq0 := symRun {} s1PostEq0 0x1000#64 2
shrincs_block s1SymB0Zero  := symRun {} s1B0Zero  0x1000#64 4
shrincs_block s1SymB0Nz    := symRun {} s1B0Nz    0x1000#64 4
shrincs_block s1SymStore   := symRun {} s1Store   0x1000#64 4

private theorem s1IndepInit    : allPcIndep s1Init    = true := rfl
private theorem s1IndepLoad    : allPcIndep s1Load    = true := rfl
private theorem s1IndepBneBad  : allPcIndep s1BneBad  = true := rfl
private theorem s1IndepBgeB0   : allPcIndep s1BgeB0   = true := rfl
private theorem s1IndepSetB0   : allPcIndep s1SetB0   = true := rfl
private theorem s1IndepSetB1   : allPcIndep s1SetB1   = true := rfl
private theorem s1IndepNext    : allPcIndep s1Next    = true := rfl
private theorem s1IndepPostB0  : allPcIndep s1PostB0  = true := rfl
private theorem s1IndepNoBad   : allPcIndep s1NoBad   = true := rfl
private theorem s1IndepPostB1  : allPcIndep s1PostB1  = true := rfl
private theorem s1IndepPostEq0 : allPcIndep s1PostEq0 = true := rfl
private theorem s1IndepB0Zero  : allPcIndep s1B0Zero  = true := rfl
private theorem s1IndepB0Nz    : allPcIndep s1B0Nz    = true := rfl
private theorem s1IndepStore   : allPcIndep s1Store   = true := rfl

private theorem s1MemInit    : s1SymInit.res.st.mem    = [] := rfl
private theorem s1MemLoad    : s1SymLoad.res.st.mem    = [] := rfl
private theorem s1MemBneBad  : s1SymBneBad.res.st.mem  = [] := rfl
private theorem s1MemBgeB0   : s1SymBgeB0.res.st.mem   = [] := rfl
private theorem s1MemSetB0   : s1SymSetB0.res.st.mem   = [] := rfl
private theorem s1MemSetB1   : s1SymSetB1.res.st.mem   = [] := rfl
private theorem s1MemNext    : s1SymNext.res.st.mem    = [] := rfl
private theorem s1MemPostB0  : s1SymPostB0.res.st.mem  = [] := rfl
private theorem s1MemNoBad   : s1SymNoBad.res.st.mem   = [] := rfl
private theorem s1MemPostB1  : s1SymPostB1.res.st.mem  = [] := rfl
private theorem s1MemPostEq0 : s1SymPostEq0.res.st.mem = [] := rfl
private theorem s1MemB0Zero  : s1SymB0Zero.res.st.mem  = [] := rfl
private theorem s1MemB0Nz    : s1SymB0Nz.res.st.mem    = [] := rfl

private def badPref (ly : Nat) (digs : WotsDigits) (n : Nat) : List Nat :=
  (List.range n).filter (fun i => wotsNat digs i == htW ly - 2)

private theorem badPref_zero (ly : Nat) (digs : WotsDigits) : badPref ly digs 0 = [] := rfl

private theorem badPref_succ (ly : Nat) (digs : WotsDigits) (i : Nat) :
    badPref ly digs (i + 1) =
      badPref ly digs i ++ if wotsNat digs i = htW ly - 2 then [i] else [] := by
  unfold badPref
  rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : wotsNat digs i = htW ly - 2 <;> simp [h]

private theorem badPref_full (ly : Nat) (digs : WotsDigits) :
    badPref ly digs (htL ly) = step1BadList ly digs := rfl

private theorem badPref_len_le {ly : Nat} {digs : WotsDigits} (hv : wotsValidX ly digs)
    (i : Nat) (hi : i ≤ htL ly) : (badPref ly digs i).length ≤ 2 := by
  have hfull : (badPref ly digs (htL ly)).length ≤ 2 := by
    rw [badPref_full, step1BadList_length]; exact hv.2
  have hmono : ∀ a b, a ≤ b → (badPref ly digs a).length ≤ (badPref ly digs b).length := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [badPref_succ ly digs m, List.length_append]
      exact le_trans ih (Nat.le_add_right _ _)
  exact le_trans (hmono i (htL ly) hi) hfull

private theorem badPref_lt {ly : Nat} {digs : WotsDigits} {n x : Nat}
    (hx : x ∈ badPref ly digs n) : x < n :=
  List.mem_range.mp (List.mem_filter.mp hx).1

private def b0Reg : List Nat → Word
  | a :: _ => BitVec.ofNat 64 a
  | []     => 0xffffffffffffffff#64

private def b1Reg : List Nat → Word
  | _ :: b :: _ => BitVec.ofNat 64 b
  | _           => 0xffffffffffffffff#64

private theorem neg1_slt_zero : BitVec.slt (0xffffffffffffffff#64 : Word) 0#64 = true := by decide

private theorem ofNat_slt_zero {a : Nat} (ha : a < 22) :
    BitVec.slt (BitVec.ofNat 64 a) 0#64 = false := by
  interval_cases a <;> decide

private theorem digs_addr_valid (i : Nat) (hi : i < 22) :
    accessValid (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)) 8 = true := by
  have hto : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : 8 * i < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega : 4704 + 8 * i < 2 ^ 64)
  exact accessValid_of_nat _ 8 (by rw [hto]; unfold MEMORY_BYTES; omega) (by rw [hto]; omega)

private theorem shl3_ofNat (i : Nat) (hi : i < 22) :
    BitVec.ofNat 64 i <<< ((3#64 : Word).toNat % 64) = BitVec.ofNat 64 (8 * i) := by
  interval_cases i <;> decide

private theorem s1_loop_iter {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_s1_idxs)
    {ly : Nat} {digs : WotsDigits} (hv : wotsValidX ly digs)
    (i : Nat) (hi : i < htL ly) (s : MachineState)
    (hdigs : WotsDigsInMem s digs (htL ly))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 3))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hx6 : s.getReg .x6 = b0Reg (badPref ly digs i))
    (hx7 : s.getReg .x7 = b1Reg (badPref ly digs i))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (htL ly))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2))
    (hx27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ st cyc : Nat, ∃ t : MachineState,
      st ≤ 10 ∧ cyc ≤ 11 ∧
      Steps image s st cyc t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < htL ly then 3 else 13)) ∧
      t.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
      t.getReg .x6 = b0Reg (badPref ly digs (i + 1)) ∧
      t.getReg .x7 = b1Reg (badPref ly digs (i + 1)) ∧
      RegsPreserved wotsS1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hL22 := htL_le_22 ly
  have hi22 : i < 22 := by omega
  have hW128 := htW_le_128 ly
  -- Helper for executing `[11..12]` (`s1Next`) from any state `u` at `[11]`
  have doNext : ∀ (u : MachineState),
      u.pc = base + BitVec.ofNat 64 (4 * 11) →
      u.getReg .x5 = BitVec.ofNat 64 i →
      u.getReg .x6 = b0Reg (badPref ly digs (i + 1)) →
      u.getReg .x7 = b1Reg (badPref ly digs (i + 1)) →
      u.getReg .x8 = BitVec.ofNat 64 (htL ly) →
      RegsPreserved wotsS1Clob s u →
      (∀ a, u.getMem a = s.getMem a) →
      ∃ t : MachineState, Steps image u 2 2 t ∧
        t.pc = base + BitVec.ofNat 64 (4 * (if i + 1 < htL ly then 3 else 13)) ∧
        t.getReg .x5 = BitVec.ofNat 64 (i + 1) ∧
        t.getReg .x6 = b0Reg (badPref ly digs (i + 1)) ∧
        t.getReg .x7 = b1Reg (badPref ly digs (i + 1)) ∧
        RegsPreserved wotsS1Clob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
    intro u hupc hu5 hu6 hu7 hu8 hregU hmemU
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) s1Next := by
      simpa [s1Next] using CodeAt.sub hcode 11 2 (by decide)
    have hstN := symRun_reloc s1SymNext s1IndepNext hsubN u hupc
      (by simp [Result.obligs, s1SymNext.res, Oblig.all])
    set t := s1SymNext.res.st.toState u _ with ht
    have hregN : RegsPreserved [.x5] u t := SymState.regsPreserved (by decide) u _
    have hult : BitVec.ult (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 (htL ly)) = decide (i + 1 < htL ly) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
        BitVec.ult_eq_decide, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    refine ⟨t, Steps.of_eq hstN (by simp [s1SymNext.res]) (by simp [s1SymNext.res]),
      by simp only [ht, SymState.toState_pc, s1SymNext.res, E.eval, BinOp.eval, CmpOp.eval, hu5, hu8, hult]
         by_cases hlt : i + 1 < htL ly
         · simp only [hlt, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
         · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl,
      by simp only [ht, SymState.toState_getReg, s1SymNext.res, RegFile.get, E.eval, BinOp.eval, hu5,
           show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add],
      by rw [hregN .x6 (by decide), hu6],
      by rw [hregN .x7 (by decide), hu7],
      hregU.trans (hregN.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => by rw [SymState.memEq_of_nil s1MemNext, hmemU]⟩
  -- `[3..5]` load `digs[i]` into `x29`
  have hsh := shl3_ofNat i hi22
  have hsubL : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) s1Load := by
    simpa [s1Load] using CodeAt.sub hcode 3 3 (by decide)
  have hstL := symRun_reloc s1SymLoad s1IndepLoad hsubL s hpc (by
    simp only [Result.obligs, s1SymLoad.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, BinOp.eval,
      hx5, hx27, hsh]
    simpa only [BitVec.add_zero] using digs_addr_valid i hi22)
  set u1 := s1SymLoad.res.st.toState s _ with hu1
  have hreg1 : RegsPreserved [.x28, .x29] s u1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil s1MemLoad s _
  have hu1_pc : u1.pc = base + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu1, SymState.toState_pc, s1SymLoad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu1_x29 : u1.getReg .x29 = BitVec.ofNat 64 (wotsNat digs i) := by
    simp only [hu1, SymState.toState_getReg, s1SymLoad.res, RegFile.get, E.eval, Addr.eval, BinOp.eval,
      hx5, hx27, hsh]
    exact hdigs i hi
  -- `[6]` bne x29, x22 -> [11]
  have hsubBne : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) s1BneBad := by
    simpa [s1BneBad] using CodeAt.sub hcode 6 1 (by decide)
  have hstBne := symRun_reloc s1SymBneBad s1IndepBneBad hsubBne u1 hu1_pc
    (by simp [Result.obligs, s1SymBneBad.res, Oblig.all])
  set u2 := s1SymBneBad.res.st.toState u1 _ with hu2
  have hu2_regs : ∀ r, u2.getReg r = u1.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) u1 _ r (by simp)
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil s1MemBneBad, hmem1]
  have hdValLt : wotsNat digs i < 2 ^ 64 := by
    simp only [wotsNat, hi22, ↓reduceDIte]; exact lt_trans (digs ⟨i, hi22⟩).isLt (by decide)
  by_cases hbad : wotsNat digs i = htW ly - 2
  · -- Digit `i` IS bad (`= htW ly - 2`): branch `[6]` NOT taken -> `[7]`
    have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 7) := by
      simp only [hu2, SymState.toState_pc, s1SymBneBad.res, E.eval, CmpOp.eval, hu1_x29,
        hreg1 .x22 (by decide), hx22, hbad, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubBge : CodeAt image (base + BitVec.ofNat 64 (4 * 7)) s1BgeB0 := by
      simpa [s1BgeB0] using CodeAt.sub hcode 7 1 (by decide)
    have hstBge := symRun_reloc s1SymBgeB0 s1IndepBgeB0 hsubBge u2 hu2_pc
      (by simp [Result.obligs, s1SymBgeB0.res, Oblig.all])
    set u3 := s1SymBgeB0.res.st.toState u2 _ with hu3
    have hu3_regs : ∀ r, u3.getReg r = u1.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) u2 _ r (by simp)).trans (hu2_regs r)
    have hu3_mem : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil s1MemBgeB0, hu2_mem]
    have hsucc : badPref ly digs (i + 1) = badPref ly digs i ++ [i] := by
      rw [badPref_succ ly digs i, if_pos hbad]
    have hlenNext := badPref_len_le hv (i + 1) (by omega)
    rw [hsucc, List.length_append, List.length_singleton] at hlenNext
    cases hpref : badPref ly digs i with
    | nil =>
      have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 8) := by
        simp only [hu3, SymState.toState_pc, s1SymBgeB0.res, E.eval, CmpOp.eval, hu2_regs,
          hreg1 .x6 (by decide), hx6, hpref, b0Reg, neg1_slt_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubS0 : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) s1SetB0 := by
        simpa [s1SetB0] using CodeAt.sub hcode 8 2 (by decide)
      have hstS0 := symRun_reloc s1SymSetB0 s1IndepSetB0 hsubS0 u3 hu3_pc
        (by simp [Result.obligs, s1SymSetB0.res, Oblig.all])
      set u4 := s1SymSetB0.res.st.toState u3 _ with hu4
      have hreg4 : RegsPreserved [.x6] u3 u4 := SymState.regsPreserved (by decide) u3 _
      have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil s1MemSetB0, hu3_mem]
      obtain ⟨t, hstN, htpc, ht5, ht6, ht7, hregT, hmemT⟩ := doNext u4
        (by simp only [hu4, SymState.toState_pc, s1SymSetB0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg4 .x5 (by decide), hu3_regs, hreg1 .x5 (by decide), hx5])
        (by simp only [hu4, SymState.toState_getReg, s1SymSetB0.res, RegFile.get, E.eval, BinOp.eval,
              hu3_regs, hreg1 .x5 (by decide), hx5, BitVec.add_zero, hsucc, hpref, List.nil_append, b0Reg])
        (by rw [hreg4 .x7 (by decide), hu3_regs, hreg1 .x7 (by decide), hx7, hsucc, hpref]; rfl)
        (by rw [hreg4 .x8 (by decide), hu3_regs, hreg1 .x8 (by decide), hx8])
        (fun r hr => (hreg4 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide))).trans ((hu3_regs r).trans (hreg1 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide)))))
        hmem4
      exact ⟨_, _, t,
        by dsimp only [s1SymLoad.res, s1SymBneBad.res, s1SymBgeB0.res, s1SymSetB0.res]; omega,
        by dsimp only [s1SymLoad.res, s1SymBneBad.res, s1SymBgeB0.res, s1SymSetB0.res]; omega,
        hstL.trans (hstBne.trans (hstBge.trans (hstS0.trans hstN))),
        htpc, ht5, ht6, ht7, hregT, hmemT⟩
    | cons a rest =>
      have hrestNil : rest = [] := by
        rw [hpref, List.length_cons] at hlenNext
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrestNil
      have haLt : a < 22 := by
        have := badPref_lt (x := a) (by rw [hpref]; simp); omega
      have hu3_pc : u3.pc = base + BitVec.ofNat 64 (4 * 10) := by
        simp only [hu3, SymState.toState_pc, s1SymBgeB0.res, E.eval, CmpOp.eval, hu2_regs,
          hreg1 .x6 (by decide), hx6, hpref, b0Reg, ofNat_slt_zero haLt, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 10)) s1SetB1 := by
        simpa [s1SetB1] using CodeAt.sub hcode 10 1 (by decide)
      have hstS1 := symRun_reloc s1SymSetB1 s1IndepSetB1 hsubS1 u3 hu3_pc
        (by simp [Result.obligs, s1SymSetB1.res, Oblig.all])
      set u4 := s1SymSetB1.res.st.toState u3 _ with hu4
      have hreg4 : RegsPreserved [.x7] u3 u4 := SymState.regsPreserved (by decide) u3 _
      have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil s1MemSetB1, hu3_mem]
      obtain ⟨t, hstN, htpc, ht5, ht6, ht7, hregT, hmemT⟩ := doNext u4
        (by simp only [hu4, SymState.toState_pc, s1SymSetB1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
        (by rw [hreg4 .x5 (by decide), hu3_regs, hreg1 .x5 (by decide), hx5])
        (by rw [hreg4 .x6 (by decide), hu3_regs, hreg1 .x6 (by decide), hx6, hsucc, hpref]; rfl)
        (by simp only [hu4, SymState.toState_getReg, s1SymSetB1.res, RegFile.get, E.eval, BinOp.eval,
              hu3_regs, hreg1 .x5 (by decide), hx5, BitVec.add_zero, hsucc, hpref, List.cons_append,
              List.nil_append, b1Reg])
        (by rw [hreg4 .x8 (by decide), hu3_regs, hreg1 .x8 (by decide), hx8])
        (fun r hr => (hreg4 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide))).trans ((hu3_regs r).trans (hreg1 r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide)))))
        hmem4
      exact ⟨_, _, t,
        by dsimp only [s1SymLoad.res, s1SymBneBad.res, s1SymBgeB0.res, s1SymSetB1.res]; omega,
        by dsimp only [s1SymLoad.res, s1SymBneBad.res, s1SymBgeB0.res, s1SymSetB1.res]; omega,
        hstL.trans (hstBne.trans (hstBge.trans (hstS1.trans hstN))),
        htpc, ht5, ht6, ht7, hregT, hmemT⟩
  · -- Digit `i` is NOT bad: branch `[6]` taken -> `[11]`
    have hneBv : BitVec.ofNat 64 (wotsNat digs i) != BitVec.ofNat 64 (htW ly - 2) := by
      rw [bne_iff_ne]; intro heq
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt hdValLt, bv_ofNat_toNat_of_lt (by omega)] at this
      exact hbad this
    have hu2_pc : u2.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [hu2, SymState.toState_pc, s1SymBneBad.res, E.eval, CmpOp.eval, hu1_x29,
        hreg1 .x22 (by decide), hx22, hneBv, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsucc : badPref ly digs (i + 1) = badPref ly digs i := by
      rw [badPref_succ ly digs i, if_neg hbad, List.append_nil]
    obtain ⟨t, hstN, htpc, ht5, ht6, ht7, hregT, hmemT⟩ := doNext u2 hu2_pc
      (by rw [hu2_regs, hreg1 .x5 (by decide), hx5])
      (by rw [hu2_regs, hreg1 .x6 (by decide), hx6, hsucc])
      (by rw [hu2_regs, hreg1 .x7 (by decide), hx7, hsucc])
      (by rw [hu2_regs, hreg1 .x8 (by decide), hx8])
      ((hreg1.mono (by decide)).trans (fun r _ => hu2_regs r) (fun _ h => h) (fun _ h => h))
      hu2_mem
    exact ⟨_, _, t,
      by dsimp only [s1SymLoad.res, s1SymBneBad.res]; omega,
      by dsimp only [s1SymLoad.res, s1SymBneBad.res]; omega,
      hstL.trans (hstBne.trans hstN),
      htpc, ht5, ht6, ht7, hregT, hmemT⟩

private theorem s1_loop_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_s1_idxs)
    {ly : Nat} {digs : WotsDigits} (hv : wotsValidX ly digs) :
    ∀ rem i : Nat, i + (rem + 1) = htL ly →
    ∀ s : MachineState, WotsDigsInMem s digs (htL ly) →
      s.pc = base + BitVec.ofNat 64 (4 * 3) →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = b0Reg (badPref ly digs i) →
      s.getReg .x7 = b1Reg (badPref ly digs i) →
      s.getReg .x8 = BitVec.ofNat 64 (htL ly) →
      s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2) →
      s.getReg .x27 = ADDR_WOTS_DIGS →
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 10 * (rem + 1) ∧ cyc ≤ 11 * (rem + 1) ∧
        Steps image s st cyc t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 13) ∧
        t.getReg .x6 = b0Reg (step1BadList ly digs) ∧
        t.getReg .x7 = b1Reg (step1BadList ly digs) ∧
        RegsPreserved wotsS1Clob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi s hdigs hpc hx5 hx6 hx7 hx8 hx22 hx27
    obtain ⟨st, cyc, t, hstLe, hcycLe, hst, htpc, _, ht6, ht7, hreg, hmem⟩ :=
      s1_loop_iter hcode hv i (by omega) s hdigs hpc hx5 hx6 hx7 hx8 hx22 hx27
    have hlast : ¬ (i + 1 < htL ly) := by omega
    have hfull : i + 1 = htL ly := by omega
    rw [if_neg hlast] at htpc
    rw [hfull, badPref_full] at ht6 ht7
    exact ⟨st, cyc, t, by omega, by omega, hst, htpc, ht6, ht7, hreg, hmem⟩
  | succ rem ih =>
    intro i hi s hdigs hpc hx5 hx6 hx7 hx8 hx22 hx27
    obtain ⟨st1, cyc1, u, hst1Le, hcyc1Le, hst1, hupc, hu5, hu6, hu7, hreg1, hmem1⟩ :=
      s1_loop_iter hcode hv i (by omega) s hdigs hpc hx5 hx6 hx7 hx8 hx22 hx27
    have hcont : i + 1 < htL ly := by omega
    rw [if_pos hcont] at hupc
    obtain ⟨st2, cyc2, t, hst2Le, hcyc2Le, hst2, htpc, ht6, ht7, hreg2, hmem2⟩ :=
      ih (i + 1) (by omega) u (fun c hc => (hmem1 _).trans (hdigs c hc)) hupc hu5 hu6 hu7
        (by rw [hreg1 .x8 (by decide), hx8])
        (by rw [hreg1 .x22 (by decide), hx22])
        (by rw [hreg1 .x27 (by decide), hx27])
    exact ⟨st1 + st2, cyc1 + cyc2, t, by omega, by omega, hst1.trans hst2, htpc, ht6, ht7,
      hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), fun a => (hmem2 a).trans (hmem1 a)⟩

/-- Complete specification of `CODE_wots_s1_idxs` (26 instructions, shared by Verify and Sign). -/
theorem wots_s1_idxs_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_wots_s1_idxs)
    {ly : Nat} {digs : WotsDigits} (hv : wotsValidX ly digs)
    (s : MachineState) (hdigs : WotsDigsInMem s digs (htL ly))
    (hpc : s.pc = base)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (htL ly))
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (htW ly - 2))
    (hx27 : s.getReg .x27 = ADDR_WOTS_DIGS) :
    ∃ st cyc : Nat, ∃ t : MachineState,
      st ≤ 10 * htL ly + 12 ∧ cyc ≤ 11 * htL ly + 14 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) ∧
      t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) ∧
      RegsPreserved wotsS1Clob s t ∧
      MemEqOutside [(0x1310, 0x1320)] s t := by
  have hL2 := htL_ge_2 ly
  have hL22 := htL_le_22 ly
  -- `[0..2]` init `x5=0, x6=-1, x7=-1`
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 0)) s1Init := by
    simpa [s1Init, sliceCode] using CodeAt.sub hcode 0 3 (by decide)
  have hstI := symRun_reloc s1SymInit s1IndepInit hsubI s (by simpa using hpc)
    (by simp [Result.obligs, s1SymInit.res, Oblig.all])
  set s1 := s1SymInit.res.st.toState s _ with hs1
  have hregI : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved (by decide) s _
  have hmemI : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil s1MemInit s _
  -- `[3..12]` loop over `0..htL ly - 1`
  obtain ⟨stL, cycL, s2, hstLLe, hcycLLe, hstL, hs2pc, hs2_6, hs2_7, hregL, hmemL⟩ :=
    s1_loop_spec hcode hv (htL ly - 1) 0 (by omega) s1
      (fun c hc => (hmemI _).trans (hdigs c hc))
      (by simp only [hs1, SymState.toState_pc, s1SymInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hs1, SymState.toState_getReg, s1SymInit.res, RegFile.get, E.eval])
      (by simp only [hs1, SymState.toState_getReg, s1SymInit.res, RegFile.get, E.eval, badPref_zero, b0Reg])
      (by simp only [hs1, SymState.toState_getReg, s1SymInit.res, RegFile.get, E.eval, badPref_zero, b1Reg])
      (by rw [hregI .x8 (by decide), hx8])
      (by rw [hregI .x22 (by decide), hx22])
      (by rw [hregI .x27 (by decide), hx27])
  -- Helper for `[23..25]` (store `x6` at `176(x27)`, `x7` at `184(x27)`, then `ret`)
  have doStore : ∀ (u : MachineState) (stP cycP : Nat),
      stP ≤ 5 → cycP ≤ 5 →
      Steps image s2 stP cycP u →
      u.pc = base + BitVec.ofNat 64 (4 * 23) →
      u.getReg .x6 = BitVec.ofNat 64 (step1Idx0 ly digs) →
      u.getReg .x7 = BitVec.ofNat 64 (step1Idx1 ly digs) →
      RegsPreserved wotsS1Clob s2 u →
      (∀ a, u.getMem a = s2.getMem a) →
      ∃ st cyc : Nat, ∃ t : MachineState,
        st ≤ 10 * htL ly + 12 ∧ cyc ≤ 11 * htL ly + 14 ∧
        Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) ∧
        t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) ∧
        RegsPreserved wotsS1Clob s t ∧
        MemEqOutside [(0x1310, 0x1320)] s t := by
    intro u stP cycP hstP hcycP hstP' hupc hu6 hu7 hregP hmemP
    have hregSU : RegsPreserved wotsS1Clob s u :=
      (hregI.mono (by decide)).trans (hregL.trans hregP (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h)
    have hu27 : u.getReg .x27 = ADDR_WOTS_DIGS := by rw [hregSU .x27 (by decide), hx27]
    have hsubSt : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) s1Store := by
      simpa [s1Store] using CodeAt.sub hcode 23 2 (by decide)
    have hstSt := symRun_reloc s1SymStore s1IndepStore hsubSt u hupc (by
      simp only [Result.obligs, s1SymStore.res, Oblig.all, Oblig.holds, E.eval, Addr.eval, hu27]
      exact ⟨by decide, by decide⟩)
    set sE := s1SymStore.res.st.toState u _ with hsE
    have hregSt : RegsPreserved [] u sE := SymState.regsPreserved (by decide) u _
    have hsEpc : sE.pc = base + BitVec.ofNat 64 (4 * 25) := by
      simp only [hsE, SymState.toState_pc, s1SymStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hret := Steps.of_ret hcode 25 rfl sE hsEpc
    set t := sE.setPC (sE.getReg .x1 &&& ~~~1#64)
    have hmemEq : MemEqOutside [(0x1310, 0x1320)] s t := by
      intro a ha
      have haOut : ¬ (0x1310 ≤ a.toNat ∧ a.toNat < 0x1320) := by
        have := ha (0x1310, 0x1320) (by simp); omega
      have hne1 : a ≠ ADDR_WOTS_DIGS + 176#64 := fun heq => haOut (by rw [heq]; decide)
      have hne2 : a ≠ ADDR_WOTS_DIGS + 184#64 := fun heq => haOut (by rw [heq]; decide)
      have hne1a : alignToDword a ≠ ADDR_WOTS_DIGS + 176#64 := fun heq => by
        have h1 := congrArg BitVec.toNat heq
        rw [alignToDword_toNat] at h1
        have h2 : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := rfl
        omega
      have hne2a : alignToDword a ≠ ADDR_WOTS_DIGS + 184#64 := fun heq => by
        have h1 := congrArg BitVec.toNat heq
        rw [alignToDword_toNat] at h1
        have h2 : (ADDR_WOTS_DIGS + 184#64).toNat = 0x1318 := rfl
        omega
      change sE.getMem a = s.getMem a
      simp only [hsE, SymState.toState_getMem, s1SymStore.res, memEval, E.eval, Addr.eval, hu27,
        beq_iff_eq, hne2, hne1, ↓reduceIte, hmemP a, hmemL a, hmemI a]
    have ht176 : t.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx0 ly digs) := by
      change sE.getMem (ADDR_WOTS_DIGS + 176#64) = _
      simp only [hsE, SymState.toState_getMem, s1SymStore.res, memEval, E.eval, Addr.eval, hu27, hu6]
      rw [if_neg (by decide), if_pos (by decide)]
    have ht184 : t.getMem (ADDR_WOTS_DIGS + 184#64) = BitVec.ofNat 64 (step1Idx1 ly digs) := by
      change sE.getMem (ADDR_WOTS_DIGS + 184#64) = _
      simp only [hsE, SymState.toState_getMem, s1SymStore.res, memEval, E.eval, Addr.eval, hu27, hu7]
      rw [if_pos (by decide)]
    have hregAll : RegsPreserved wotsS1Clob s t := by
      intro r hr; change sE.getReg r = s.getReg r
      rw [hregSt r (by simp), hregSU r hr]
    refine ⟨_, _, t,
      by dsimp only [s1SymInit.res, s1SymStore.res]; omega,
      by dsimp only [s1SymInit.res, s1SymStore.res]; omega,
      ((hstI.trans hstL).trans hstP').trans (hstSt.trans hret),
      by change sE.getReg .x1 &&& ~~~1#64 = _; rw [hregSt .x1 (by simp), hregSU .x1 (by decide)],
      ht176, ht184, hregAll, hmemEq⟩
  -- `[13]` post-processing `step1BadList ly digs`
  have hsubP0 : CodeAt image (base + BitVec.ofNat 64 (4 * 13)) s1PostB0 := by
    simpa [s1PostB0] using CodeAt.sub hcode 13 1 (by decide)
  have hstP0 := symRun_reloc s1SymPostB0 s1IndepPostB0 hsubP0 s2 hs2pc
    (by simp [Result.obligs, s1SymPostB0.res, Oblig.all])
  set p1 := s1SymPostB0.res.st.toState s2 _ with hp1
  have hp1_regs : ∀ r, p1.getReg r = s2.getReg r := fun r =>
    SymState.regsPreserved (clob := []) (by decide) s2 _ r (by simp)
  have hp1_mem : ∀ a, p1.getMem a = s2.getMem a := SymState.memEq_of_nil s1MemPostB0 s2 _
  cases hbadL : step1BadList ly digs with
  | nil =>
    have hp1pc : p1.pc = base + BitVec.ofNat 64 (4 * 14) := by
      simp only [hp1, SymState.toState_pc, s1SymPostB0.res, E.eval, CmpOp.eval, hs2_6, hbadL, b0Reg,
        neg1_slt_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubNB : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) s1NoBad := by
      simpa [s1NoBad] using CodeAt.sub hcode 14 3 (by decide)
    have hstNB := symRun_reloc s1SymNoBad s1IndepNoBad hsubNB p1 hp1pc
      (by simp [Result.obligs, s1SymNoBad.res, Oblig.all])
    set p2 := s1SymNoBad.res.st.toState p1 _ with hp2
    have hregNB : RegsPreserved [.x6, .x7] p1 p2 := SymState.regsPreserved (by decide) p1 _
    exact doStore p2 _ _ (by dsimp only [s1SymPostB0.res, s1SymNoBad.res]; omega)
      (by dsimp only [s1SymPostB0.res, s1SymNoBad.res]; omega)
      (hstP0.trans hstNB)
      (by simp only [hp2, SymState.toState_pc, s1SymNoBad.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
      (by simp only [hp2, SymState.toState_getReg, s1SymNoBad.res, RegFile.get, E.eval,
            step1Idx0, step1IdxPair, hbadL])
      (by simp only [hp2, SymState.toState_getReg, s1SymNoBad.res, RegFile.get, E.eval,
            step1Idx1, step1IdxPair, hbadL])
      (fun r hr => (hregNB r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide))).trans (hp1_regs r))
      (fun a => by rw [SymState.memEq_of_nil s1MemNoBad, hp1_mem])
  | cons a rest =>
    have haLt : a < 22 := by
      have := step1BadList_lt (x := a) (by rw [hbadL]; simp); omega
    have hp1pc : p1.pc = base + BitVec.ofNat 64 (4 * 17) := by
      simp only [hp1, SymState.toState_pc, s1SymPostB0.res, E.eval, CmpOp.eval, hs2_6, hbadL, b0Reg,
        ofNat_slt_zero haLt, Bool.not_false, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubP1 : CodeAt image (base + BitVec.ofNat 64 (4 * 17)) s1PostB1 := by
      simpa [s1PostB1] using CodeAt.sub hcode 17 1 (by decide)
    have hstP1 := symRun_reloc s1SymPostB1 s1IndepPostB1 hsubP1 p1 hp1pc
      (by simp [Result.obligs, s1SymPostB1.res, Oblig.all])
    set p2 := s1SymPostB1.res.st.toState p1 _ with hp2
    have hp2_regs : ∀ r, p2.getReg r = s2.getReg r := fun r =>
      (SymState.regsPreserved (clob := []) (by decide) p1 _ r (by simp)).trans (hp1_regs r)
    have hp2_mem : ∀ a, p2.getMem a = s2.getMem a := fun a => by rw [SymState.memEq_of_nil s1MemPostB1, hp1_mem]
    cases rest with
    | nil =>
      have hp2pc : p2.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [hp2, SymState.toState_pc, s1SymPostB1.res, E.eval, CmpOp.eval, hp1_regs, hs2_7,
          hbadL, b1Reg, neg1_slt_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubEq0 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) s1PostEq0 := by
        simpa [s1PostEq0] using CodeAt.sub hcode 18 1 (by decide)
      have hstEq0 := symRun_reloc s1SymPostEq0 s1IndepPostEq0 hsubEq0 p2 hp2pc
        (by simp [Result.obligs, s1SymPostEq0.res, Oblig.all])
      set p3 := s1SymPostEq0.res.st.toState p2 _ with hp3
      have hp3_regs : ∀ r, p3.getReg r = s2.getReg r := fun r =>
        (SymState.regsPreserved (clob := []) (by decide) p2 _ r (by simp)).trans (hp2_regs r)
      have hp3_mem : ∀ a, p3.getMem a = s2.getMem a := fun a => by rw [SymState.memEq_of_nil s1MemPostEq0, hp2_mem]
      by_cases ha0 : a = 0
      · subst ha0
        have hp3pc : p3.pc = base + BitVec.ofNat 64 (4 * 19) := by
          simp only [hp3, SymState.toState_pc, s1SymPostEq0.res, E.eval, CmpOp.eval, hp2_regs, hs2_6,
            hbadL, b0Reg, show BitVec.ofNat 64 0 = 0#64 from rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubZ : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) s1B0Zero := by
          simpa [s1B0Zero] using CodeAt.sub hcode 19 2 (by decide)
        have hstZ := symRun_reloc s1SymB0Zero s1IndepB0Zero hsubZ p3 hp3pc
          (by simp [Result.obligs, s1SymB0Zero.res, Oblig.all])
        set p4 := s1SymB0Zero.res.st.toState p3 _ with hp4
        have hregZ : RegsPreserved [.x7] p3 p4 := SymState.regsPreserved (by decide) p3 _
        exact doStore p4 _ _
          (by dsimp only [s1SymPostB0.res, s1SymPostB1.res, s1SymPostEq0.res, s1SymB0Zero.res]; omega)
          (by dsimp only [s1SymPostB0.res, s1SymPostB1.res, s1SymPostEq0.res, s1SymB0Zero.res]; omega)
          (hstP0.trans (hstP1.trans (hstEq0.trans hstZ)))
          (by simp only [hp4, SymState.toState_pc, s1SymB0Zero.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by rw [hregZ .x6 (by decide), hp3_regs, hs2_6, hbadL]; simp [b0Reg, step1Idx0, step1IdxPair, hbadL])
          (by simp only [hp4, SymState.toState_getReg, s1SymB0Zero.res, RegFile.get, E.eval,
                step1Idx1, step1IdxPair, hbadL]; rfl)
          (fun r hr => (hregZ r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide))).trans (hp3_regs r))
          (fun a => by rw [SymState.memEq_of_nil s1MemB0Zero, hp3_mem])
      · have hne0 : BitVec.ofNat 64 a != 0#64 := by
          rw [bne_iff_ne]; intro heq
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact ha0 this
        have hp3pc : p3.pc = base + BitVec.ofNat 64 (4 * 21) := by
          simp only [hp3, SymState.toState_pc, s1SymPostEq0.res, E.eval, CmpOp.eval, hp2_regs, hs2_6,
            hbadL, b0Reg, hne0, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubNz : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) s1B0Nz := by
          simpa [s1B0Nz] using CodeAt.sub hcode 21 2 (by decide)
        have hstNz := symRun_reloc s1SymB0Nz s1IndepB0Nz hsubNz p3 hp3pc
          (by simp [Result.obligs, s1SymB0Nz.res, Oblig.all])
        set p4 := s1SymB0Nz.res.st.toState p3 _ with hp4
        have hregNz : RegsPreserved [.x6, .x7] p3 p4 := SymState.regsPreserved (by decide) p3 _
        exact doStore p4 _ _
          (by dsimp only [s1SymPostB0.res, s1SymPostB1.res, s1SymPostEq0.res, s1SymB0Nz.res]; omega)
          (by dsimp only [s1SymPostB0.res, s1SymPostB1.res, s1SymPostEq0.res, s1SymB0Nz.res]; omega)
          (hstP0.trans (hstP1.trans (hstEq0.trans hstNz)))
          (by simp only [hp4, SymState.toState_pc, s1SymB0Nz.res, E.eval]; exact bv_reloc_off base _ _ _ rfl)
          (by simp only [hp4, SymState.toState_getReg, s1SymB0Nz.res, RegFile.get, E.eval,
                step1Idx0, step1IdxPair, hbadL, if_neg ha0])
          (by simp only [hp4, SymState.toState_getReg, s1SymB0Nz.res, RegFile.get, E.eval, BinOp.eval,
                hp3_regs, hs2_6, hbadL, b0Reg, BitVec.add_zero, step1Idx1, step1IdxPair, if_neg ha0])
          (fun r hr => (hregNz r (by intro hm; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; try (rcases hm with rfl | rfl <;> decide); try (subst hm; decide))).trans (hp3_regs r))
          (fun a => by rw [SymState.memEq_of_nil s1MemB0Nz, hp3_mem])
    | cons b tail =>
      have hbLt : b < 22 := by
        have := step1BadList_lt (x := b) (by rw [hbadL]; simp); omega
      have hp2pc : p2.pc = base + BitVec.ofNat 64 (4 * 23) := by
        simp only [hp2, SymState.toState_pc, s1SymPostB1.res, E.eval, CmpOp.eval, hp1_regs, hs2_7,
          hbadL, b1Reg, ofNat_slt_zero hbLt, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      exact doStore p2 _ _
        (by dsimp only [s1SymPostB0.res, s1SymPostB1.res]; omega)
        (by dsimp only [s1SymPostB0.res, s1SymPostB1.res]; omega)
        (hstP0.trans hstP1)
        hp2pc
        (by rw [hp2_regs, hs2_6, hbadL]; simp [b0Reg, step1Idx0, step1IdxPair, hbadL])
        (by rw [hp2_regs, hs2_7, hbadL]; simp [b1Reg, step1Idx1, step1IdxPair, hbadL])
        (fun r _ => hp2_regs r) hp2_mem

end ShrincsGolfCandidate.M167_2832.Machine.WotsC2S1
