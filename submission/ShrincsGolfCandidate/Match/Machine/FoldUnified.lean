import ShrincsGolfCandidate.Match.Machine.FoldImg

/-! # Standalone de-risk proof for unified `lowerFolds` (128 words, replacing 579 words)

Exact words extracted from `.work/relink_signer.py` (`pass_1_lowerfolds`).
Proves `entry_run`, `outer_setup_run`, `trace_hook_plain`, `trace_hook_trace`,
`inner_step_body`, `chain_done_run`, `inner_loop_plain`, `inner_loop_trace`,
`outer_loop_plain`, `outer_loop_trace`, `unified_traced_leaf_return`, and
`unified_ordinary_leaf_return`.
-/
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Unified

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open SFit (bitmap cacheEnd points)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev W := BitVec.ofNat 64

/-- The 128-word unified `lowerFolds` routine (exact output of `pass_1_lowerfolds`). -/
def unifiedCode : List (BitVec 32) := [
  0x00000213#32, 0x0200006f#32, 0x00100213#32, 0x0180006f#32, 0x00200213#32, 0x0100006f#32,
  0x00300213#32, 0x0080006f#32, 0x00700213#32, 0x00425693#32, 0x00127313#32, 0x00c30393#32,
  0xff727213#32, 0x0276e663#32, 0x00826213#32, 0x407683b3#32, 0x00138393#32, 0x0d800513#32,
  0x00030463#32, 0x0ac00513#32, 0x02a383b3#32, 0x007b88b3#32, 0xffc88893#32, 0x0080006f#32,
  0x000d0513#32, 0x00031a63#32, 0x0016b393#32, 0x03500813#32, 0x40780833#32, 0x0180006f#32,
  0x02a00813#32, 0x00427393#32, 0x00039663#32, 0x0026b393#32, 0x40780833#32, 0x00369313#32,
  0x00469393#32, 0x00730333#32, 0x006a8333#32, 0x00033e03#32, 0x00833e83#32, 0x01033f03#32,
  0x01c69693#32, 0x0186e6b3#32, 0x00227313#32, 0x04030663#32, 0x00427313#32, 0x00031c63#32,
  0x01cfb023#32, 0x01dfb423#32, 0x01efb823#32, 0x018f8f93#32, 0x0300006f#32, 0x01cfb023#32,
  0x01dfb423#32, 0x004fd313#32, 0x006f1333#32, 0x0067e7b3#32, 0x010f8f93#32, 0x3ffff313#32,
  0x00031863#32, 0x00f73023#32, 0x00870713#32, 0x00000793#32, 0x06080263#32, 0x028f1313#32,
  0x00d36333#32, 0x00827393#32, 0x00038a63#32, 0x0008d503#32, 0xffc88893#32, 0xff853383#32,
  0x00736333#32, 0x00653023#32, 0x01c53823#32, 0x01d53c23#32, 0x00000073#32, 0x00063e03#32,
  0x00863e83#32, 0x01063f03#32, 0x03bf7f33#32, 0x007e9e93#32, 0x007ede93#32, 0x039f1313#32,
  0x006eeeb3#32, 0x007f5f13#32, 0x019686b3#32, 0xfff80813#32, 0xf51ff06f#32, 0x00425693#32,
  0x00127313#32, 0x01230393#32, 0x0476fc63#32, 0x00325393#32, 0x0063f3b3#32, 0x007686b3#32,
  0x0016d313#32, 0x04800393#32, 0x02730333#32, 0x006b0333#32, 0x0016f393#32, 0x00039c63#32,
  0x03c33423#32, 0x03d33823#32, 0x029f1f13#32, 0x01e33023#32, 0x0400006f#32, 0x03c33c23#32,
  0x05d33023#32, 0x02af1f13#32, 0x00033383#32, 0x007f6f33#32, 0x01e33023#32, 0x0240006f#32,
  0x40768333#32, 0x00331393#32, 0x00431313#32, 0x00730333#32, 0x00648333#32, 0x01c33023#32,
  0x01d33423#32, 0x01e33823#32, 0x01020213#32, 0x00425693#32, 0x00127313#32, 0x01530393#32,
  0xe276e6e3#32, 0x00008067#32]

theorem unified_length : unifiedCode.length = 128 := rfl

/-! ### Mode, state encoding & small helpers -/

def modeOf (l : Fin 4) (tr : Bool) : Nat :=
  (if l.val % 2 = 1 then 1 else 0) + (if tr then 2 else 0) + (if l.val = 3 then 4 else 0)

def entryOff (l : Fin 4) (tr : Bool) : Nat :=
  if tr then (if l.val = 3 then 8 else if l.val % 2 = 1 then 6 else 4)
  else (if l.val % 2 = 1 then 2 else 0)

def x4State (l : Fin 4) (tr : Bool) (c : Nat) (absBit : Nat) : Word :=
  W (16 * c + absBit + modeOf l tr)

def x4Plain (l : Fin 4) (c : Nat) : Nat :=
  if plainAt l c then 0 else 8

private def slice (a n : Nat) : List (BitVec 32) := (unifiedCode.drop a).take n

private theorem code_slice {im : Image} {base : Word} (hc : CodeAt im base unifiedCode)
    (a n : Nat) (h : a + n ≤ 128) : CodeAt im (base + W (4 * a)) (slice a n) :=
  CodeAt.sub hc a n h

private theorem reloc_eq (base : Word) (a b : Nat) (k : Word)
    (hk : W (4 * a) + (k - 0x1000#64) = W (4 * b)) :
    k + ((base + W (4 * a)) - 0x1000#64) = base + W (4 * b) := by
  exact bv_reloc_off base (W (4 * a)) k (W (4 * b)) hk

private theorem reloc_pc_step (base : Word) (a b : Nat) (k : Word)
    (hk : (k - 0x1000#64) + W (4 * a) = W (4 * b)) :
    k + ((base + W (4 * a)) - 0x1000#64) = base + W (4 * b) :=
  reloc_eq base a b k (by rwa [BitVec.add_comm] at hk)

private theorem upper_step' (x y z : Node) :
    (BitVec.ofNat 64 (nodeHiBit x) <<< 40) ||| upperPair y z =
      BitVec.ofNat 64 (hiMaskOf [x,y,z]) <<< 40 := by
  have hm : hiMaskOf [x,y,z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by
    simp [hiMaskOf]; ring
  rw [hm, upperPair]
  have hx := nodeHiBit_lt2 x; have hy := nodeHiBit_lt2 y; have hz := nodeHiBit_lt2 z
  generalize nodeHiBit x = a at *; generalize nodeHiBit y = b at *; generalize nodeHiBit z = d at *
  interval_cases a <;> interval_cases b <;> interval_cases d <;> decide

private theorem plain_eq_12_add (l : Fin 4) : (row91 l).plain = 12 + l.val % 2 := by
  fin_cases l <;> decide
private theorem size_eq_21_add (l : Fin 4) : (row91 l).size = 21 + l.val % 2 := by
  fin_cases l <;> decide
private theorem stride_eq (l : Fin 4) : htW l * 4 = if l.val % 2 = 0 then 216 else 172 := by
  fin_cases l <;> decide

private theorem top_eq_formula (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) :
    (row91 l).top c =
      if l.val % 2 = 0 then 53 - (if c < 1 then 1 else 0)
      else if l.val = 3 then 42 else 42 - (if c < 2 then 1 else 0) := by
  have all : ∀ (l : Fin 4) (c : Fin 22), c.val < (row91 l).size →
      (row91 l).top c.val =
        if l.val % 2 = 0 then 53 - (if c.val < 1 then 1 else 0)
        else if l.val = 3 then 42 else 42 - (if c.val < 2 then 1 else 0) := by
    decide +kernel
  have cl : c < 22 := by rw [size_eq_21_add] at hc; omega
  exact all l ⟨c, cl⟩ hc

/-! ### Small symbolic blocks -/

shrincs_block sb_e0 := symRun {} (slice 0 2) 0x1000#64 2
shrincs_block sb_e1 := symRun {} (slice 2 2) 0x1000#64 2
shrincs_block sb_e2 := symRun {} (slice 4 2) 0x1000#64 2
shrincs_block sb_e3 := symRun {} (slice 6 2) 0x1000#64 2
shrincs_block sb_e7 := symRun {} (slice 8 1) 0x1000#64 1

shrincs_block sb_loopHead := symRun {} (slice 9 5) 0x1000#64 5
shrincs_block sb_absA := symRun {} (slice 14 5) 0x1000#64 5
shrincs_block sb_absOdd := symRun {} (slice 19 1) 0x1000#64 1
shrincs_block sb_absB := symRun {} (slice 20 4) 0x1000#64 4
shrincs_block sb_plain := symRun {} (slice 24 1) 0x1000#64 1

shrincs_block sb_lenTest := symRun {} (slice 25 1) 0x1000#64 1
shrincs_block sb_lenEven := symRun {} (slice 26 4) 0x1000#64 4
shrincs_block sb_lenOddA := symRun {} (slice 30 3) 0x1000#64 3
shrincs_block sb_lenOddB := symRun {} (slice 33 2) 0x1000#64 2

shrincs_block sb_loadArith := symRun {} (slice 35 4) 0x1000#64 4
shrincs_block sb_loadMem := symRun {} (slice 39 5) 0x1000#64 5

shrincs_block sb_trCheck := symRun {} (slice 44 2) 0x1000#64 2
shrincs_block sb_trTopTest := symRun {} (slice 46 2) 0x1000#64 2
shrincs_block sb_trWideJmp := symRun {} (slice 52 1) 0x1000#64 1

shrincs_block sb_exitTest := symRun {} (slice 64 1) 0x1000#64 1
shrincs_block sb_preAbs := symRun {} (slice 65 4) 0x1000#64 4
shrincs_block sb_ptrTail := symRun {} (slice 70 3) 0x1000#64 3
shrincs_block sb_postHash := symRun {} (slice 77 12) 0x1000#64 12

shrincs_block sb_doneTest := symRun {} (slice 89 4) 0x1000#64 4
shrincs_block sb_pairPrep := symRun {} (slice 93 9) 0x1000#64 9
shrincs_block sb_pairLeft := symRun {} (slice 102 5) 0x1000#64 5
shrincs_block sb_pairRight := symRun { noAlias := true } (slice 107 7) 0x1000#64 7
shrincs_block sb_tail := symRun {} (slice 114 8) 0x1000#64 8
shrincs_block sb_nextC := symRun {} (slice 122 5) 0x1000#64 5

/-! ### Bit-level `x4` lemmas (instant finite `decide +kernel`) -/

private theorem x4_srli4 (l : Fin 4) (tr : Bool) (c ab : Nat) (hc : c < 25) (hab : ab = 0 ∨ ab = 8) :
    x4State l tr c ab >>> (4 : Nat) = W c := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25) (b : Bool),
      x4State l tr c.val (if b then 8 else 0) >>> (4 : Nat) = W c.val := by decide +kernel
  rcases hab with rfl | rfl
  · simpa using all l tr ⟨c, hc⟩ false
  · simpa using all l tr ⟨c, hc⟩ true

private theorem x4_and1 (l : Fin 4) (tr : Bool) (c ab : Nat) (hc : c < 25) (hab : ab = 0 ∨ ab = 8) :
    x4State l tr c ab &&& 1#64 = W (l.val % 2) := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25) (b : Bool),
      x4State l tr c.val (if b then 8 else 0) &&& 1#64 = W (l.val % 2) := by decide +kernel
  rcases hab with rfl | rfl
  · simpa using all l tr ⟨c, hc⟩ false
  · simpa using all l tr ⟨c, hc⟩ true

private theorem x4_and_neg9 (l : Fin 4) (tr : Bool) (c ab : Nat) (hc : c < 25) (hab : ab = 0 ∨ ab = 8) :
    x4State l tr c ab &&& 18446744073709551607#64 = x4State l tr c 0 := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25) (b : Bool),
      x4State l tr c.val (if b then 8 else 0) &&& 18446744073709551607#64 = x4State l tr c.val 0 := by
    decide +kernel
  rcases hab with rfl | rfl
  · simpa using all l tr ⟨c, hc⟩ false
  · simpa using all l tr ⟨c, hc⟩ true

private theorem x4_or8 (l : Fin 4) (tr : Bool) (c : Nat) (hc : c < 25) :
    x4State l tr c 0 ||| 8#64 = x4State l tr c 8 := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25),
      x4State l tr c.val 0 ||| 8#64 = x4State l tr c.val 8 := by decide +kernel
  exact all l tr ⟨c, hc⟩

private theorem x4_and2 (l : Fin 4) (tr : Bool) (c ab : Nat) (hc : c < 25) (hab : ab = 0 ∨ ab = 8) :
    x4State l tr c ab &&& 2#64 = if tr then 2#64 else 0#64 := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25) (b : Bool),
      x4State l tr c.val (if b then 8 else 0) &&& 2#64 = if tr then 2#64 else 0#64 := by decide +kernel
  rcases hab with rfl | rfl
  · simpa using all l tr ⟨c, hc⟩ false
  · simpa using all l tr ⟨c, hc⟩ true

private theorem x4_and4 (l : Fin 4) (tr : Bool) (c ab : Nat) (hc : c < 25) (hab : ab = 0 ∨ ab = 8) :
    x4State l tr c ab &&& 4#64 = if l.val = 3 then 4#64 else 0#64 := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25) (b : Bool),
      x4State l tr c.val (if b then 8 else 0) &&& 4#64 = if l.val = 3 then 4#64 else 0#64 := by decide +kernel
  rcases hab with rfl | rfl
  · simpa using all l tr ⟨c, hc⟩ false
  · simpa using all l tr ⟨c, hc⟩ true

private theorem x4_and8 (l : Fin 4) (tr : Bool) (c ab : Nat) (hc : c < 25) (hab : ab = 0 ∨ ab = 8) :
    x4State l tr c ab &&& 8#64 = W ab := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 25) (b : Bool),
      x4State l tr c.val (if b then 8 else 0) &&& 8#64 = W (if b then 8 else 0) := by decide +kernel
  rcases hab with rfl | rfl
  · simpa using all l tr ⟨c, hc⟩ false
  · simpa using all l tr ⟨c, hc⟩ true

private theorem x4_add16 (l : Fin 4) (tr : Bool) (c ab : Nat) :
    x4State l tr c ab + 16#64 = x4State l tr (c + 1) ab := by
  simp only [x4State, W, bv_ofNat_add]; congr 1; omega

private theorem x4_slot_eq (l : Fin 4) (tr : Bool) (c : Nat) (hc : c < (row91 l).plain + 6) :
    let ab := x4Plain l c
    let slot := (W c + ((x4State l tr c ab >>> (3 : Nat)) &&& W (l.val % 2))).toNat
    slot / 2 = pairIndex (row91 l) c ∧ slot % 2 = memberIndex (row91 l) c := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 22), c.val < (row91 l).plain + 6 →
      let ab := x4Plain l c.val
      let slot := (W c.val + ((x4State l tr c.val ab >>> (3 : Nat)) &&& W (l.val % 2))).toNat
      slot / 2 = pairIndex (row91 l) c.val ∧ slot % 2 = memberIndex (row91 l) c.val := by
    decide +kernel
  have cl : c < 22 := by
    have : (row91 l).plain = 12 + l.val % 2 := plain_eq_12_add l
    omega
  exact all l tr ⟨c, cl⟩ hc

private theorem x4_slot_lt (l : Fin 4) (tr : Bool) (c : Nat) (hc : c < (row91 l).plain + 6) :
    (W c + ((x4State l tr c (x4Plain l c) >>> (3 : Nat)) &&& W (l.val % 2))).toNat < 20 := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 22), c.val < (row91 l).plain + 6 →
      (W c.val + ((x4State l tr c.val (x4Plain l c.val) >>> (3 : Nat)) &&& W (l.val % 2))).toNat < 20 := by
    decide +kernel
  have cl : c < 22 := by
    have : (row91 l).plain = 12 + l.val % 2 := plain_eq_12_add l
    omega
  exact all l tr ⟨c, cl⟩ hc

private theorem x4_slot_ptr (l : Fin 4) (tr : Bool) (c : Nat) (hc : c < (row91 l).plain + 6) :
    0x3600#64 + ((W c + ((x4State l tr c (x4Plain l c) >>> (3 : Nat)) &&& W (l.val % 2))) >>> (1 : Nat)) * 72#64 =
      W (pairA (pairIndex (row91 l) c)) := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 22), c.val < (row91 l).plain + 6 →
      0x3600#64 + ((W c.val + ((x4State l tr c.val (x4Plain l c.val) >>> (3 : Nat)) &&& W (l.val % 2))) >>> (1 : Nat)) * 72#64 =
        W (pairA (pairIndex (row91 l) c.val)) := by
    decide +kernel
  have cl : c < 22 := by
    have : (row91 l).plain = 12 + l.val % 2 := plain_eq_12_add l
    omega
  exact all l tr ⟨c, cl⟩ hc

private theorem x4_slot_mem (l : Fin 4) (tr : Bool) (c : Nat) (hc : c < (row91 l).plain + 6) :
    (W c + ((x4State l tr c (x4Plain l c) >>> (3 : Nat)) &&& W (l.val % 2))) &&& 1#64 =
      W (memberIndex (row91 l) c) := by
  have all : ∀ (l : Fin 4) (tr : Bool) (c : Fin 22), c.val < (row91 l).plain + 6 →
      (W c.val + ((x4State l tr c.val (x4Plain l c.val) >>> (3 : Nat)) &&& W (l.val % 2))) &&& 1#64 =
        W (memberIndex (row91 l) c.val) := by
    decide +kernel
  have cl : c < 22 := by
    have : (row91 l).plain = 12 + l.val % 2 := plain_eq_12_add l
    omega
  exact all l tr ⟨c, cl⟩ hc

/-! ### 1. Entry run: `entryOff l tr` -> `lf_loop` (9) -/

theorem entry_run {im : Image} {base : Word} {l : Fin 4} {tr : Bool} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (mode : Trace.Compact.GoodMode l tr)
    (hp : s.pc = base + W (4 * entryOff l tr)) :
    ∃ t k, k ≤ 2 ∧ Steps im s k k t ∧ t.pc = base + W (4 * 9) ∧
      t.getReg .x4 = x4State l tr 0 0 ∧ RegsPreserved [.x4] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  fin_cases l <;> cases tr
  · exact ⟨_, 2, le_rfl, symRun_reloc sb_e0 rfl (code_slice hc 0 2 (by decide)) s hp trivial,
      reloc_eq base 0 9 _ (by simp [sb_e0.res, E.eval]), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, 2, le_rfl, symRun_reloc sb_e2 rfl (code_slice hc 4 2 (by decide)) s hp trivial,
      reloc_eq base 4 9 _ (by simp [sb_e2.res, E.eval]; decide), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, 2, le_rfl, symRun_reloc sb_e1 rfl (code_slice hc 2 2 (by decide)) s hp trivial,
      reloc_eq base 2 9 _ (by simp [sb_e1.res, E.eval]; decide), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, 2, le_rfl, symRun_reloc sb_e3 rfl (code_slice hc 6 2 (by decide)) s hp trivial,
      reloc_eq base 6 9 _ (by simp [sb_e3.res, E.eval]; decide), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, 2, le_rfl, symRun_reloc sb_e0 rfl (code_slice hc 0 2 (by decide)) s hp trivial,
      reloc_eq base 0 9 _ (by simp [sb_e0.res, E.eval]), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact ⟨_, 2, le_rfl, symRun_reloc sb_e2 rfl (code_slice hc 4 2 (by decide)) s hp trivial,
      reloc_eq base 4 9 _ (by simp [sb_e2.res, E.eval]; decide), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · exact False.elim ((by decide : ¬ Trace.Compact.GoodMode 3 false) mode)
  · exact ⟨_, 1, by decide, symRun_reloc sb_e7 rfl (code_slice hc 8 1 (by decide)) s hp trivial,
      reloc_eq base 8 9 _ (by simp [sb_e7.res, E.eval]; decide), rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

/-! ### 2. Outer chain setup: `lf_loop` (9) -> `lf_inner` (44) -/

private abbrev setupClob : List Reg := .x4 :: walkRegs

theorem outer_setup_run {im : Image} {base : Word} {tab : Nat} {l : Fin 4} {tr : Bool}
    {tree lf src dst c ab : Nat} {x : S54F.Sends} {v : S54F.Table} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (valid : Site tab l) (sp : Space src dst) (hlo : lf < 1024)
    (hcl : c < (row91 l).size) (hab : ab = 0 ∨ ab = 8)
    (hp : s.pc = base + W (4 * 9)) (hx4 : s.getReg .x4 = x4State l tr c ab)
    (g : GenAtBase tab l tree lf src dst x c v s) :
    ∃ t k cyc, k ≤ 31 ∧ cyc ≤ 34 ∧ Steps im s k cyc t ∧ t.pc = base + W (4 * 44) ∧
      t.getReg .x4 = x4State l tr c (x4Plain l c) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
      t.getReg .x16 = W ((row91 l).top c) ∧
      NodeRegs t .x28 .x29 .x30 (x c) ∧
      (if c < (row91 l).plain then t.getReg .x10 = 0x1000#64
       else t.getReg .x17 = pointerBase tab l c ((row91 l).top c)) ∧
      RegsPreserved setupClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cl22 : c < 22 := by rw [size_eq_21_add] at hcl; omega
  have hsr : s.getReg .x4 >>> (4 : Nat) = W c := by rw [hx4]; exact x4_srli4 l tr c ab (by omega) hab
  have ha1 : s.getReg .x4 &&& 1#64 = W (l.val % 2) := by rw [hx4]; exact x4_and1 l tr c ab (by omega) hab
  have ha9 : s.getReg .x4 &&& 18446744073709551607#64 = x4State l tr c 0 := by
    rw [hx4]; exact x4_and_neg9 l tr c ab (by omega) hab
  have hpn : W (l.val % 2) + 12#64 = W (row91 l).plain := by
    rw [plain_eq_12_add, bv_ofNat_add]; congr 1; omega
  have rA := symRun_reloc sb_loopHead rfl (code_slice hc 9 5 (by decide)) s hp trivial
  let uA := sb_loopHead.res.st.toState s (sb_loopHead.res.pc.eval s + ((base + W (4 * 9)) - 0x1000#64))
  have uA13 : uA.getReg .x13 = W c := by change s.getReg .x4 >>> (4 : Nat) = W c; exact hsr
  have uA6 : uA.getReg .x6 = W (l.val % 2) := by change s.getReg .x4 &&& 1#64 = W (l.val % 2); exact ha1
  have uA7 : uA.getReg .x7 = W (row91 l).plain := by
    change (s.getReg .x4 &&& 1#64) + 12#64 = W (row91 l).plain; rw [ha1, hpn]
  have uA4 : uA.getReg .x4 = x4State l tr c 0 := by
    change s.getReg .x4 &&& 18446744073709551607#64 = x4State l tr c 0; exact ha9
  have regA : RegsPreserved setupClob s uA :=
    (SymState.regsPreserved (clob := [.x4,.x6,.x7,.x13]) rfl s _).mono (by decide)
  have mA : ∀ a, uA.getMem a = s.getMem a := fun _ => rfl
  have hult : (uA.getReg .x13).ult (uA.getReg .x7) = decide (c < (row91 l).plain) := by
    rw [uA13, uA7]; simp only [BitVec.ult, W, BitVec.toNat_ofNat]
    have : (row91 l).plain < 2^64 := by rw [plain_eq_12_add]; omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt this]
  have stB : ∃ uB kB cB, kB ≤ 10 ∧ cB ≤ 13 ∧ Steps im uA kB cB uB ∧ uB.pc = base + W (4 * 25) ∧
      uB.getReg .x4 = x4State l tr c (x4Plain l c) ∧
      uB.getReg .x6 = W (l.val % 2) ∧ uB.getReg .x13 = W c ∧
      (if c < (row91 l).plain then uB.getReg .x10 = 0x1000#64
       else uB.getReg .x17 = pointerBase tab l c ((row91 l).top c)) ∧
      RegsPreserved setupClob uA uB ∧ ∀ a, uB.getMem a = s.getMem a := by
    by_cases hpl : c < (row91 l).plain
    · have pA : uA.pc = base + W (4 * 24) := by
        simp only [uA, SymState.toState_pc, sb_loopHead.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if (uA.getReg .x13).ult (uA.getReg .x7) then 4156#64 else 4116#64) + _ = _
        rw [hult, decide_eq_true hpl, if_pos rfl]
        exact reloc_eq base 9 24 _ (by decide)
      have rB := symRun_reloc sb_plain rfl (code_slice hc 24 1 (by decide)) uA pA trivial
      let uB := sb_plain.res.st.toState uA (sb_plain.res.pc.eval uA + ((base + W (4 * 24)) - 0x1000#64))
      have rBk0 : RegsPreserved [.x10] uA uB := SymState.regsPreserved rfl uA _
      refine ⟨uB, 1, 1, by decide, by decide, rB, reloc_eq base 24 25 _ (by simp [sb_plain.res, E.eval]; decide), ?_,
        (rBk0 .x6 (by decide)).trans uA6, (rBk0 .x13 (by decide)).trans uA13, ?_, rBk0.mono (by decide), mA⟩
      · rw [show x4Plain l c = 0 by simp [x4Plain, plainAt, hpl]]
        exact (rBk0 .x4 (by decide)).trans uA4
      · rw [if_pos hpl]; exact (regA .x26 (by decide)).trans g.x26
    · have pA : uA.pc = base + W (4 * 14) := by
        simp only [uA, SymState.toState_pc, sb_loopHead.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if (uA.getReg .x13).ult (uA.getReg .x7) then 4156#64 else 4116#64) + _ = _
        rw [hult, decide_eq_false hpl]
        exact reloc_eq base 9 14 _ (by decide)
      have rB1 := symRun_reloc sb_absA rfl (code_slice hc 14 5 (by decide)) uA pA trivial
      let u1 := sb_absA.res.st.toState uA (sb_absA.res.pc.eval uA + ((base + W (4 * 14)) - 0x1000#64))
      have r1k0 : RegsPreserved [.x4,.x7,.x10] uA u1 := SymState.regsPreserved rfl uA _
      have u1_4 : u1.getReg .x4 = x4State l tr c 8 := by
        change uA.getReg .x4 ||| 8#64 = x4State l tr c 8; rw [uA4]; exact x4_or8 l tr c (by omega)
      have u1_6 : u1.getReg .x6 = W (l.val % 2) := (r1k0 .x6 (by decide)).trans uA6
      have u1_13 : u1.getReg .x13 = W c := (r1k0 .x13 (by decide)).trans uA13
      have u1_7 : u1.getReg .x7 = W (c - (row91 l).plain + 1) := by
        change (uA.getReg .x13 - uA.getReg .x7) + 1#64 = _
        rw [uA13, uA7]
        apply BitVec.eq_of_toNat_eq
        simp only [W, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [plain_eq_12_add] at hpl ⊢; omega
      have u1_23 : u1.getReg .x23 = W tab := (r1k0 .x23 (by decide)).trans ((regA .x23 (by decide)).trans g.x23)
      have stStride : ∃ u2 k2, k2 ≤ 1 ∧ Steps im u1 k2 k2 u2 ∧ u2.pc = base + W (4 * 20) ∧
          u2.getReg .x10 = W (htW l * 4) ∧ u2.getReg .x4 = x4State l tr c 8 ∧
          u2.getReg .x6 = W (l.val % 2) ∧ u2.getReg .x7 = W (c - (row91 l).plain + 1) ∧
          u2.getReg .x13 = W c ∧ u2.getReg .x23 = W tab ∧
          RegsPreserved setupClob u1 u2 ∧ ∀ a, u2.getMem a = s.getMem a := by
        by_cases hev : l.val % 2 = 0
        · have pu1 : u1.pc = base + W (4 * 20) := by
            simp only [u1, SymState.toState_pc, sb_absA.res, E.eval, BinOp.eval, CmpOp.eval]
            change (if uA.getReg .x6 == 0#64 then 4120#64 else 4116#64) + _ = _
            rw [uA6, hev]; exact reloc_eq base 14 20 _ (by decide)
          refine ⟨u1, 0, by decide, Steps.refl _, pu1, ?_, u1_4, u1_6, u1_7, u1_13, u1_23,
            RegsPreserved.refl _ _, mA⟩
          rw [stride_eq, if_pos hev]; rfl
        · have h1 : l.val % 2 = 1 := by omega
          have pu1 : u1.pc = base + W (4 * 19) := by
            simp only [u1, SymState.toState_pc, sb_absA.res, E.eval, BinOp.eval, CmpOp.eval]
            change (if uA.getReg .x6 == 0#64 then 4120#64 else 4116#64) + _ = _
            rw [uA6, h1]; exact reloc_eq base 14 19 _ (by decide)
          have rO := symRun_reloc sb_absOdd rfl (code_slice hc 19 1 (by decide)) u1 pu1 trivial
          let u2 := sb_absOdd.res.st.toState u1 (sb_absOdd.res.pc.eval u1 + ((base + W (4 * 19)) - 0x1000#64))
          have rOk : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved rfl u1 _
          refine ⟨u2, 1, by decide, rO, reloc_eq base 19 20 _ (by simp [sb_absOdd.res, E.eval]; decide), ?_,
            (rOk .x4 (by decide)).trans u1_4, (rOk .x6 (by decide)).trans u1_6,
            (rOk .x7 (by decide)).trans u1_7, (rOk .x13 (by decide)).trans u1_13,
            (rOk .x23 (by decide)).trans u1_23, rOk.mono (by decide), mA⟩
          rw [stride_eq, if_neg hev]; rfl
      obtain ⟨u2, k2, hk2, s2, pu2, u2_10, u2_4, u2_6, u2_7, u2_13, u2_23, r2k, m2⟩ := stStride
      have rB2 := symRun_reloc sb_absB rfl (code_slice hc 20 4 (by decide)) u2 pu2 trivial
      let uB := sb_absB.res.st.toState u2 (sb_absB.res.pc.eval u2 + ((base + W (4 * 20)) - 0x1000#64))
      have r2Bk : RegsPreserved [.x7,.x17] u2 uB := SymState.regsPreserved rfl u2 _
      have st12 := (rB1.trans s2).trans rB2
      refine ⟨uB, 5 + k2 + 4, 5 + k2 + 7, by omega, by omega,
        by have heq1 : sb_absA.res.steps = 5 := rfl
           have heq2 : sb_absA.res.cycles = 5 := rfl
           have heq3 : sb_absB.res.steps = 4 := rfl
           have heq4 : sb_absB.res.cycles = 7 := rfl
           rw [heq1, heq2, heq3, heq4] at st12
           exact st12,
        reloc_eq base 20 25 _ (by simp [sb_absB.res, E.eval]; decide), ?_,
        (r2Bk .x6 (by decide)).trans u2_6, (r2Bk .x13 (by decide)).trans u2_13, ?_,
        ((r1k0.mono (by decide)).trans r2k (fun _ h => h) (fun _ h => h)).trans (r2Bk.mono (by decide)) (fun _ h => h) (fun _ h => h),
        m2⟩
      · rw [show x4Plain l c = 8 by simp [x4Plain, plainAt, hpl]]
        exact (r2Bk .x4 (by decide)).trans u2_4
      · rw [if_neg hpl]
        change (u2.getReg .x23 + u2.getReg .x7 * u2.getReg .x10) + 18446744073709551612#64 = _
        rw [u2_23, u2_7, u2_10]
        have htop : (row91 l).top c = htW l - 1 := by
          unfold S54F.Row.top S54F.Row.width
          have hnc : ¬ (c < (row91 l).cuts) := by
            have := (row91 l).shape.1; rw [plain_eq_12_add] at hpl
            fin_cases l <;> simp [row91, S54F.package91] at hpl ⊢ <;> omega
          rw [if_neg hnc]; fin_cases l <;> decide
        have hht : htW l * 4 = 216 ∨ htW l * 4 = 172 := by rw [stride_eq]; split_ifs <;> simp
        have h1 : W (c - (row91 l).plain + 1) * W (htW l * 4) =
            W ((c - (row91 l).plain + 1) * (htW l * 4)) := (BitVec.ofNat_mul _ _).symm
        have h2 : W tab + W ((c - (row91 l).plain + 1) * (htW l * 4)) =
            W (tab + (c - (row91 l).plain + 1) * (htW l * 4)) := (BitVec.ofNat_add _ _).symm
        have h3 : tab + (c - (row91 l).plain + 1) * (htW l * 4) =
            tab + tabOffset l (c - (row91 l).plain) (htW l - 1) + 4 := by
          unfold tabOffset; rw [Nat.succ_mul]
          have : (htW l - 1) * 4 + 4 = htW l * 4 := by rcases hht with h | h <;> omega
          omega
        rw [htop, h1, h2, h3]
        unfold pointerBase W
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        exact BitVec.add_zero _
  obtain ⟨uB, kB, cB, hkB, hcB, sB, puB, uB4, uB6, uB13, uBsrc, regB, mB⟩ := stB
  have rC0 := symRun_reloc sb_lenTest rfl (code_slice hc 25 1 (by decide)) uB puB trivial
  let uC0 := sb_lenTest.res.st.toState uB (sb_lenTest.res.pc.eval uB + ((base + W (4 * 25)) - 0x1000#64))
  have rC0_eq : ∀ r, uC0.getReg r = uB.getReg r := fun r => by cases r <;> rfl
  have stC : ∃ uC kC, kC ≤ 5 ∧ Steps im uC0 kC kC uC ∧ uC.pc = base + W (4 * 35) ∧
      uC.getReg .x16 = W ((row91 l).top c) ∧
      uC.getReg .x4 = x4State l tr c (x4Plain l c) ∧
      uC.getReg .x13 = W c ∧
      (if c < (row91 l).plain then uC.getReg .x10 = 0x1000#64
       else uC.getReg .x17 = pointerBase tab l c ((row91 l).top c)) ∧
      RegsPreserved setupClob uB uC ∧ ∀ a, uC.getMem a = s.getMem a := by
    by_cases hev : l.val % 2 = 0
    · have pC0 : uC0.pc = base + W (4 * 26) := by
        simp only [uC0, SymState.toState_pc, sb_lenTest.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if uB.getReg .x6 != 0#64 then 4116#64 else 4100#64) + _ = _
        rw [uB6, hev]; exact reloc_eq base 25 26 _ (by decide)
      have rCE := symRun_reloc sb_lenEven rfl (code_slice hc 26 4 (by decide)) uC0 pC0 trivial
      let uC := sb_lenEven.res.st.toState uC0 (sb_lenEven.res.pc.eval uC0 + ((base + W (4 * 26)) - 0x1000#64))
      have rCk : RegsPreserved [.x7,.x16] uB uC := fun r hr =>
        (SymState.regsPreserved (clob := [.x7,.x16]) rfl uC0 _ r hr).trans (rC0_eq r)
      refine ⟨uC, 4, by decide, rCE, reloc_eq base 26 35 _ (by simp [sb_lenEven.res, E.eval]; decide), ?_,
        (rCk .x4 (by decide)).trans uB4, (rCk .x13 (by decide)).trans uB13,
        by split_ifs with h <;> [exact (rCk .x10 (by decide)).trans (by simpa [h] using uBsrc); exact (rCk .x17 (by decide)).trans (by simpa [h] using uBsrc)],
        rCk.mono (by decide), mB⟩
      rw [top_eq_formula l c hcl, if_pos hev]
      change 53#64 - (if (uB.getReg .x13).ult 1#64 then 1#64 else 0#64) = _
      rw [uB13]; by_cases hc0 : c < 1
      · have : c = 0 := by omega
        subst this; decide
      · have hne : c % 18446744073709551616 ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [BitVec.ult, W, hc0, hne]
    · have h1 : l.val % 2 = 1 := by omega
      have pC0 : uC0.pc = base + W (4 * 30) := by
        simp only [uC0, SymState.toState_pc, sb_lenTest.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if uB.getReg .x6 != 0#64 then 4116#64 else 4100#64) + _ = _
        rw [uB6, h1]; exact reloc_eq base 25 30 _ (by decide)
      have rOA := symRun_reloc sb_lenOddA rfl (code_slice hc 30 3 (by decide)) uC0 pC0 trivial
      let uO := sb_lenOddA.res.st.toState uC0 (sb_lenOddA.res.pc.eval uC0 + ((base + W (4 * 30)) - 0x1000#64))
      have rOAk : RegsPreserved [.x7,.x16] uB uO := fun r hr =>
        (SymState.regsPreserved (clob := [.x7,.x16]) rfl uC0 _ r hr).trans (rC0_eq r)
      have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
      by_cases htop : l.val = 3
      · have pO : uO.pc = base + W (4 * 35) := by
          simp only [uO, SymState.toState_pc, sb_lenOddA.res, E.eval, BinOp.eval, CmpOp.eval]
          change (if uB.getReg .x4 &&& 4#64 != 0#64 then 4116#64 else 4108#64) + _ = _
          rw [uB4, x4_and4 l tr c (x4Plain l c) (by omega) habP, if_pos htop]
          exact reloc_eq base 30 35 _ (by decide)
        refine ⟨uO, 3, by decide, rOA, pO, ?_,
          (rOAk .x4 (by decide)).trans uB4, (rOAk .x13 (by decide)).trans uB13,
          by split_ifs with h <;> [exact (rOAk .x10 (by decide)).trans (by simpa [h] using uBsrc); exact (rOAk .x17 (by decide)).trans (by simpa [h] using uBsrc)],
          rOAk.mono (by decide), mB⟩
        rw [top_eq_formula l c hcl, if_neg hev, if_pos htop]; rfl
      · have pO : uO.pc = base + W (4 * 33) := by
          simp only [uO, SymState.toState_pc, sb_lenOddA.res, E.eval, BinOp.eval, CmpOp.eval]
          change (if uB.getReg .x4 &&& 4#64 != 0#64 then 4116#64 else 4108#64) + _ = _
          rw [uB4, x4_and4 l tr c (x4Plain l c) (by omega) habP, if_neg htop]
          exact reloc_eq base 30 33 _ (by decide)
        have rOB := symRun_reloc sb_lenOddB rfl (code_slice hc 33 2 (by decide)) uO pO trivial
        let uC := sb_lenOddB.res.st.toState uO (sb_lenOddB.res.pc.eval uO + ((base + W (4 * 33)) - 0x1000#64))
        have rOBk : RegsPreserved [.x7,.x16] uO uC := SymState.regsPreserved rfl uO _
        have rC_all : RegsPreserved [.x7,.x16] uB uC := rOAk.trans rOBk (fun _ h => h) (fun _ h => h)
        refine ⟨uC, 5, by decide, rOA.trans rOB, reloc_eq base 33 35 _ (by simp [sb_lenOddB.res, E.eval]; decide), ?_,
          (rC_all .x4 (by decide)).trans uB4, (rC_all .x13 (by decide)).trans uB13,
          by split_ifs with h <;> [exact (rC_all .x10 (by decide)).trans (by simpa [h] using uBsrc); exact (rC_all .x17 (by decide)).trans (by simpa [h] using uBsrc)],
          rC_all.mono (by decide), mB⟩
        rw [top_eq_formula l c hcl, if_neg hev, if_neg htop]
        change 42#64 - (if (uB.getReg .x13).ult 2#64 then 1#64 else 0#64) = _
        rw [uB13]; by_cases hc2 : c < 2
        · interval_cases c <;> decide
        · have hne : ¬ (c % 18446744073709551616 ≤ 1) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp [BitVec.ult, W, hc2, hne]
  obtain ⟨uC, kC, hkC, sC, puC, uC16, uC4, uC13, uCsrc, regC, mC⟩ := stC
  have regAC : RegsPreserved setupClob s uC :=
    (regA.trans regB (fun _ h => h) (fun _ h => h)).trans regC (fun _ h => h) (fun _ h => h)
  have rLA := symRun_reloc sb_loadArith rfl (code_slice hc 35 4 (by decide)) uC puC trivial
  let uL := sb_loadArith.res.st.toState uC (sb_loadArith.res.pc.eval uC + ((base + W (4 * 35)) - 0x1000#64))
  have uL6 : uL.getReg .x6 = W (src + 24 * c) := by
    change uC.getReg .x21 + ((uC.getReg .x13 <<< (3 : Nat)) + (uC.getReg .x13 <<< (4 : Nat))) = _
    rw [(regAC .x21 (by decide)).trans g.x21, uC13]
    have hidx := Trace.Compact.index_sum c cl22
    unfold Trace.W at hidx
    rw [hidx]; exact bv_ofNat_add _ _
  have h8 := sp.src8; have hhi := sp.srcHi
  have rLM := symRun_reloc sb_loadMem rfl (code_slice hc 39 5 (by decide)) uL
    (reloc_eq base 35 39 _ (by simp [sb_loadArith.res, E.eval]; decide)) (by
      change accessValid (uL.getReg .x6 + 16#64) 8 = true ∧
        accessValid (uL.getReg .x6 + 8#64) 8 = true ∧
        accessValid (uL.getReg .x6 + 0#64) 8 = true
      rw [uL6]
      have v (k : Nat) (hk : k ≤ 16) (ek : k % 8 = 0) :
          accessValid (W (src + 24 * c) + W k) 8 = true := by
        rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
      exact ⟨v 16 le_rfl rfl, v 8 (by decide) rfl, v 0 (by decide) rfl⟩)
  let t := sb_loadMem.res.st.toState uL (sb_loadMem.res.pc.eval uL + ((base + W (4 * 39)) - 0x1000#64))
  have rLAk : RegsPreserved [.x6,.x7] uC uL := SymState.regsPreserved rfl uC _
  have rLMk : RegsPreserved [.x13,.x28,.x29,.x30] uL t := SymState.regsPreserved rfl uL _
  have regAll : RegsPreserved setupClob s t :=
    (regAC.trans (rLAk.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (rLMk.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨t, 5 + kB + 1 + kC + 4 + 5, 5 + cB + 1 + kC + 4 + 5, by omega, by omega,
    (((rA.trans sB).trans rC0).trans sC).trans (rLA.trans rLM) |>.of_eq
      (by have : sb_loopHead.res.steps = 5 := rfl
          have : sb_lenTest.res.steps = 1 := rfl
          have : sb_loadArith.res.steps = 4 := rfl
          have : sb_loadMem.res.steps = 5 := rfl
          omega)
      (by have : sb_loopHead.res.cycles = 5 := rfl
          have : sb_lenTest.res.cycles = 1 := rfl
          have : sb_loadArith.res.cycles = 4 := rfl
          have : sb_loadMem.res.cycles = 5 := rfl
          omega),
    reloc_eq base 39 44 _ (by simp [sb_loadMem.res, E.eval]; decide),
    (rLMk .x4 (by decide)).trans ((rLAk .x4 (by decide)).trans uC4),
    ?_,
    (rLMk .x16 (by decide)).trans ((rLAk .x16 (by decide)).trans uC16),
    ?_,
    by split_ifs with h <;> [exact (rLMk .x10 (by decide)).trans ((rLAk .x10 (by decide)).trans (by simpa [h] using uCsrc)); exact (rLMk .x17 (by decide)).trans ((rLAk .x17 (by decide)).trans (by simpa [h] using uCsrc))],
    regAll, mC⟩
  · have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    change (uC.getReg .x13 <<< (28 : Nat)) ||| uL.getReg .x24 = _
    rw [uC13, (rLAk .x24 (by decide)).trans ((regAC .x24 (by decide)).trans g.x24)]
    exact hdr
  · have h0 := g.inputs c hcl
    have a0 := h0.1; have a1 := h0.2.1; have a2 := h0.2.2
    refine ⟨?_, ?_, ?_⟩
    · change uL.getMem (uL.getReg .x6) = _; rw [uL6]; exact (mC _).trans a0
    · change uL.getMem (uL.getReg .x6 + 8#64) = _; rw [uL6]; exact (mC _).trans a1
    · change uL.getMem (uL.getReg .x6 + 16#64) = _; rw [uL6]; exact (mC _).trans a2

/-! ### 3. Trace hook: `lf_inner` (44) -> `lf_after_trace` (64) -/

theorem trace_hook_plain {im : Image} {base : Word} {l : Fin 4} {c ab : Nat} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (hcl : c < 25) (hab : ab = 0 ∨ ab = 8)
    (hp : s.pc = base + W (4 * 44)) (hx4 : s.getReg .x4 = x4State l false c ab) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = base + W (4 * 64) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have r := symRun_reloc sb_trCheck rfl (code_slice hc 44 2 (by decide)) s hp trivial
  refine ⟨_, r, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  simp only [SymState.toState_pc, sb_trCheck.res, E.eval, BinOp.eval, CmpOp.eval]
  change (if s.getReg .x4 &&& 2#64 == 0#64 then 4176#64 else 4104#64) + _ = _
  rw [hx4, x4_and2 l false c ab hcl hab]; exact reloc_eq base 44 64 _ (by decide)

theorem trace_hook_trace {im : Image} {base : Word} {l : Fin 4} {c ab i : Nat} {z : Node}
    {s : MachineState}
    (hc : CodeAt im base unifiedCode) (hcl : c < 25) (hab : ab = 0 ∨ ab = 8)
    (hi : i < Trace.limit l)
    (hp : s.pc = base + W (4 * 44)) (hx4 : s.getReg .x4 = x4State l true c ab)
    (reg : NodeRegs s .x28 .x29 .x30 z) (cur : Trace.Cursor l i s) :
    ∃ t k, k ≤ 15 ∧ Steps im s k k t ∧ t.pc = base + W (4 * 64) ∧
      Trace.Put l i z s t ∧ RegsPreserved Trace.changes s t := by
  have r0 := symRun_reloc sb_trCheck rfl (code_slice hc 44 2 (by decide)) s hp trivial
  let u0 := sb_trCheck.res.st.toState s (sb_trCheck.res.pc.eval s + ((base + W (4 * 44)) - 0x1000#64))
  have p0 : u0.pc = base + W (4 * 46) := by
    simp only [u0, SymState.toState_pc, sb_trCheck.res, E.eval, BinOp.eval, CmpOp.eval]
    change (if s.getReg .x4 &&& 2#64 == 0#64 then 4176#64 else 4104#64) + _ = _
    rw [hx4, x4_and2 l true c ab hcl hab]; exact reloc_eq base 44 46 _ (by decide)
  have r0k : RegsPreserved [.x6] s u0 := SymState.regsPreserved rfl s _
  have r1 := symRun_reloc sb_trTopTest rfl (code_slice hc 46 2 (by decide)) u0 p0 trivial
  let u1 := sb_trTopTest.res.st.toState u0 (sb_trTopTest.res.pc.eval u0 + ((base + W (4 * 46)) - 0x1000#64))
  have r1k : RegsPreserved [.x6] u0 u1 := SymState.regsPreserved rfl u0 _
  have r01 : RegsPreserved [.x6] s u1 := r0k.trans r1k (fun _ h => h) (fun _ h => h)
  have reg1 : NodeRegs u1 .x28 .x29 .x30 z :=
    ⟨(r01 .x28 (by decide)).trans reg.1, (r01 .x29 (by decide)).trans reg.2.1, (r01 .x30 (by decide)).trans reg.2.2⟩
  by_cases htop : l.val = 3
  · have ht : Trace.isTop l = true := by simp [Trace.isTop, htop]
    have p1 : u1.pc = base + W (4 * 53) := by
      simp only [u1, SymState.toState_pc, sb_trTopTest.res, E.eval, BinOp.eval, CmpOp.eval]
      change (if u0.getReg .x4 &&& 4#64 != 0#64 then 4124#64 else 4104#64) + _ = _
      rw [(r0k .x4 (by decide)).trans hx4, x4_and4 l true c ab hcl hab, if_pos htop]
      exact reloc_eq base 46 53 _ (by decide)
    have hip : i < points := by
      have : Trace.limit l = points := by simp [Trace.limit, ht]
      omega
    have topSlice : CodeAt im (base + W (4 * 53)) (Trace.packCode ++ Trace.emitCode) := by
      have h := code_slice hc 53 11 (by decide)
      rwa [show slice 53 11 = Trace.packCode ++ Trace.emitCode from rfl] at h
    have cur1 : Trace.Cursor l i u1 := by
      rw [Trace.Cursor, if_pos ht] at cur ⊢
      exact ⟨(r01 .x31 (by decide)).trans cur.1, (r01 .x14 (by decide)).trans cur.2.1,
        fun b hb => by rw [r01 .x15 (by decide)]; exact cur.2.2 b hb⟩
    obtain ⟨t, kt, st, pt, hcost, put⟩ := Trace.top_run ht hip topSlice p1 reg1 cur1
    have hkt : kt ≤ 11 := by
      simp only [Trace.putCost, ht, if_true] at hcost
      omega
    have rAll : RegsPreserved Trace.changes s t :=
      (r01.mono (by decide)).trans put.regs (fun _ h => h) (fun _ h => h)
    refine ⟨t, 4 + kt, by omega, (r0.trans r1).trans st, ?_, ⟨rAll, put.mem, put.cursor, put.point, put.keep⟩, rAll⟩
    rw [pt]; change base + W (4 * 53) + 44#64 = base + W (4 * 64)
    rw [BitVec.add_assoc]; congr 1
  · have ht : Trace.isTop l = false := by simp [Trace.isTop, htop]
    have p1 : u1.pc = base + W (4 * 48) := by
      simp only [u1, SymState.toState_pc, sb_trTopTest.res, E.eval, BinOp.eval, CmpOp.eval]
      change (if u0.getReg .x4 &&& 4#64 != 0#64 then 4124#64 else 4104#64) + _ = _
      rw [(r0k .x4 (by decide)).trans hx4, x4_and4 l true c ab hcl hab, if_neg htop]
      exact reloc_eq base 46 48 _ (by decide)
    have wideSlice : CodeAt im (base + W (4 * 48)) Trace.wideCode := by
      have h := code_slice hc 48 4 (by decide)
      rwa [show slice 48 4 = Trace.wideCode from rfl] at h
    have cur1 : Trace.Cursor l i u1 := by
      rw [Trace.Cursor, if_neg (by simp [ht])] at cur ⊢
      exact (r01 .x31 (by decide)).trans cur
    obtain ⟨u2, st, pt, put⟩ := Trace.wide_run ht hi wideSlice p1 reg1 cur1
    have p2 : u2.pc = base + W (4 * 52) := by
      rw [pt]; change base + W (4 * 48) + 16#64 = base + W (4 * 52)
      rw [BitVec.add_assoc]; congr 1
    have rJ := symRun_reloc sb_trWideJmp rfl (code_slice hc 52 1 (by decide)) u2 p2 trivial
    let t := sb_trWideJmp.res.st.toState u2 (sb_trWideJmp.res.pc.eval u2 + ((base + W (4 * 52)) - 0x1000#64))
    have rAll : RegsPreserved Trace.changes s t := fun r hr =>
      (show t.getReg r = u2.getReg r by cases r <;> rfl).trans
        ((put.regs r hr).trans (r01 r (by intro e; apply hr; simp [Trace.changes, List.mem_singleton.mp e])))
    refine ⟨t, 9, by decide, ((r0.trans r1).trans st).trans rJ,
      reloc_eq base 52 64 _ (by simp [sb_trWideJmp.res, E.eval]; decide),
      ⟨rAll, put.mem, ?_, ?_, ?_⟩, rAll⟩
    · have hc := put.cursor; simp only [Trace.Cursor, ht, Bool.false_eq_true, ↓reduceIte] at hc ⊢
      exact (show t.getReg .x31 = u2.getReg .x31 from rfl).trans hc
    · have hp' := put.point; simp only [Trace.Point, ht, Bool.false_eq_true, ↓reduceIte, NodeAt] at hp' ⊢
      exact hp'
    · intro j hj y hp'
      have hk := put.keep j hj y hp'
      simp only [Trace.Point, ht, Bool.false_eq_true, ↓reduceIte, NodeAt] at hk ⊢
      exact hk

/-! ### 4. Inner loop step: `lf_after_trace` (64) -> `lf_inner` (44) or `lf_chain_done` (89) -/

private theorem inner_exit {im : Image} {base : Word} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (hp : s.pc = base + W (4 * 64)) (hx16 : s.getReg .x16 = 0#64) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = base + W (4 * 89) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have r := symRun_reloc sb_exitTest rfl (code_slice hc 64 1 (by decide)) s hp trivial
  refine ⟨_, r, ?_, fun r => by cases r <;> rfl, fun _ => rfl⟩
  simp only [SymState.toState_pc, sb_exitTest.res, E.eval, BinOp.eval, CmpOp.eval]
  change (if s.getReg .x16 == 0#64 then 4196#64 else 4100#64) + _ = _
  rw [hx16]; exact reloc_eq base 64 89 _ (by decide)

private structure WalkStateBase (tab : Nat) (l : Fin 4) (lf c st n : Nat) (x : Node) (s : MachineState) : Prop where
  regs : NodeRegs s .x28 .x29 .x30 x
  x5 : s.getReg .x5 = 0#64
  x11 : s.getReg .x11 = 64#64
  x12 : s.getReg .x12 = ADDR_HOUT
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0
  x16 : s.getReg .x16 = W n
  x25 : s.getReg .x25 = 1#64 <<< 33
  x27 : s.getReg .x27 = 135#64
  src : if c < (row91 l).plain then s.getReg .x10 = 0x1000#64 else s.getReg .x17 = pointerBase tab l c n

private theorem inner_step_body {im : Image} {base : Word} {tab : Nat} {l : Fin 4} {tr : Bool}
    {c st n tree lf : Nat} {v : S54F.Table} {x : Node} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (valid : Site tab l) (hlo : lf < 1024)
    (hcl : c < (row91 l).size) (height : st + (n + 1) = (row91 l).top c)
    (b : BuffersBase tab l tree c v s)
    (hp : s.pc = base + W (4 * 64))
    (hx4 : s.getReg .x4 = x4State l tr c (x4Plain l c))
    (w : WalkStateBase tab l lf c st (n + 1) x s) :
    SimRun im s (hQuery ((row91 l).query (address tree lf) v c st x))
      (if plainAt l c then 21 else 25)
      (fun t ans k => t.pc = base + W (4 * 44) ∧
        NodeRegs t .x28 .x29 .x30 (chainNodeOf ans) ∧
        t.getReg .x4 = x4State l tr c (x4Plain l c) ∧
        t.getReg .x5 = 0#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = ADDR_HOUT ∧
        t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st + 1) 0 ∧
        t.getReg .x16 = W n ∧ t.getReg .x25 = 1#64 <<< 33 ∧ t.getReg .x27 = 135#64 ∧
        (if c < (row91 l).plain then t.getReg .x10 = 0x1000#64
         else t.getReg .x17 = pointerBase tab l c n) ∧
        WalkFrame l c s t ∧
        k = ⟨if plainAt l c then 21 else 25, if plainAt l c then 153 else 157, 1, 1⟩) := by
  have cl22 : c < 22 := by rw [size_eq_21_add] at hcl; omega
  have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
  have rE := symRun_reloc sb_exitTest rfl (code_slice hc 64 1 (by decide)) s hp trivial
  let u0 := sb_exitTest.res.st.toState s (sb_exitTest.res.pc.eval s + ((base + W (4 * 64)) - 0x1000#64))
  have p0 : u0.pc = base + W (4 * 65) := by
    simp only [u0, SymState.toState_pc, sb_exitTest.res, E.eval, BinOp.eval, CmpOp.eval]
    change (if s.getReg .x16 == 0#64 then 4196#64 else 4100#64) + _ = _
    rw [w.x16]
    have hne : W (n + 1) ≠ 0#64 := ofNat_ne (by
      have := (row91 l).shape.2.2.1; unfold S54F.Row.top S54F.Row.width at height; omega) (by decide) (Nat.succ_ne_zero n)
    simp only [beq_iff_eq, if_neg hne]
    exact reloc_eq base 64 65 _ (by decide)
  have ru0 : ∀ r, u0.getReg r = s.getReg r := fun r => by cases r <;> rfl
  have rP := symRun_reloc sb_preAbs rfl (code_slice hc 65 4 (by decide)) u0 p0 trivial
  let u1 := sb_preAbs.res.st.toState u0 (sb_preAbs.res.pc.eval u0 + ((base + W (4 * 65)) - 0x1000#64))
  have r1k : RegsPreserved [.x6,.x7] s u1 := fun r hr =>
    (SymState.regsPreserved (clob := [.x6,.x7]) rfl u0 _ r hr).trans (ru0 r)
  have u1_6 : u1.getReg .x6 = (W (nodeHiBit x) <<< 40) ||| packHdr0 0 KIND_F_HT l lf c st 0 := by
    change (s.getReg .x30 <<< (40 : Nat)) ||| s.getReg .x13 = _
    rw [w.regs.2.2, w.x13]
  have stPre : ∃ u2 k2, k2 = (if plainAt l c then 0 else 4) ∧ Steps im u1 k2 k2 u2 ∧
      u2.pc = base + W (4 * 73) ∧ RegsPreserved ptrRegs s u2 ∧ (∀ a, u2.getMem a = s.getMem a) ∧
      u2.getReg .x10 = W (sourceAt (row91 l) c st) ∧
      u2.getReg .x6 = packHdr0 0 KIND_F_HT l lf c st (hiMaskOf (x :: siblings (row91 l) v c st)) ∧
      ((row91 l).plain ≤ c → u2.getReg .x17 = pointerBase tab l c n) := by
    by_cases hpl : c < (row91 l).plain
    · have p1 : u1.pc = base + W (4 * 73) := by
        simp only [u1, SymState.toState_pc, sb_preAbs.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if u0.getReg .x4 &&& 8#64 == 0#64 then 4128#64 else 4112#64) + _ = _
        rw [ru0, hx4, x4_and8 l tr c (x4Plain l c) (by omega) habP,
            show x4Plain l c = 0 by simp [x4Plain, plainAt, hpl]]
        exact reloc_eq base 65 73 _ (by decide)
      refine ⟨u1, 0, by simp [plainAt, hpl], Steps.refl _, p1, r1k.mono (by decide), fun _ => rfl, ?_, ?_, fun h => by omega⟩
      · rw [sourceAt, if_pos hpl]; exact (r1k .x10 (by decide)).trans (by simpa [hpl] using w.src)
      · rw [u1_6, BitVec.or_comm, siblings, if_pos hpl, show hiMaskOf [x] = nodeHiBit x by simp [hiMaskOf]]
        exact packHdr0_or_hiMask _ _ _ _ _ _ (by have := nodeHiBit_lt2 x; omega)
    · have p1 : u1.pc = base + W (4 * 69) := by
        simp only [u1, SymState.toState_pc, sb_preAbs.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if u0.getReg .x4 &&& 8#64 == 0#64 then 4128#64 else 4112#64) + _ = _
        rw [ru0, hx4, x4_and8 l tr c (x4Plain l c) (by omega) habP,
            show x4Plain l c = 8 by simp [x4Plain, plainAt, hpl]]
        exact reloc_eq base 65 69 _ (by decide)
      have lo : (row91 l).plain ≤ c := by omega
      obtain ⟨acc, load, dec⟩ := lookup_source_base l valid b.ro hcl lo height
      let a := sourceAt (row91 l) c st
      have hsrc : u1.getReg .x17 = pointerBase tab l c (n + 1) :=
        (r1k .x17 (by decide)).trans (by simpa [hpl] using w.src)
      let uz := (u1.setReg .x10 (W a)).setPC (u1.pc + 4)
      have slhu : Steps im u1 1 1 uz := by
        have hf : fetch im u1 = some (.base (.LHU .x10 .x17 0)) :=
          (CodeAt.fetch_at (code_slice hc 69 1 (by decide)) 0 0x0008d503#32 rfl u1 (by simpa using p1)).trans rfl
        have eq : ordinaryStep u1 (.base (.LHU .x10 .x17 0)) = some uz := by
          simp only [ordinaryStep, memoryArgumentsValid, memAccess, hsrc,
            show signExtend12 0 = 0#64 from rfl, BitVec.add_zero, acc, ↓reduceIte, execInstrBr]
          exact congrArg (fun q => some ((u1.setReg .x10 q).setPC (u1.pc + 4))) load
        exact Steps.step hf eq (Steps.refl _)
      have pz : uz.pc = base + W (4 * 70) := by
        change u1.pc + 4#64 = _; rw [p1, BitVec.add_assoc]; congr 1
      have rz : RegsPreserved ptrRegs u1 uz :=
        setReg_regsPreserved (clob := ptrRegs) (rd := .x10) (by decide) u1 (W a)
      let i := (row91 l).ix c st
      have early := (row91 l).earlier lo ((row91 l).top c - 1 - st)
      change i < (row91 l).m + 3 ∧ (row91 l).left i < c ∧ (¬ (row91 l).pad i → (row91 l).left i + 1 < c) at early
      have shape := (row91 l).shape.1
      have addr : uz.getReg .x10 + 18446744073709551608#64 = W (pairA i) := by
        change W (sourceAt (row91 l) c st) + _ = _
        rw [sourceAt, if_neg hpl, show (row91 l).ix c st = i from rfl]
        unfold W; rw [BitVec.ofNat_add, BitVec.add_assoc]
        exact BitVec.add_zero _
      have sz := symRun_reloc sb_ptrTail rfl (code_slice hc 70 3 (by decide)) uz pz (by
        simp only [Result.obligs, sb_ptrTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, addr, and_true]
        exact ofNat_valid (by unfold pairA; omega) (by unfold pairA; omega))
      let u2 := sb_ptrTail.res.st.toState uz (sb_ptrTail.res.pc.eval uz + ((base + W (4 * 70)) - 0x1000#64))
      have rt : RegsPreserved ptrRegs uz u2 := SymState.regsPreserved rfl uz _
      refine ⟨u2, 4, by simp [plainAt, hpl], slhu.trans sz,
        reloc_eq base 70 73 _ (by simp [sb_ptrTail.res, E.eval]; decide),
        ((r1k.mono (by decide)).trans rz (fun _ h => h) (fun _ h => h)).trans rt (fun _ h => h) (fun _ h => h),
        fun _ => rfl, rfl, ?_, fun _ => ?_⟩
      · have bits := (b.pairs i early.1).bits early.2.1
        have right : (if (row91 l).left i + 1 < c then ((row91 l).pair v i).2 else 0) = ((row91 l).pair v i).2 := by
          split
          · rfl
          next hbad => rw [S54F.Row.pair, if_pos (by by_contra hpa; exact hbad (early.2.2 hpa))]
        rw [right] at bits
        change uz.getReg .x6 ||| uz.getMem (uz.getReg .x10 + 18446744073709551608#64) = _
        have memz : ∀ q, uz.getMem q = s.getMem q := fun _ => rfl
        rw [addr, memz, bits, show uz.getReg .x6 = u1.getReg .x6 from rfl, u1_6,
            BitVec.or_comm _ (packHdr0 ..), BitVec.or_assoc, upper_step', siblings, if_neg hpl]
        exact packHdr0_or_hiMask _ _ _ _ _ _ ((hiMaskOf_lt_pow _).trans_le (by change 2^3 ≤ 2^24; decide))
      · change uz.getReg .x17 + 18446744073709551612#64 = _
        rw [show uz.getReg .x17 = pointerBase tab l c (n + 1) from hsrc, dec]
  obtain ⟨u2, k2, hk2, s2, pu2, r2, m2, u2_10, u2_6, u2_17⟩ := stPre
  have storeSlice : CodeAt im (base + W (4 * 73)) storeCode := by
    have h := code_slice hc 73 3 (by decide)
    rwa [show slice 73 3 = storeCode from rfl] at h
  have bd := sourceBounds (row91 l) c st
  obtain ⟨uw, sw, pw, rw, mw, w0, w2, w3⟩ :=
    walk_store storeSlice pu2 (by omega) bd.1 u2_10 u2_6 (nrKeep w.regs r2 (by decide))
  let a := sourceAt (row91 l) c st
  have unchanged (d : Nat) (hd : d = 8 ∨ 32 ≤ d ∧ d < 64) :
      uw.getMem (W (a + d)) = s.getMem (W (a + d)) := by
    unfold a
    rw [mw _ (ofNat_ne (by omega) (by omega) (by omega)) (ofNat_ne (by omega) (by omega) (by omega))
      (ofNat_ne (by omega) (by omega) (by omega)), m2]
  have w10 := (rw .x10).trans u2_10
  have w11 := (rw .x11).trans ((r2 _ (by decide)).trans w.x11)
  have w12 := (rw .x12).trans ((r2 _ (by decide)).trans w.x12)
  obtain ⟨treeMem, tail⟩ := tail_payload l b st
  have hq := walk_query l hlo w10 w11 w0 ((unchanged 8 (by omega)).trans treeMem) w2 w3 (v := v) (by
    intro i hi; rw [Nat.add_assoc, unchanged _ (by omega), ← Nat.add_assoc]; exact tail i hi)
  have ecallAt : CodeAt im (base + W (4 * 76)) [0x00000073#32] := code_slice hc 76 1 (by decide)
  have pw76 : uw.pc = base + W (4 * 76) := by
    rw [pw, BitVec.add_assoc]; congr 1
  have hf : fetch im uw = some (.base .ECALL) :=
    (CodeAt.fetch_at ecallAt 0 0x00000073#32 rfl uw (by simpa using pw76)).trans decode_ecall
  have hv := hashArgumentsValid_of uw _ ADDR_HOUT 1 w10 w11 w12 le_rfl
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact bd.1)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hh := SimRun.of_hash hf ((rw .x5).trans ((r2 _ (by decide)).trans w.x5)) hv hq
  refine ((SimRun.steps_then (((rE.trans rP).trans s2).trans sw) hh).then_steps_var (M := 12) ?_).conseq
    (by rw [hk2]; cases plainAt l c <;> decide) (fun _ _ _ e _ => e)
  rintro _ ans _ ⟨_, ⟨rfl, rfl⟩, _, rfl⟩ _
  let z := writeHash uw ans
  have pz : z.pc = base + W (4 * 77) := by
    rw [show z = writeHash uw ans by rfl, writeHash_pc, pw76, BitVec.add_assoc]; congr 1
  have out : HoutAt z ans := by
    have hw := writeHash_getMem_words uw ans; rw [w12] at hw
    intro i hi; interval_cases i; exacts [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  have rz (r : Reg) : z.getReg r = u2.getReg r := (writeHash_getReg _ _ _).trans (rw r)
  have rs : RegsPreserved ptrRegs s z := fun r hr => (rz r).trans (r2 r hr)
  have rPost := symRun_reloc sb_postHash rfl (code_slice hc 77 12 (by decide)) z pz (by
    simp only [Result.obligs, sb_postHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      (rs .x12 (by decide)).trans w.x12, ADDR_HOUT]
    decide)
  let t := sb_postHash.res.st.toState z (sb_postHash.res.pc.eval z + ((base + W (4 * 77)) - 0x1000#64))
  have rtk : RegsPreserved [.x6,.x13,.x16,.x28,.x29,.x30] z t := SymState.regsPreserved rfl z _
  have regs : RegsPreserved walkRegs s t := rs.trans rtk (by decide) (by decide)
  obtain ⟨e0, e1, e2⟩ := chainNodeOf_parts ans
  have a0 : z.getMem ADDR_HOUT = ans.extractLsb' 0 64 := out 0 (by decide)
  have a1 : z.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 := out 1 (by decide)
  have a2 : z.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 := out 2 (by decide)
  have one : ((row91 l).query (address tree lf) v c st x).blocks = 1 := by
    unfold S54F.Row.query; split <;> rfl
  refine ⟨12, 15, t, le_rfl, rPost.of_eq rfl rfl, reloc_eq base 77 44 _ (by simp [sb_postHash.res, E.eval]; decide), ?_,
    (regs .x4 (by decide)).trans hx4,
    (regs .x5 (by decide)).trans w.x5,
    (regs .x11 (by decide)).trans w.x11,
    (regs .x12 (by decide)).trans w.x12,
    ?_, ?_,
    (regs .x25 (by decide)).trans w.x25,
    (regs .x27 (by decide)).trans w.x27,
    ?_, ⟨regs, ?_⟩, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
      simp only [t, SymState.toState_getReg, sb_postHash.res, RegFile.get, E.eval, BinOp.eval,
        (rs .x12 (by decide)).trans w.x12, (rs .x27 (by decide)).trans w.x27, a0, a1, a2]
    exacts [e0.symm, e1.symm, e2.symm]
  · change z.getReg .x13 + z.getReg .x25 = _
    rw [(rs .x13 (by decide)).trans w.x13, (rs .x25 (by decide)).trans w.x25]
    exact packHdr0_add_step _ _ _ _ _ (by
      have := (row91 l).shape.2.2.1; unfold S54F.Row.top S54F.Row.width at height; omega)
  · change z.getReg .x16 + 18446744073709551615#64 = _
    rw [(rs .x16 (by decide)).trans w.x16]
    exact bv_add_neg_one (by
      have := (row91 l).shape.2.2.1; unfold S54F.Row.top S54F.Row.width at height; omega)
  · split
    next hpl => exact (rtk .x10 (by decide)).trans ((rz .x10).trans (u2_10.trans (by simp [sourceAt, hpl])))
    next hpl => exact (rtk .x17 (by decide)).trans ((rz .x17).trans (u2_17 (by omega)))
  · intro p hp
    have hz : z.getMem p = uw.getMem p := by
      have := hp.1
      apply writeHash_getMem_ne <;> rw [w12] <;> rintro rfl <;> revert this <;> decide
    change z.getMem p = s.getMem p
    rw [hz, mw, m2]
    all_goals
      have keep := hp.2 st; dsimp only at keep
      intro eq; have := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [hk2, one]; unfold ORACLE_QUERY_RISCV_CYCLES
    have he1 : sb_exitTest.res.steps = 1 := rfl
    have he2 : sb_exitTest.res.cycles = 1 := rfl
    have hp1 : sb_preAbs.res.steps = 4 := rfl
    have hp2 : sb_preAbs.res.cycles = 4 := rfl
    simp only [ExecCost.add, ExecCost.mk.injEq, he1, he2, hp1, hp2]
    cases plainAt l c <;> simp

/-! ### 5. Chain-end store & next-chain test: `lf_chain_done` (89) -> `lf_loop` (9) or return -/

private theorem saved_of_mem {dst c : Nat} {r : S54F.Row} {x : Node} {s u t : MachineState}
    (h : Saved dst r c s u x) (hm : ∀ a, t.getMem a = u.getMem a) : Saved dst r c s t x := by
  unfold Saved at h ⊢
  by_cases hlt : c < r.plain + 6
  · rw [if_pos hlt] at h ⊢
    exact ⟨fun a h1 h2 h3 => (hm a).trans (h.mem a h1 h2 h3),
      ⟨(hm _).trans h.low.1, (hm _).trans h.low.2⟩, (hm _).trans h.bits⟩
  · rw [if_neg hlt] at h ⊢
    exact ⟨fun a ha => (hm a).trans (h.mem a ha),
      ⟨(hm _).trans h.node.1, (hm _).trans h.node.2.1, (hm _).trans h.node.2.2⟩⟩

theorem chain_done_run {im : Image} {base : Word} {l : Fin 4} {tr : Bool}
    {src dst c : Nat} {x : Node} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (sp : Space src dst) (hcl : c < (row91 l).size)
    (hp : s.pc = base + W (4 * 89)) (hx4 : s.getReg .x4 = x4State l tr c (x4Plain l c))
    (x9 : s.getReg .x9 = W dst) (x22 : s.getReg .x22 = 0x3600#64)
    (nd : NodeRegs s .x28 .x29 .x30 x) :
    ∃ t k cyc, k ≤ 29 ∧ cyc ≤ 32 ∧ Steps im s k cyc t ∧
      t.pc = (if c + 1 < (row91 l).size then base + W (4 * 9) else s.getReg .x1 &&& ~~~1#64) ∧
      (c + 1 < (row91 l).size → t.getReg .x4 = x4State l tr (c + 1) (x4Plain l c)) ∧
      RegsPreserved setupClob s t ∧ Saved dst (row91 l) c s t x := by
  have cl22 : c < 22 := by rw [size_eq_21_add] at hcl; omega
  have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
  have rD := symRun_reloc sb_doneTest rfl (code_slice hc 89 4 (by decide)) s hp trivial
  let u0 := sb_doneTest.res.st.toState s (sb_doneTest.res.pc.eval s + ((base + W (4 * 89)) - 0x1000#64))
  have r0k : RegsPreserved [.x6,.x7,.x13] s u0 := SymState.regsPreserved rfl s _
  have u0_13 : u0.getReg .x13 = W c := by
    change s.getReg .x4 >>> (4 : Nat) = W c; rw [hx4]; exact x4_srli4 l tr c (x4Plain l c) (by omega) habP
  have u0_6 : u0.getReg .x6 = W (l.val % 2) := by
    change s.getReg .x4 &&& 1#64 = W (l.val % 2); rw [hx4]; exact x4_and1 l tr c (x4Plain l c) (by omega) habP
  have hp6 : (row91 l).plain + 6 = 18 + l.val % 2 := by rw [plain_eq_12_add]; omega
  have u0_7 : u0.getReg .x7 = W ((row91 l).plain + 6) := by
    change (s.getReg .x4 &&& 1#64) + 18#64 = _
    rw [hx4, x4_and1 l tr c (x4Plain l c) (by omega) habP, hp6, bv_ofNat_add]; congr 1; omega
  have hge : ((u0.getReg .x13).ult (u0.getReg .x7)) = decide (c < (row91 l).plain + 6) := by
    rw [u0_13, u0_7, BitVec.ult]; unfold W
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by rw [hp6]; omega)]
  have finish {u : MachineState} (pu : u.pc = base + W (4 * 122))
      (ux4 : u.getReg .x4 = x4State l tr c (x4Plain l c))
      (ru : RegsPreserved setupClob s u)
      (sv : Saved dst (row91 l) c s u x) :
      ∃ t k, k ≤ 6 ∧ Steps im u k k t ∧
        t.pc = (if c + 1 < (row91 l).size then base + W (4 * 9) else s.getReg .x1 &&& ~~~1#64) ∧
        (c + 1 < (row91 l).size → t.getReg .x4 = x4State l tr (c + 1) (x4Plain l c)) ∧
        RegsPreserved setupClob s t ∧ Saved dst (row91 l) c s t x := by
    have rN := symRun_reloc sb_nextC rfl (code_slice hc 122 5 (by decide)) u pu trivial
    let v := sb_nextC.res.st.toState u (sb_nextC.res.pc.eval u + ((base + W (4 * 122)) - 0x1000#64))
    have rvk : RegsPreserved [.x4,.x6,.x7,.x13] u v := SymState.regsPreserved rfl u _
    have v4 : v.getReg .x4 = x4State l tr (c + 1) (x4Plain l c) := by
      change u.getReg .x4 + 16#64 = _; rw [ux4]; exact x4_add16 l tr c (x4Plain l c)
    have v13 : v.getReg .x13 = W (c + 1) := by
      change (u.getReg .x4 + 16#64) >>> (4 : Nat) = _
      rw [ux4, x4_add16]; exact x4_srli4 l tr (c + 1) (x4Plain l c) (by omega) habP
    have v7 : v.getReg .x7 = W (row91 l).size := by
      change ((u.getReg .x4 + 16#64) &&& 1#64) + 21#64 = _
      rw [ux4, x4_add16, x4_and1 l tr (c + 1) (x4Plain l c) (by omega) habP, size_eq_21_add, bv_ofNat_add]
      congr 1; omega
    have hlt : (v.getReg .x13).ult (v.getReg .x7) = decide (c + 1 < (row91 l).size) := by
      rw [v13, v7, BitVec.ult]; unfold W
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by rw [size_eq_21_add]; omega)]
    by_cases hmore : c + 1 < (row91 l).size
    · have pv : v.pc = base + W (4 * 9) := by
        simp only [v, SymState.toState_pc, sb_nextC.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if (v.getReg .x13).ult (v.getReg .x7) then _ else 4116#64) + _ = _
        rw [hlt, decide_eq_true hmore]
        exact reloc_eq base 122 9 _ (by decide)
      refine ⟨v, 5, by decide, rN.of_eq rfl rfl, by rw [if_pos hmore]; exact pv, fun _ => v4,
        ru.trans (rvk.mono (by decide)) (fun _ h => h) (fun _ h => h),
        saved_of_mem sv (SymState.memEq_of_nil rfl u _)⟩
    · have pv : v.pc = base + W (4 * 127) := by
        simp only [v, SymState.toState_pc, sb_nextC.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if (v.getReg .x13).ult (v.getReg .x7) then _ else 4116#64) + _ = _
        rw [hlt, decide_eq_false hmore]
        exact reloc_eq base 122 127 _ (by decide)
      have retSlice := code_slice hc 127 1 (by decide)
      have rt := Steps.of_ret (show CodeAt im (base + W (4 * 127)) [0x00008067#32] from retSlice) 0 rfl v (by simpa using pv)
      refine ⟨_, 6, le_rfl, (rN.trans rt).of_eq rfl rfl, ?_, fun h => absurd h hmore,
        ru.trans (rvk.mono (by decide)) (fun _ h => h) (fun _ h => h),
        saved_of_mem sv (fun a => SymState.memEq_of_nil rfl u _ a)⟩
      rw [if_neg hmore]; change v.getReg .x1 &&& ~~~1#64 = _
      rw [rvk .x1 (by decide), ru .x1 (by decide)]
  by_cases early : c < (row91 l).plain + 6
  · have p0 : u0.pc = base + W (4 * 93) := by
      simp only [u0, SymState.toState_pc, sb_doneTest.res, E.eval, BinOp.eval, CmpOp.eval]
      change (if !((u0.getReg .x13).ult (u0.getReg .x7)) then 4196#64 else 4112#64) + _ = _
      rw [hge, decide_eq_true early]; exact reloc_eq base 89 93 _ (by decide)
    have rPP := symRun_reloc sb_pairPrep rfl (code_slice hc 93 9 (by decide)) u0 p0 trivial
    let u1 := sb_pairPrep.res.st.toState u0 (sb_pairPrep.res.pc.eval u0 + ((base + W (4 * 93)) - 0x1000#64))
    have r1k : RegsPreserved [.x6,.x7,.x13] u0 u1 := SymState.regsPreserved rfl u0 _
    have r01 : RegsPreserved setupClob s u1 :=
      (r0k.mono (by decide)).trans (r1k.mono (by decide)) (fun _ h => h) (fun _ h => h)
    obtain ⟨hpi, hmi⟩ := x4_slot_eq l tr c early
    have hlt20 := x4_slot_lt l tr c early
    let slot := (W c + ((x4State l tr c (x4Plain l c) >>> (3 : Nat)) &&& W (l.val % 2))).toNat
    have hi : pairIndex (row91 l) c < 10 := by omega
    have hptr : u1.getReg .x6 = W (pairA (pairIndex (row91 l) c)) := by
      change u0.getReg .x22 + ((u0.getReg .x13 + ((u0.getReg .x4 >>> (3 : Nat)) &&& u0.getReg .x6)) >>> (1 : Nat)) * 72#64 = _
      rw [(r0k .x22 (by decide)).trans x22, u0_13, (r0k .x4 (by decide)).trans hx4, u0_6]
      exact x4_slot_ptr l tr c early
    have hmem : u1.getReg .x7 = W (memberIndex (row91 l) c) := by
      change (u0.getReg .x13 + ((u0.getReg .x4 >>> (3 : Nat)) &&& u0.getReg .x6)) &&& 1#64 = _
      rw [u0_13, (r0k .x4 (by decide)).trans hx4, u0_6]
      exact x4_slot_mem l tr c early
    by_cases hleft : memberIndex (row91 l) c = 0
    · have p1 : u1.pc = base + W (4 * 102) := by
        simp only [u1, SymState.toState_pc, sb_pairPrep.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if u1.getReg .x7 != 0#64 then 4152#64 else 4132#64) + _ = _
        rw [hmem, hleft]; exact reloc_eq base 93 102 _ (by decide)
      have hmemB : MEMORY_BYTES = 2 ^ 24 := rfl
      have hpA8 : pairA (pairIndex (row91 l) c) % 8 = 0 := by unfold pairA; omega
      have hpAhi : pairA (pairIndex (row91 l) c) + 64 ≤ MEMORY_BYTES := by unfold pairA MEMORY_BYTES; omega
      have rL := symRun_reloc sb_pairLeft rfl (code_slice hc 102 5 (by decide)) u1 p1 (by
        simp only [Result.obligs, sb_pairLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BitVec.add_zero, hptr, bv_ofNat_add, and_true]
        exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega),
          ofNat_valid (by omega) (by omega)⟩)
      let u2 := sb_pairLeft.res.st.toState u1 (sb_pairLeft.res.pc.eval u1 + ((base + W (4 * 102)) - 0x1000#64))
      have r2k : RegsPreserved [.x30] u1 u2 := SymState.regsPreserved rfl u1 _
      let pA := pairA (pairIndex (row91 l) c)
      have hmL : ∀ q : Word, u2.getMem q =
          if q = W pA then (u1.getReg .x30 <<< (41 : Nat))
          else if q = W (pA + 48) then u1.getReg .x29
          else if q = W (pA + 40) then u1.getReg .x28
          else u1.getMem q := by
        intro q
        simp only [u2, SymState.toState_getMem,
          show sb_pairLeft.res.st.mem = [({ base := some (E.reg .x6), off := 0#64 }, E.bin .sll (E.reg .x30) (E.c 41#64)),
            ({ base := some (E.reg .x6), off := 48#64 }, E.reg .x29),
            ({ base := some (E.reg .x6), off := 40#64 }, E.reg .x28)] from rfl,
          memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hptr]
        rw [show W pA + 48#64 = W (pA + 48) from bv_ofNat_add _ _,
            show W pA + 40#64 = W (pA + 40) from bv_ofNat_add _ _]
        rfl
      have sv : Saved dst (row91 l) c s u2 x := by
        rw [Saved, if_pos early, hleft]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha hb hd
          rw [hmL]
          have ne0 : a ≠ W pA := fun eq => ha (by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)])
          have ne48 : a ≠ W (pA + 48) := fun eq => hd (by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)])
          have ne40 : a ≠ W (pA + 40) := fun eq => hb (by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)])
          simp only [ne0, ne48, ne40, ↓reduceIte]; rfl
        · rw [lowAt, show pairA (pairIndex (row91 l) c) + 40 + 16 * 0 = pA + 40 by omega,
              show pA + 40 + 8 = pA + 48 by omega, hmL, hmL]
          have ne40_0 := ofNat_ne (a := pA + 40) (b := pA) (by omega) (by omega) (by omega)
          have ne40_48 := ofNat_ne (a := pA + 40) (b := pA + 48) (by omega) (by omega) (by omega)
          have ne48_0 := ofNat_ne (a := pA + 48) (b := pA) (by omega) (by omega) (by omega)
          simp only [ne40_0, ne40_48, ne48_0, ↓reduceIte]
          exact ⟨(r1k .x28 (by decide)).trans ((r0k .x28 (by decide)).trans nd.1),
            (r1k .x29 (by decide)).trans ((r0k .x29 (by decide)).trans nd.2.1)⟩
        · rw [hmL, if_pos rfl, (r1k .x30 (by decide)).trans ((r0k .x30 (by decide)).trans nd.2.2), if_pos rfl]
      obtain ⟨t, k, hk, st, pt, hx4', rt, sv'⟩ := finish (reloc_eq base 102 122 _ (by simp [sb_pairLeft.res, E.eval]; decide))
        ((r2k .x4 (by decide)).trans ((r1k .x4 (by decide)).trans ((r0k .x4 (by decide)).trans hx4)))
        (r01.trans (r2k.mono (by decide)) (fun _ h => h) (fun _ h => h)) sv
      exact ⟨t, 4 + 9 + 5 + k, 4 + 12 + 5 + k, by omega, by omega,
        (((rD.trans rPP).trans rL).trans st).of_eq
          (by have : sb_doneTest.res.steps = 4 := rfl
              have : sb_pairPrep.res.steps = 9 := rfl
              have : sb_pairLeft.res.steps = 5 := rfl
              omega)
          (by have : sb_doneTest.res.cycles = 4 := rfl
              have : sb_pairPrep.res.cycles = 12 := rfl
              have : sb_pairLeft.res.cycles = 5 := rfl
              omega),
        pt, hx4', rt, sv'⟩
    · have h1 : memberIndex (row91 l) c = 1 := by
        have := (show memberIndex (row91 l) c < 2 by unfold memberIndex; split <;> omega); omega
      have p1 : u1.pc = base + W (4 * 107) := by
        simp only [u1, SymState.toState_pc, sb_pairPrep.res, E.eval, BinOp.eval, CmpOp.eval]
        change (if u1.getReg .x7 != 0#64 then 4152#64 else 4132#64) + _ = _
        rw [hmem, h1]; exact reloc_eq base 93 107 _ (by decide)
      have hmemB : MEMORY_BYTES = 2 ^ 24 := rfl
      have hpA8 : pairA (pairIndex (row91 l) c) % 8 = 0 := by unfold pairA; omega
      have hpAhi : pairA (pairIndex (row91 l) c) + 72 ≤ MEMORY_BYTES := by unfold pairA MEMORY_BYTES; omega
      have rR := symRun_reloc sb_pairRight rfl (code_slice hc 107 7 (by decide)) u1 p1 (by
        simp only [Result.obligs, sb_pairRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BitVec.add_zero, hptr, bv_ofNat_add, and_true]
        exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega),
          ofNat_valid (by omega) (by omega)⟩)
      let u2 := sb_pairRight.res.st.toState u1 (sb_pairRight.res.pc.eval u1 + ((base + W (4 * 107)) - 0x1000#64))
      have r2k : RegsPreserved [.x7,.x30] u1 u2 := SymState.regsPreserved rfl u1 _
      let pA := pairA (pairIndex (row91 l) c)
      have hmR : ∀ q : Word, u2.getMem q =
          if q = W pA then (u1.getReg .x30 <<< (42 : Nat)) ||| u1.getMem (W pA)
          else if q = W (pA + 64) then u1.getReg .x29
          else if q = W (pA + 56) then u1.getReg .x28
          else u1.getMem q := by
        intro q
        simp only [u2, SymState.toState_getMem,
          show sb_pairRight.res.st.mem = [({ base := some (E.reg .x6), off := 0#64 },
              E.bin .or (E.bin .sll (E.reg .x30) (E.c 42#64)) (E.reg .x6).ld),
            ({ base := some (E.reg .x6), off := 64#64 }, E.reg .x29),
            ({ base := some (E.reg .x6), off := 56#64 }, E.reg .x28)] from rfl,
          memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero, hptr]
        rw [show W pA + 64#64 = W (pA + 64) from bv_ofNat_add _ _,
            show W pA + 56#64 = W (pA + 56) from bv_ofNat_add _ _]
        rfl
      have sv : Saved dst (row91 l) c s u2 x := by
        rw [Saved, if_pos early, h1]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha hb hd
          rw [hmR]
          have ne0 : a ≠ W pA := fun eq => ha (by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)])
          have ne64 : a ≠ W (pA + 64) := fun eq => hd (by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)])
          have ne56 : a ≠ W (pA + 56) := fun eq => hb (by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)])
          simp only [ne0, ne64, ne56, ↓reduceIte]; rfl
        · rw [lowAt, show pairA (pairIndex (row91 l) c) + 40 + 16 * 1 = pA + 56 by omega,
              show pA + 56 + 8 = pA + 64 by omega, hmR, hmR]
          have ne56_0 := ofNat_ne (a := pA + 56) (b := pA) (by omega) (by omega) (by omega)
          have ne56_64 := ofNat_ne (a := pA + 56) (b := pA + 64) (by omega) (by omega) (by omega)
          have ne64_0 := ofNat_ne (a := pA + 64) (b := pA) (by omega) (by omega) (by omega)
          simp only [ne56_0, ne56_64, ne64_0, ↓reduceIte]
          exact ⟨(r1k .x28 (by decide)).trans ((r0k .x28 (by decide)).trans nd.1),
            (r1k .x29 (by decide)).trans ((r0k .x29 (by decide)).trans nd.2.1)⟩
        · rw [hmR, if_pos rfl, (r1k .x30 (by decide)).trans ((r0k .x30 (by decide)).trans nd.2.2), if_neg Nat.one_ne_zero]; rfl
      obtain ⟨t, k, hk, st, pt, hx4', rt, sv'⟩ := finish (reloc_eq base 107 122 _ (by simp [sb_pairRight.res, E.eval]; decide))
        ((r2k .x4 (by decide)).trans ((r1k .x4 (by decide)).trans ((r0k .x4 (by decide)).trans hx4)))
        (r01.trans (r2k.mono (by decide)) (fun _ h => h) (fun _ h => h)) sv
      exact ⟨t, 4 + 9 + 7 + k, 4 + 12 + 7 + k, by omega, by omega,
        (((rD.trans rPP).trans rR).trans st).of_eq
          (by have : sb_doneTest.res.steps = 4 := rfl
              have : sb_pairPrep.res.steps = 9 := rfl
              have : sb_pairRight.res.steps = 7 := rfl
              omega)
          (by have : sb_doneTest.res.cycles = 4 := rfl
              have : sb_pairPrep.res.cycles = 12 := rfl
              have : sb_pairRight.res.cycles = 7 := rfl
              omega),
        pt, hx4', rt, sv'⟩
  · have p0 : u0.pc = base + W (4 * 114) := by
      simp only [u0, SymState.toState_pc, sb_doneTest.res, E.eval, BinOp.eval, CmpOp.eval]
      change (if !((u0.getReg .x13).ult (u0.getReg .x7)) then 4196#64 else 4112#64) + _ = _
      rw [hge, decide_eq_false early]; exact reloc_eq base 89 114 _ (by decide)
    let ri := c - ((row91 l).plain + 6)
    have hri : ri < 3 := by change c - ((row91 l).plain + 6) < 3; rw [size_eq_21_add] at hcl; rw [hp6]; omega
    have haddr : u0.getReg .x9 + (((u0.getReg .x13 - u0.getReg .x7) <<< (4 : Nat)) +
        ((u0.getReg .x13 - u0.getReg .x7) <<< (3 : Nat))) = W (dst + 24 * ri) := by
      rw [(r0k .x9 (by decide)).trans x9, u0_13, u0_7]
      have hsub : W c - W ((row91 l).plain + 6) = W ri := by
        have hc_eq : c = (row91 l).plain + 6 + ri := by omega
        rw [hc_eq]; unfold W; rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
      rw [hsub]
      interval_cases ri
      · change W dst + W 0 = W (dst + 0); exact (BitVec.ofNat_add _ _).symm
      · change W dst + W 24 = W (dst + 24); exact (BitVec.ofNat_add _ _).symm
      · change W dst + W 48 = W (dst + 48); exact (BitVec.ofNat_add _ _).symm
    have h8 := sp.dst8; have hhi := sp.dstHi
    have hTaddr : E.eval u0 (E.bin .add (E.reg .x9)
        (E.bin .add (E.bin .sll (E.bin .sub (E.reg .x13) (E.reg .x7)) (E.c 4#64))
          (E.bin .sll (E.bin .sub (E.reg .x13) (E.reg .x7)) (E.c 3#64)))) = W (dst + 24 * ri) := by
      simp only [E.eval, BinOp.eval, show (4#64 : Word).toNat % 64 = 4 from rfl,
        show (3#64 : Word).toNat % 64 = 3 from rfl]
      exact haddr
    have rT := symRun_reloc sb_tail rfl (code_slice hc 114 8 (by decide)) u0 p0 (by
      simp only [Result.obligs, sb_tail.res, Oblig.all, Oblig.holds, Addr.eval, BitVec.add_zero,
        hTaddr, bv_ofNat_add, and_true]
      exact ⟨ofNat_valid (by omega) (by omega), ofNat_valid (by omega) (by omega),
        ofNat_valid (by omega) (by omega)⟩)
    let u2 := sb_tail.res.st.toState u0 (sb_tail.res.pc.eval u0 + ((base + W (4 * 114)) - 0x1000#64))
    have r2k : RegsPreserved [.x6,.x7] u0 u2 := SymState.regsPreserved rfl u0 _
    have hmT : ∀ q : Word, u2.getMem q =
        if q = W (dst + 24 * ri + 16) then u0.getReg .x30
        else if q = W (dst + 24 * ri + 8) then u0.getReg .x29
        else if q = W (dst + 24 * ri) then u0.getReg .x28
        else u0.getMem q := by
      intro q
      let eB := E.bin .add (E.reg .x9)
        (E.bin .add (E.bin .sll (E.bin .sub (E.reg .x13) (E.reg .x7)) (E.c 4#64))
          (E.bin .sll (E.bin .sub (E.reg .x13) (E.reg .x7)) (E.c 3#64)))
      simp only [u2, SymState.toState_getMem,
        show sb_tail.res.st.mem = [({ base := some eB, off := 16#64 }, E.reg .x30),
          ({ base := some eB, off := 8#64 }, E.reg .x29),
          ({ base := some eB, off := 0#64 }, E.reg .x28)] from rfl,
        memEval, Addr.eval, BitVec.add_zero, show E.eval u0 eB = W (dst + 24 * ri) from hTaddr,
        show E.eval u0 (E.reg .x30) = u0.getReg .x30 from rfl,
        show E.eval u0 (E.reg .x29) = u0.getReg .x29 from rfl,
        show E.eval u0 (E.reg .x28) = u0.getReg .x28 from rfl]
      rw [show W (dst + 24 * ri) + 16#64 = W (dst + 24 * ri + 16) from bv_ofNat_add _ _,
          show W (dst + 24 * ri) + 8#64 = W (dst + 24 * ri + 8) from bv_ofNat_add _ _]
    have sv : Saved dst (row91 l) c s u2 x := by
      rw [Saved, if_neg early]
      refine ⟨?_, ?_⟩
      · intro a ha
        rw [hmT]
        have n16 : a ≠ W (dst + 24 * ri + 16) := fun eq => by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
        have n8 : a ≠ W (dst + 24 * ri + 8) := fun eq => by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
        have n0 : a ≠ W (dst + 24 * ri) := fun eq => by rw [eq, W, bv_ofNat_toNat_of_lt (by omega)] at ha; omega
        simp only [n16, n8, n0, ↓reduceIte]; rfl
      · have ne8 := ofNat_ne (a := dst + 24 * ri + 8) (b := dst + 24 * ri) (by omega) (by omega) (by omega)
        have ne16a := ofNat_ne (a := dst + 24 * ri + 16) (b := dst + 24 * ri) (by omega) (by omega) (by omega)
        have ne16b := ofNat_ne (a := dst + 24 * ri + 16) (b := dst + 24 * ri + 8) (by omega) (by omega) (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rw [hmT, if_neg ne16a.symm, if_neg ne8.symm, if_pos rfl]; exact (r0k .x28 (by decide)).trans nd.1
        · rw [bv_ofNat_add, hmT, if_neg ne16b.symm, if_pos rfl]; exact (r0k .x29 (by decide)).trans nd.2.1
        · rw [bv_ofNat_add, hmT, if_pos rfl]; exact (r0k .x30 (by decide)).trans nd.2.2
    obtain ⟨t, k, hk, st, pt, hx4', rt, sv'⟩ := finish (reloc_eq base 114 122 _ (by simp [sb_tail.res, E.eval]; decide))
      ((r2k .x4 (by decide)).trans ((r0k .x4 (by decide)).trans hx4))
      ((r0k.mono (by decide)).trans (r2k.mono (by decide)) (fun _ h => h) (fun _ h => h)) sv
    exact ⟨t, 4 + 8 + k, 4 + 8 + k, by omega, by omega,
      ((rD.trans rT).trans st).of_eq
        (by have : sb_doneTest.res.steps = 4 := rfl
            have : sb_tail.res.steps = 8 := rfl
            omega)
        (by have : sb_doneTest.res.cycles = 4 := rfl
            have : sb_tail.res.cycles = 8 := rfl
            omega),
      pt, hx4', rt, sv'⟩

/-! ### 6. Cost bounds -/

def unifiedInnerSteps (tr plain : Bool) : Nat :=
  (if tr then 15 else 2) + (if plain then 21 else 25)
def unifiedInnerCycles (tr plain : Bool) : Nat :=
  (if tr then 15 else 2) + (if plain then 153 else 157)
def unifiedChainSteps (l : Fin 4) (tr : Bool) (c : Nat) : Nat :=
  31 + (row91 l).top c * unifiedInnerSteps tr (plainAt l c) + (if tr then 15 else 2) + 1 + 29
def unifiedChainCycles (l : Fin 4) (tr : Bool) (c : Nat) : Nat :=
  34 + (row91 l).top c * unifiedInnerCycles tr (plainAt l c) + (if tr then 15 else 2) + 1 + 32

def unifiedRowSteps (l : Fin 4) (tr : Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | c, rem + 1 => unifiedChainSteps l tr c + unifiedRowSteps l tr (c + 1) rem
def unifiedRowCycles (l : Fin 4) (tr : Bool) : Nat → Nat → Nat
  | _, 0 => 0
  | c, rem + 1 => unifiedChainCycles l tr c + unifiedRowCycles l tr (c + 1) rem
def unifiedRowCalls (l : Fin 4) : Nat → Nat → Nat
  | _, 0 => 0
  | c, rem + 1 => (row91 l).top c + unifiedRowCalls l (c + 1) rem
def unifiedLeafSteps (l : Fin 4) (tr : Bool) : Nat :=
  2 + unifiedRowSteps l tr 0 (row91 l).size
def unifiedLeafCycles (l : Fin 4) (tr : Bool) : Nat :=
  2 + unifiedRowCycles l tr 0 (row91 l).size

private theorem unifiedRowCalls_eq (l : Fin 4) :
    unifiedRowCalls l 0 (row91 l).size = (Trace.Compact.plainPrice l (row91 l).size).calls := by
  fin_cases l <;> decide +kernel

private theorem trace_price_calls_eq (l : Fin 4) (lf : Nat) :
    (Trace.Compact.price l (Trace.first l lf) (row91 l).size).calls =
      (Trace.Compact.plainPrice l (row91 l).size).calls := by
  simp [Trace.Compact.price, Trace.Compact.bodyPrice, Trace.Compact.plainPrice, ExecCost.add]

/-! ### 7. Forward `runM` bridge -/

def runFrom (r : S54F.Row) (a : S54F.Address) (x : S54F.Sends) :
    Nat → Nat → S54F.Table → OracleComp HashSpec S54F.Table
  | _, 0, v => pure v
  | c, rem + 1, v => do
    let t ← r.walkM a v c (r.top c) (r.start r.top c) (x c)
    runFrom r a x (c + 1) rem (Function.update v c t)

private theorem runFrom_succ_right (r : S54F.Row) (a : S54F.Address) (x : S54F.Sends) :
    ∀ rem c v, runFrom r a x c (rem + 1) v = do
      let v' ← runFrom r a x c rem v
      let t ← r.walkM a v' (c + rem) (r.top (c + rem)) (r.start r.top (c + rem)) (x (c + rem))
      pure (Function.update v' (c + rem) t)
  | 0, c, v => by simp [runFrom]
  | rem + 1, c, v => by
    simp only [runFrom, bind_assoc, show c + (rem + 1) = (c + 1) + rem by omega]
    congr 1; funext t
    exact runFrom_succ_right r a x rem (c + 1) (Function.update v c t)

private theorem runM_eq_runFrom (r : S54F.Row) (a : S54F.Address) (x : S54F.Sends) :
    ∀ n, r.runM a r.top x n = runFrom r a x 0 n (fun _ _ => 0)
  | 0 => rfl
  | n + 1 => by
    rw [S54F.Row.runM, runFrom_succ_right, Nat.zero_add, runM_eq_runFrom r a x n]

/-! ### 8. Inner loop inductions -/

private theorem walkState_of_keep {tab : Nat} {l : Fin 4} {lf c st n : Nat}
    {z : Node} {s t : MachineState} {rs : List Reg}
    (w : WalkStateBase tab l lf c st n z s) (r : RegsPreserved rs s t)
    (h5 : .x5 ∉ rs) (h10 : .x10 ∉ rs) (h11 : .x11 ∉ rs) (h12 : .x12 ∉ rs)
    (h13 : .x13 ∉ rs) (h16 : .x16 ∉ rs) (h17 : .x17 ∉ rs) (h25 : .x25 ∉ rs)
    (h27 : .x27 ∉ rs) (h28 : .x28 ∉ rs) (h29 : .x29 ∉ rs) (h30 : .x30 ∉ rs) :
    WalkStateBase tab l lf c st n z t :=
  ⟨⟨(r .x28 h28).trans w.regs.1, (r .x29 h29).trans w.regs.2.1, (r .x30 h30).trans w.regs.2.2⟩,
    (r .x5 h5).trans w.x5, (r .x11 h11).trans w.x11, (r .x12 h12).trans w.x12,
    (r .x13 h13).trans w.x13, (r .x16 h16).trans w.x16, (r .x25 h25).trans w.x25,
    (r .x27 h27).trans w.x27, by rw [r .x10 h10, r .x17 h17]; exact w.src⟩

private theorem bufs_of_mem {tab : Nat} {l : Fin 4} {tree c : Nat} {v : S54F.Table}
    {s t : MachineState} (b : BuffersBase tab l tree c v s) (hm : ∀ a, t.getMem a = s.getMem a) :
    BuffersBase tab l tree c v t :=
  ⟨fun i hi => (hm _).trans (b.ro i hi), (hm _).trans b.treeWord,
    fun h i hi => (hm _).trans (b.zeros h i hi),
    fun i hi => let p := b.pairs i hi
      ⟨(hm _).trans p.treeWord,
        fun h => ⟨(hm _).trans (p.fst h).1, (hm _).trans (p.fst h).2⟩,
        fun h => ⟨(hm _).trans (p.snd h).1, (hm _).trans (p.snd h).2⟩,
        fun h => (hm _).trans (p.bits h)⟩⟩

private theorem gen_of_regs_mem {tab : Nat} {l : Fin 4} {tree lf src dst c : Nat}
    {x : S54F.Sends} {v : S54F.Table} {s t : MachineState} {rs : List Reg}
    (g : GenAtBase tab l tree lf src dst x c v s) (r : RegsPreserved rs s t)
    (hm : ∀ a, t.getMem a = s.getMem a)
    (h5 : .x5 ∉ rs) (h9 : .x9 ∉ rs) (h11 : .x11 ∉ rs) (h12 : .x12 ∉ rs)
    (h21 : .x21 ∉ rs) (h22 : .x22 ∉ rs) (h23 : .x23 ∉ rs) (h24 : .x24 ∉ rs)
    (h25 : .x25 ∉ rs) (h26 : .x26 ∉ rs) (h27 : .x27 ∉ rs) :
    GenAtBase tab l tree lf src dst x c v t :=
  ⟨fun j hj => let q := g.inputs j hj; ⟨(hm _).trans q.1, (hm _).trans q.2.1, (hm _).trans q.2.2⟩,
    bufs_of_mem g.bufs hm, fun j hj => (hm _).trans (g.zeros j hj),
    fun j hj => let q := g.outs j hj; ⟨(hm _).trans q.1, (hm _).trans q.2.1, (hm _).trans q.2.2⟩,
    (r .x5 h5).trans g.x5, (r .x9 h9).trans g.x9, (r .x11 h11).trans g.x11,
    (r .x12 h12).trans g.x12, (r .x21 h21).trans g.x21, (r .x22 h22).trans g.x22,
    (r .x23 h23).trans g.x23, (r .x24 h24).trans g.x24, (r .x25 h25).trans g.x25,
    (r .x26 h26).trans g.x26, (r .x27 h27).trans g.x27⟩

theorem inner_loop_plain {im : Image} {base : Word} {tab : Nat} {l : Fin 4}
    {c st n tree lf : Nat} {v : S54F.Table} {x : Node} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (valid : Site tab l) (hlo : lf < 1024)
    (hcl : c < (row91 l).size) (height : st + n = (row91 l).top c)
    (b : BuffersBase tab l tree c v s)
    (hp : s.pc = base + W (4 * 44))
    (hx4 : s.getReg .x4 = x4State l false c (x4Plain l c))
    (w : WalkStateBase tab l lf c st n x s) :
    SimRun im s ((row91 l).walkM (address tree lf) v c n st x)
      (n * unifiedInnerSteps false (plainAt l c) + 3)
      (fun t a k => t.pc = base + W (4 * 89) ∧
        NodeRegs t .x28 .x29 .x30 (a ((row91 l).top c)) ∧
        t.getReg .x4 = x4State l false c (x4Plain l c) ∧
        WalkFrame l c s t ∧
        k.steps ≤ n * unifiedInnerSteps false (plainAt l c) + 3 ∧
        k.cycles ≤ n * unifiedInnerCycles false (plainAt l c) + 3 ∧
        k.calls = n ∧ k.blocks = n) := by
  have cl22 : c < 22 := by rw [size_eq_21_add] at hcl; omega
  have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
  induction n generalizing st x s with
  | zero =>
    obtain ⟨u, su, pu, ru, mu⟩ := trace_hook_plain hc (by omega) habP hp hx4
    obtain ⟨t, st0, pt, rt, mt⟩ := inner_exit hc pu ((ru .x16 (by decide)).trans w.x16)
    have rAll : RegsPreserved [.x6] s t := fun r hr => (rt r).trans (ru r hr)
    have wf : WalkFrame l c s t := ⟨rAll.mono (by decide), fun a _ => (mt a).trans (mu a)⟩
    have nd : NodeRegs t .x28 .x29 .x30 x :=
      ⟨(rAll .x28 (by decide)).trans w.regs.1, (rAll .x29 (by decide)).trans w.regs.2.1,
        (rAll .x30 (by decide)).trans w.regs.2.2⟩
    rw [S54F.Row.walkM]
    refine (SimRun.of_steps_val (fun _ : Nat => x) (su.trans st0)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    exact ⟨pt, nd, (rAll .x4 (by decide)).trans hx4, wf, by simp, by simp, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨u, su, pu, ru, mu⟩ := trace_hook_plain hc (by omega) habP hp hx4
    have bu : BuffersBase tab l tree c v u := bufs_of_mem b mu
    have wu : WalkStateBase tab l lf c st (n + 1) x u :=
      walkState_of_keep w ru (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have step := inner_step_body hc valid hlo hcl height bu pu ((ru .x4 (by decide)).trans hx4) wu
    have frU : WalkFrame l c s u := ⟨ru.mono (by decide), fun a _ => mu a⟩
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then su step).bind (m₂ := n * unifiedInnerSteps false (plainAt l c) + 3)
      (by
        rintro y ans _ ⟨_, ⟨py, ndy, x4y, x5y, x11y, x12y, x13y, x16y, x25y, x27y, srcy, fy, _⟩, _, _⟩ _
        let wy : WalkStateBase tab l lf c (st + 1) n (chainNodeOf ans) y :=
          ⟨ndy, x5y, x11y, x12y, x13y, x16y, x25y, x27y, srcy⟩
        exact simMapBind (ih (by omega) (BuffersBase.keep valid b (frU.trans fy)) py x4y wy)
          (fun a j => if j = st then x else a j))).conseq (by
            have hsEq := Nat.succ_mul n (unifiedInnerSteps false (plainAt l c))
            unfold unifiedInnerSteps at hsEq ⊢
            cases hpl : plainAt l c <;> simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hsEq ⊢ <;> omega) ?_
    rintro t _ k ⟨y, ans, k1, k2, ⟨_, ⟨py, ndy, x4y, _, _, _, _, _, _, _, _, fy, rfl⟩, _, rfl⟩, _,
      ⟨a, ⟨pt, ndt, x4t, fyt, hst, hcy, hca, hbl⟩, rfl⟩, _, rfl⟩ _
    have hsEq : (n + 1) * unifiedInnerSteps false (plainAt l c) =
        unifiedInnerSteps false (plainAt l c) + n * unifiedInnerSteps false (plainAt l c) :=
      (Nat.succ_mul _ _).trans (Nat.add_comm _ _)
    have hcEq : (n + 1) * unifiedInnerCycles false (plainAt l c) =
        unifiedInnerCycles false (plainAt l c) + n * unifiedInnerCycles false (plainAt l c) :=
      (Nat.succ_mul _ _).trans (Nat.add_comm _ _)
    refine ⟨pt, ?_, x4t, (frU.trans fy).trans fyt, ?_, ?_, ?_, ?_⟩
    · simpa only [if_neg (show (row91 l).top c ≠ st by omega)] using ndt
    · simp only [ExecCost.add, unifiedInnerSteps, Bool.false_eq_true, ↓reduceIte] at hst ⊢
      cases hpl : plainAt l c <;> simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hst hsEq ⊢ <;> omega
    · simp only [ExecCost.add, unifiedInnerCycles, Bool.false_eq_true, ↓reduceIte] at hcy ⊢
      cases hpl : plainAt l c <;> simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hcy hcEq ⊢ <;> omega
    · simp only [ExecCost.add, hca]; omega
    · simp only [ExecCost.add, hbl]; omega

theorem inner_loop_trace {im : Image} {base : Word} {l : Fin 4}
    {src dst c st n tree lf idx : Nat} {x : S54F.Sends} {v : S54F.Table}
    {z : Node} {s : MachineState}
    (hc : CodeAt im base unifiedCode) (sp : Space src dst) (hlo : lf < 1024)
    (hcl : c < (row91 l).size) (height : st + n = (row91 l).top c)
    (hi : idx + n < Trace.limit l)
    (hp : s.pc = base + W (4 * 44))
    (hx4 : s.getReg .x4 = x4State l true c (x4Plain l c))
    (g : GenAt l tree lf src dst x c v s) (cur : Trace.Cursor l idx s)
    (w : WalkStateBase (tabBase l) l lf c st n z s) :
    SimRun im s ((row91 l).walkM (address tree lf) v c n st z)
      (n * unifiedInnerSteps true (plainAt l c) + 16)
      (fun t a k => t.pc = base + W (4 * 89) ∧
        NodeRegs t .x28 .x29 .x30 (a ((row91 l).top c)) ∧
        t.getReg .x4 = x4State l true c (x4Plain l c) ∧
        GenAt l tree lf src dst x c v t ∧
        Trace.Move l dst idx (idx + n + 1) s t ∧
        (∀ j ≤ n, Trace.Point l (idx + n + 1) (idx + j) t (a (st + j))) ∧
        k.steps ≤ n * unifiedInnerSteps true (plainAt l c) + 16 ∧
        k.cycles ≤ n * unifiedInnerCycles true (plainAt l c) + 16 ∧
        k.calls = n ∧ k.blocks = n) := by
  have cl22 : c < 22 := by rw [size_eq_21_add] at hcl; omega
  have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
  induction n generalizing st z idx s with
  | zero =>
    obtain ⟨u, ku, hku, su, pu, put, ru⟩ :=
      trace_hook_trace hc (by omega) habP (by omega) hp hx4 w.regs cur
    have x16u : u.getReg .x16 = 0#64 := (ru .x16 (by decide)).trans w.x16
    obtain ⟨t, st0, pt, rt, mt⟩ := inner_exit hc pu x16u
    have rs : RegsPreserved Trace.changes s t := fun r hr => (rt r).trans (ru r hr)
    have gt : GenAt l tree lf src dst x c v t :=
      gen_of_regs_mem (rs := []) (put.retain sp hcl.le g) (fun r _ => rt r) mt
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have m0 : Trace.Move l dst idx (idx + 1) s u := put.move
    have m1 : Trace.Move l dst (idx + 1) (idx + 1) u t :=
      Trace.move_same sp put.cursor (by omega) (fun r _ => rt r) (fun a _ => mt a)
    have ndt : NodeRegs t .x28 .x29 .x30 z :=
      ⟨(rs .x28 (by decide)).trans w.regs.1, (rs .x29 (by decide)).trans w.regs.2.1,
        (rs .x30 (by decide)).trans w.regs.2.2⟩
    rw [S54F.Row.walkM]
    refine (SimRun.of_steps_val (fun _ : Nat => z) (su.trans st0)).conseq (by omega) ?_
    rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
    refine ⟨pt, ndt, (rs .x4 (by decide)).trans hx4, gt, m0.trans m1, ?_, by dsimp; omega, by dsimp; omega, rfl, rfl⟩
    intro j hj
    obtain rfl : j = 0 := by omega
    exact m1.keep idx (by omega) z put.point
  | succ n ih =>
    obtain ⟨u, ku, hku, su, pu, put, ru⟩ :=
      trace_hook_trace hc (by omega) habP (by omega) hp hx4 w.regs cur
    have gu : GenAt l tree lf src dst x c v u := put.retain sp hcl.le g
    have wu : WalkStateBase (tabBase l) l lf c st (n + 1) z u :=
      walkState_of_keep w ru (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have step := inner_step_body hc (tabBounds l) hlo hcl height gu.bufs pu
      ((ru .x4 (by decide)).trans hx4) wu
    have mid {y : MachineState} (f : WalkFrame l c u y) :
        GenAt l tree lf src dst x c v y ∧ Trace.Move l dst (idx + 1) (idx + 1) u y :=
      ⟨Trace.retain sp hcl.le gu (f.1.mono (by decide))
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)))
        (BuffersBase.keep (tabBounds l) gu.bufs f) f.padding,
       Trace.move_same sp put.cursor (by omega) f.1
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)))⟩
    have endEq : idx + 1 + n + 1 = idx + (n + 1) + 1 := by omega
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then su step).bind (m₂ := n * unifiedInnerSteps true (plainAt l c) + 16)
      (by
        rintro y ans _ ⟨_, ⟨py, ndy, x4y, x5y, x11y, x12y, x13y, x16y, x25y, x27y, srcy, fy, _⟩, _, _⟩ _
        let wy : WalkStateBase (tabBase l) l lf c (st + 1) n (chainNodeOf ans) y :=
          ⟨ndy, x5y, x11y, x12y, x13y, x16y, x25y, x27y, srcy⟩
        exact simMapBind (ih (by omega) (by omega) py x4y (mid fy).1 (mid fy).2.cursor wy)
          (fun a j => if j = st then z else a j))).conseq (by
            have hsEq := Nat.succ_mul n (unifiedInnerSteps true (plainAt l c))
            unfold unifiedInnerSteps at hsEq ⊢
            cases hpl : plainAt l c <;> simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hsEq ⊢ <;> omega) ?_
    rintro t _ k ⟨y, ans, k1, k2, ⟨_, ⟨py, ndy, x4y, _, _, _, _, _, _, _, _, fy, rfl⟩, _, rfl⟩, _,
      ⟨a, ⟨pt, ndt, x4t, gt, mt, pts, hst, hcy, hca, hbl⟩, rfl⟩, _, rfl⟩ _
    have mu := (mid fy).2
    have hsEq : (n + 1) * unifiedInnerSteps true (plainAt l c) =
        unifiedInnerSteps true (plainAt l c) + n * unifiedInnerSteps true (plainAt l c) :=
      (Nat.succ_mul _ _).trans (Nat.add_comm _ _)
    have hcEq : (n + 1) * unifiedInnerCycles true (plainAt l c) =
        unifiedInnerCycles true (plainAt l c) + n * unifiedInnerCycles true (plainAt l c) :=
      (Nat.succ_mul _ _).trans (Nat.add_comm _ _)
    rw [← endEq]
    refine ⟨pt, by simpa only [if_neg (show (row91 l).top c ≠ st by omega)] using ndt,
      x4t, gt, (put.move.trans mu).trans mt, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · simp only [Nat.add_zero, if_true]
        exact (mu.trans mt).keep idx (by omega) z put.point
      · dsimp only
        rw [if_neg (by omega), show idx + j.succ = idx + 1 + j by omega,
            show st + j.succ = st + 1 + j by omega]
        exact pts j (by omega)
    · simp only [ExecCost.add, unifiedInnerSteps, ↓reduceIte] at hst ⊢
      cases hpl : plainAt l c <;> simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hst hsEq ⊢ <;> omega
    · simp only [ExecCost.add, unifiedInnerCycles, ↓reduceIte] at hcy ⊢
      cases hpl : plainAt l c <;> simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hcy hcEq ⊢ <;> omega
    · simp only [ExecCost.add, hca]; omega
    · simp only [ExecCost.add, hbl]; omega

/-! ### 9. Outer loop inductions -/

private theorem setReg_x4_walkRegs {s t : MachineState} (r : RegsPreserved setupClob s t) :
    RegsPreserved walkRegs s (t.setReg .x4 (s.getReg .x4)) := by
  intro q hq
  by_cases h4 : q = .x4
  · subst h4; rfl
  · have hnot : q ∉ setupClob := by simp [setupClob, h4, hq]
    exact (setReg_regsPreserved (clob := [.x4]) (rd := .x4) (by decide) t (s.getReg .x4) q
      (by simp [h4])).trans (r q hnot)

private theorem gen_advance_setup {tab : Nat} {l : Fin 4} {tree lf src dst c : Nat}
    {x : S54F.Sends} {v : S54F.Table} {w : Nat → Node} {s u t : MachineState}
    (valid : Site tab l) (sp : Space src dst) (hc : c < (row91 l).size)
    (h : GenAtBase tab l tree lf src dst x c v s)
    (fr : WalkFrame l c s u) (reg : RegsPreserved setupClob u t)
    (save : Saved dst (row91 l) c u t (w ((row91 l).top c))) :
    GenAtBase tab l tree lf src dst x (c + 1) (Function.update v c w) t := by
  let t0 := t.setReg .x4 (u.getReg .x4)
  have h0 := h.advance valid sp hc fr (setReg_x4_walkRegs reg) (saved_of_mem save (fun _ => rfl))
  have back : RegsPreserved [.x4] t0 t := fun q hq =>
    (setReg_regsPreserved (clob := [.x4]) (rd := .x4) (by decide) t (u.getReg .x4) q hq).symm
  exact gen_of_regs_mem h0 back (fun _ => rfl)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem compact_move_same {l : Fin 4} {src dst i : Nat} {s t : MachineState}
    (sp : Space src dst) (cur : Trace.Cursor l i s) (hi : i ≤ Trace.limit l)
    (r : RegsPreserved setupClob s t) (m : MemEqOutside (genRange dst) s t) :
    Trace.Compact.Move l dst i i s t := by
  let t0 := t.setReg .x4 (s.getReg .x4)
  have m0 := Trace.move_same sp cur hi (setReg_x4_walkRegs r) m
  have r14 : t.getReg .x14 = t0.getReg .x14 := rfl
  have r15 : t.getReg .x15 = t0.getReg .x15 := rfl
  have r31 : t.getReg .x31 = t0.getReg .x31 := rfl
  refine ⟨r.mono (by decide), m0.mem, ?_, ?_, le_rfl⟩
  · simp only [Trace.Cursor, r14, r15, r31]; exact m0.cursor
  · intro a ha y p
    have p0 := m0.keep a ha y p
    simp only [Trace.Point, lowAt, Trace.acc, NodeAt, r15] at p0 ⊢
    exact p0

theorem outer_loop_plain {im : Image} {base : Word} {tab : Nat} {l : Fin 4}
    {tree lf src dst : Nat} {x : S54F.Sends}
    (hc : CodeAt im base unifiedCode) (valid : Site tab l) (sp : Space src dst) (hlo : lf < 1024) :
    ∀ rem c ab (v : S54F.Table) (s : MachineState),
      0 < rem → c + rem = (row91 l).size → (ab = 0 ∨ ab = 8) →
      s.pc = base + W (4 * 9) →
      s.getReg .x4 = x4State l false c ab →
      GenAtBase tab l tree lf src dst x c v s →
      SimRun im s (runFrom (row91 l) (address tree lf) x c rem v)
        (unifiedRowSteps l false c rem)
        (fun t v' k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          GenAtBase tab l tree lf src dst x (row91 l).size v' t ∧
          RegsPreserved Trace.Compact.clob s t ∧
          MemEqOutside (genRange dst) s t ∧
          k.steps ≤ unifiedRowSteps l false c rem ∧
          k.cycles ≤ unifiedRowCycles l false c rem ∧
          k.calls = unifiedRowCalls l c rem ∧ k.blocks = k.calls) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hpos; omega
  | succ rem ih =>
    intro c ab v s _ hsum hab hp hx4 g
    have hcl : c < (row91 l).size := by omega
    obtain ⟨u, kS, cS, hkS, hcS, sU, pu, u4, u13, u16, und, usrc, regU, mU⟩ :=
      outer_setup_run hc valid sp hlo hcl hab hp hx4 g
    have gu : GenAtBase tab l tree lf src dst x c v u :=
      gen_of_regs_mem g regU mU (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have wu : WalkStateBase tab l lf c 0 ((row91 l).top c) (x c) u :=
      ⟨und, gu.x5, gu.x11, gu.x12, u13, u16, gu.x25, gu.x27, usrc⟩
    have walk := inner_loop_plain hc valid hlo hcl (Nat.zero_add _) gu.bufs pu u4 wu
    have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
    have hrun := SimRun.steps_then sU walk
    cases rem with
    | zero =>
      have hlast : ¬ (c + 1 < (row91 l).size) := by omega
      have hsz : c + 1 = (row91 l).size := by omega
      rw [runFrom, S54F.Row.start, Nat.sub_self]
      have hstep : SimRun im s ((row91 l).walkM (address tree lf) v c ((row91 l).top c) 0 (x c))
          (kS + ((row91 l).top c * unifiedInnerSteps false (plainAt l c) + 3) + 29)
          (fun t w k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            GenAtBase tab l tree lf src dst x (row91 l).size (Function.update v c w) t ∧
            RegsPreserved Trace.Compact.clob s t ∧
            MemEqOutside (genRange dst) s t ∧
            k.steps ≤ unifiedRowSteps l false c 1 ∧
            k.cycles ≤ unifiedRowCycles l false c 1 ∧
            k.calls = unifiedRowCalls l c 1 ∧ k.blocks = k.calls) :=
        hrun.then_steps_var (M := 29) (fun y w ky hy _ => by
          obtain ⟨_, ⟨py, ndy, x4y, fy, hst, hcy, hca, hbl⟩, _, rfl⟩ := hy
          obtain ⟨t, kD, cD, hkD, hcD, sD, pt, _, rt, sv⟩ :=
            chain_done_run hc sp hcl py x4y ((fy.1 .x9 (by decide)).trans gu.x9)
              ((fy.1 .x22 (by decide)).trans gu.x22) ndy
          rw [if_neg hlast] at pt
          refine ⟨kD, cD, t, hkD, sD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pt, fy.1 .x1 (by decide), regU .x1 (by decide)]
          · rw [← hsz]; exact gen_advance_setup valid sp hcl gu fy rt sv
          · exact ((regU.mono (by decide)).trans (fy.1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
              (rt.mono (by decide)) (fun _ h => h) (fun _ h => h)
          · exact fun a ha => ((Saved.frame sp sv hcl).1 a ha).trans
              ((fy.mem a (fun r hr => ha r (List.mem_cons_of_mem _ hr))).trans (mU a))
          · simp only [ExecCost.add, unifiedRowSteps, unifiedChainSteps, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [ExecCost.add, unifiedRowCycles, unifiedChainCycles, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [ExecCost.add, unifiedRowCalls, hca]; omega
          · simp only [ExecCost.add, unifiedRowCalls, hca, hbl])
      refine (simMapBind hstep (Function.update v c)).conseq (by
        rw [unifiedRowSteps, unifiedRowSteps]; unfold unifiedChainSteps
        simp only [Bool.false_eq_true, ↓reduceIte]; omega) ?_
      rintro t _ k ⟨w, h, rfl⟩ _; exact h
    | succ rem =>
      have hmore : c + 1 < (row91 l).size := by omega
      rw [runFrom, S54F.Row.start, Nat.sub_self]
      let Q2 : MachineState → S54F.Table → ExecCost → Prop := fun t v' kt =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        GenAtBase tab l tree lf src dst x (row91 l).size v' t ∧
        RegsPreserved Trace.Compact.clob s t ∧
        MemEqOutside (genRange dst) s t ∧
        kt.steps ≤ 29 + unifiedRowSteps l false (c + 1) (rem + 1) ∧
        kt.cycles ≤ 32 + unifiedRowCycles l false (c + 1) (rem + 1) ∧
        kt.calls = unifiedRowCalls l (c + 1) (rem + 1) ∧ kt.blocks = kt.calls
      have hbound := hrun.bind (m₂ := 29 + unifiedRowSteps l false (c + 1) (rem + 1))
        (P₂ := fun _ _ _ t v' kt => Q2 t v' kt) (fun y w ky hy _ => by
          obtain ⟨_, ⟨py, ndy, x4y, fy, hst, hcy, hca, hbl⟩, _, rfl⟩ := hy
          obtain ⟨z, kD, cD, hkD, hcD, sD, pz, z4, rz, sv⟩ :=
            chain_done_run hc sp hcl py x4y ((fy.1 .x9 (by decide)).trans gu.x9)
              ((fy.1 .x22 (by decide)).trans gu.x22) ndy
          rw [if_pos hmore] at pz
          have gz := gen_advance_setup valid sp hcl gu fy rz sv
          have hz4 := z4 hmore
          have rest := ih (c + 1) (x4Plain l c) (Function.update v c w) z (by omega) (by omega) habP pz hz4 gz
          exact (SimRun.steps_then sD rest).conseq (by omega) (fun t v' kt hkt _ => by
            obtain ⟨kR, ⟨pt, gt, rt, mt, hstR, hcyR, hcaR, hblR⟩, _, rfl⟩ := hkt
            exact ⟨pt.trans (by rw [rz .x1 (by decide), fy.1 .x1 (by decide), regU .x1 (by decide)]), gt,
              (((regU.mono (by decide)).trans (fy.1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                (rz.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans rt (fun _ h => h) (fun _ h => h),
              fun a ha => (mt a ha).trans ((Saved.frame sp sv hcl).1 a ha |>.trans
                ((fy.mem a (fun r hr => ha r (List.mem_cons_of_mem _ hr))).trans (mU a))),
              by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; omega⟩))
      refine hbound.conseq (by
        conv_rhs => rw [unifiedRowSteps]
        unfold unifiedChainSteps
        simp only [Bool.false_eq_true, ↓reduceIte]; omega) ?_
      rintro t v' k ⟨y, w, k1, k2, ⟨_, ⟨_, _, _, _, hst1, hcy1, hca1, hbl1⟩, _, rfl⟩, _,
        ⟨pt, gt, rt, mt, hst2, hcy2, hca2, hbl2⟩, _, rfl⟩ _
      exact ⟨pt, gt, rt, mt,
        by rw [unifiedRowSteps]; simp only [ExecCost.add, unifiedChainSteps, Bool.false_eq_true, ↓reduceIte] at hst1 hst2 ⊢; omega,
        by rw [unifiedRowCycles]; simp only [ExecCost.add, unifiedChainCycles, Bool.false_eq_true, ↓reduceIte] at hcy1 hcy2 ⊢; omega,
        by simp only [ExecCost.add, hca1, hca2, unifiedRowCalls, Nat.zero_add],
        by simp only [ExecCost.add, hbl1, hbl2, hca1, hca2, unifiedRowCalls, Nat.zero_add]⟩

theorem outer_loop_trace {im : Image} {base : Word} {l : Fin 4}
    {tree lf src dst startIdx : Nat} {x : S54F.Sends}
    (hc : CodeAt im base unifiedCode) (sp : Space src dst) (hlo : lf < 1024) :
    ∀ rem c ab (v : S54F.Table) (s : MachineState),
      0 < rem → c + rem = (row91 l).size → (ab = 0 ∨ ab = 8) →
      startIdx + Trace.offset l (row91 l).size ≤ Trace.limit l →
      s.pc = base + W (4 * 9) →
      s.getReg .x4 = x4State l true c ab →
      GenAt l tree lf src dst x c v s → Trace.Cursor l (startIdx + Trace.offset l c) s →
      (∀ a < c, ∀ j < htWidth l a,
        Trace.Point l (startIdx + Trace.offset l c) (startIdx + Trace.offset l a + j) s (v a j)) →
      SimRun im s (runFrom (row91 l) (address tree lf) x c rem v)
        (unifiedRowSteps l true c rem)
        (fun t v' k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          GenAt l tree lf src dst x (row91 l).size v' t ∧
          Trace.Compact.Move l dst (startIdx + Trace.offset l c)
            (startIdx + Trace.offset l (row91 l).size) s t ∧
          (∀ a < (row91 l).size, ∀ j < htWidth l a,
            Trace.Point l (startIdx + Trace.offset l (row91 l).size)
              (startIdx + Trace.offset l a + j) t (v' a j)) ∧
          k.steps ≤ unifiedRowSteps l true c rem ∧
          k.cycles ≤ unifiedRowCycles l true c rem ∧
          k.calls = unifiedRowCalls l c rem ∧ k.blocks = k.calls) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ hpos; omega
  | succ rem ih =>
    intro c ab v s _ hsum hab hi hp hx4 g cur prev
    have hcl : c < (row91 l).size := by omega
    have hoff_step : Trace.offset l (c + 1) = Trace.offset l c + (row91 l).top c + 1 := rfl
    have hoff_mono : Trace.offset l (c + 1) ≤ Trace.offset l (row91 l).size :=
      Trace.offset_mono l (by omega)
    have htop_lim : startIdx + Trace.offset l c + (row91 l).top c < Trace.limit l := by omega
    obtain ⟨u, kS, cS, hkS, hcS, sU, pu, u4, u13, u16, und, usrc, regU, mU⟩ :=
      outer_setup_run hc (tabBounds l) sp hlo hcl hab hp hx4 g
    have gu : GenAt l tree lf src dst x c v u :=
      gen_of_regs_mem g regU mU (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have mU' : Trace.Compact.Move l dst (startIdx + Trace.offset l c)
        (startIdx + Trace.offset l c) s u :=
      compact_move_same sp cur (by omega) regU (fun a _ => mU a)
    have wu : WalkStateBase (tabBase l) l lf c 0 ((row91 l).top c) (x c) u :=
      ⟨und, gu.x5, gu.x11, gu.x12, u13, u16, gu.x25, gu.x27, usrc⟩
    have walk := inner_loop_trace hc sp hlo hcl (Nat.zero_add _) htop_lim pu u4 gu mU'.cursor wu
    have habP : x4Plain l c = 0 ∨ x4Plain l c = 8 := by simp [x4Plain]
    have hrun := SimRun.steps_then sU walk
    have hstepEq : startIdx + Trace.offset l c + (row91 l).top c + 1 =
        startIdx + Trace.offset l (c + 1) := by rw [hoff_step]; omega
    cases rem with
    | zero =>
      have hlast : ¬ (c + 1 < (row91 l).size) := by omega
      have hsz : c + 1 = (row91 l).size := by omega
      rw [runFrom, S54F.Row.start, Nat.sub_self]
      have hstep : SimRun im s ((row91 l).walkM (address tree lf) v c ((row91 l).top c) 0 (x c))
          (kS + ((row91 l).top c * unifiedInnerSteps true (plainAt l c) + 16) + 29)
          (fun t w k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧
            GenAt l tree lf src dst x (row91 l).size (Function.update v c w) t ∧
            Trace.Compact.Move l dst (startIdx + Trace.offset l c)
              (startIdx + Trace.offset l (row91 l).size) s t ∧
            (∀ a < (row91 l).size, ∀ j < htWidth l a,
              Trace.Point l (startIdx + Trace.offset l (row91 l).size)
                (startIdx + Trace.offset l a + j) t (Function.update v c w a j)) ∧
            k.steps ≤ unifiedRowSteps l true c 1 ∧
            k.cycles ≤ unifiedRowCycles l true c 1 ∧
            k.calls = unifiedRowCalls l c 1 ∧ k.blocks = k.calls) :=
        hrun.then_steps_var (M := 29) (fun y w ky hy _ => by
          obtain ⟨_, ⟨py, ndy, x4y, gy, my, pts, hst, hcy, hca, hbl⟩, _, rfl⟩ := hy
          obtain ⟨t, kD, cD, hkD, hcD, sD, pt, _, rt, sv⟩ :=
            chain_done_run hc sp hcl py x4y gy.x9 gy.x22 ndy
          rw [if_neg hlast] at pt
          have mt := compact_move_same sp my.cursor (by omega) rt (Saved.frame sp sv hcl).1
          have mvAll : Trace.Compact.Move l dst (startIdx + Trace.offset l c)
              (startIdx + Trace.offset l (c + 1)) s t :=
            hstepEq ▸ ((mU'.trans ⟨my.regs.mono (by decide), my.mem, my.cursor, my.keep, my.le⟩).trans mt)
          refine ⟨kD, cD, t, hkD, sD, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pt, my.regs .x1 (by decide), regU .x1 (by decide)]
          · rw [← hsz]; exact gen_advance_setup (tabBounds l) sp hcl gy ⟨RegsPreserved.refl _ _, fun _ _ => rfl⟩ rt sv
          · rw [← hsz]; exact mvAll
          · intro a ha j hj
            rw [← hsz] at ha ⊢
            by_cases heq : a = c
            · subst a
              rw [Function.update_self, ← hstepEq]
              rw [← Trace.width] at hj
              exact mt.keep _ (by omega) _ (by simpa using pts j (by omega))
            · rw [Function.update_of_ne heq]
              have earlier := Trace.offset_mono l (show a + 1 ≤ c by omega)
              rw [Trace.offset] at earlier
              rw [← Trace.width] at hj
              exact mvAll.keep _ (by omega) _ (prev a (by omega) j (by rwa [Trace.width] at hj))
          · simp only [ExecCost.add, unifiedRowSteps, unifiedChainSteps, ↓reduceIte]; omega
          · simp only [ExecCost.add, unifiedRowCycles, unifiedChainCycles, ↓reduceIte]; omega
          · simp only [ExecCost.add, unifiedRowCalls, hca]; omega
          · simp only [ExecCost.add, unifiedRowCalls, hca, hbl])
      refine (simMapBind hstep (Function.update v c)).conseq (by
        rw [unifiedRowSteps, unifiedRowSteps]; unfold unifiedChainSteps
        simp only [↓reduceIte]; omega) ?_
      rintro t _ k ⟨w, h, rfl⟩ _; exact h
    | succ rem =>
      have hmore : c + 1 < (row91 l).size := by omega
      rw [runFrom, S54F.Row.start, Nat.sub_self]
      let Q2 : MachineState → S54F.Table → ExecCost → Prop := fun t v' kt =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        GenAt l tree lf src dst x (row91 l).size v' t ∧
        Trace.Compact.Move l dst (startIdx + Trace.offset l c)
          (startIdx + Trace.offset l (row91 l).size) s t ∧
        (∀ a < (row91 l).size, ∀ j < htWidth l a,
          Trace.Point l (startIdx + Trace.offset l (row91 l).size)
            (startIdx + Trace.offset l a + j) t (v' a j)) ∧
        kt.steps ≤ 29 + unifiedRowSteps l true (c + 1) (rem + 1) ∧
        kt.cycles ≤ 32 + unifiedRowCycles l true (c + 1) (rem + 1) ∧
        kt.calls = unifiedRowCalls l (c + 1) (rem + 1) ∧ kt.blocks = kt.calls
      have hbound := hrun.bind (m₂ := 29 + unifiedRowSteps l true (c + 1) (rem + 1))
        (P₂ := fun _ _ _ t v' kt => Q2 t v' kt) (fun y w ky hy _ => by
          obtain ⟨_, ⟨py, ndy, x4y, gy, my, pts, hst, hcy, hca, hbl⟩, _, rfl⟩ := hy
          obtain ⟨z, kD, cD, hkD, hcD, sD, pz, z4, rz, sv⟩ :=
            chain_done_run hc sp hcl py x4y gy.x9 gy.x22 ndy
          rw [if_pos hmore] at pz
          have mz := compact_move_same sp my.cursor (by omega) rz (Saved.frame sp sv hcl).1
          have mv1 : Trace.Compact.Move l dst (startIdx + Trace.offset l c)
              (startIdx + Trace.offset l (c + 1)) s z :=
            hstepEq ▸ ((mU'.trans ⟨my.regs.mono (by decide), my.mem, my.cursor, my.keep, my.le⟩).trans mz)
          have gz := gen_advance_setup (tabBounds l) sp hcl gy ⟨RegsPreserved.refl _ _, fun _ _ => rfl⟩ rz sv
          have prev' : ∀ a < c + 1, ∀ j < htWidth l a,
              Trace.Point l (startIdx + Trace.offset l (c + 1)) (startIdx + Trace.offset l a + j) z
                (Function.update v c w a j) := by
            intro a ha j hj
            by_cases heq : a = c
            · subst a
              rw [Function.update_self, ← hstepEq]
              rw [← Trace.width] at hj
              exact mz.keep _ (by omega) _ (by simpa using pts j (by omega))
            · rw [Function.update_of_ne heq]
              have earlier := Trace.offset_mono l (show a + 1 ≤ c by omega)
              rw [Trace.offset] at earlier
              rw [← Trace.width] at hj
              exact mv1.keep _ (by omega) _ (prev a (by omega) j (by rwa [Trace.width] at hj))
          have rest := ih (c + 1) (x4Plain l c) (Function.update v c w) z
            (by omega) (by omega) habP hi pz (z4 hmore) gz mv1.cursor prev'
          exact (SimRun.steps_then sD rest).conseq (by omega) (fun t v' kt hkt _ => by
            obtain ⟨kR, ⟨pt, gt, mR, ptsR, hstR, hcyR, hcaR, hblR⟩, _, rfl⟩ := hkt
            exact ⟨pt.trans (by rw [rz .x1 (by decide), my.regs .x1 (by decide), regU .x1 (by decide)]),
              gt, mv1.trans mR, ptsR,
              by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; omega,
              by simp only [ExecCost.add]; omega⟩))
      refine hbound.conseq (by
        conv_rhs => rw [unifiedRowSteps]
        unfold unifiedChainSteps
        simp only [↓reduceIte]; omega) ?_
      rintro t v' k ⟨y, w, k1, k2, ⟨_, ⟨_, _, _, _, _, _, hst1, hcy1, hca1, hbl1⟩, _, rfl⟩, _,
        ⟨pt, gt, mAll, ptsAll, hst2, hcy2, hca2, hbl2⟩, _, rfl⟩ _
      exact ⟨pt, gt, mAll, ptsAll,
        by rw [unifiedRowSteps]; simp only [ExecCost.add, unifiedChainSteps, ↓reduceIte] at hst1 hst2 ⊢; omega,
        by rw [unifiedRowCycles]; simp only [ExecCost.add, unifiedChainCycles, ↓reduceIte] at hcy1 hcy2 ⊢; omega,
        by simp only [ExecCost.add, hca1, hca2, unifiedRowCalls, Nat.zero_add],
        by simp only [ExecCost.add, hbl1, hbl2, hca1, hca2, unifiedRowCalls, Nat.zero_add]⟩

/-! ### 10. Top-level drop-in leaf-return theorems -/

theorem unified_ordinary_leaf_return {im : Image} {base : Word} {l : Fin 4}
    {tree lf src dst : Nat} {s : MachineState} {co : List Nat}
    (hc : CodeAt im base unifiedCode) (hl : l.val < 3)
    (sp : Space src dst) (hlo : lf < htN l)
    (hp : s.pc = base + W (4 * entryOff l false))
    (h : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun im s (htLeafM l tree lf co false) (unifiedLeafSteps l false)
      (fun t y k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ y.1.length = 3 ∧ y.2 = [] ∧
        (∀ i < 3, NodeAt t (W (dst + 24 * i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ RegsPreserved Trace.Compact.clob s t ∧
        MemEqOutside (genRange dst) s t ∧
        k.steps ≤ unifiedLeafSteps l false ∧ k.cycles ≤ unifiedLeafCycles l false ∧
        k.calls = (Trace.Compact.plainPrice l (row91 l).size).calls ∧ k.blocks = k.calls) := by
  have bound : lf < 1024 := hlo.trans_le (by fin_cases l <;> decide)
  obtain ⟨u, kE, hkE, sE, pu, u4, rE, mE⟩ := entry_run hc (Or.inr hl) hp
  have gu := gen_of_regs_mem h rE mE (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have loop := outer_loop_plain hc (tabBounds l) sp bound (row91 l).size 0 0 (fun _ _ => 0) u
    (by rw [size_eq_21_add]; omega) (Nat.zero_add _) (Or.inl rfl) pu u4 gu
  rw [generate_eq, runs, runM_eq_runFrom]
  refine (simMapBind (SimRun.steps_then sE loop) _).conseq (by unfold unifiedLeafSteps; omega) ?_
  rintro t y k ⟨v, ⟨k', ⟨pt, gt, rt, mt, hst, hcy, hca, hbl⟩, _, rfl⟩, rfl⟩ _
  refine ⟨pt.trans (by rw [rE .x1 (by decide)]), rfl, rfl, ?_, gt.restart,
    (rE.mono (by decide)).trans rt (fun _ h => h) (fun _ h => h),
    fun a ha => (mt a ha).trans (mE a),
    by simp only [ExecCost.add, unifiedLeafSteps]; omega,
    by simp only [ExecCost.add, unifiedLeafCycles]; omega,
    by simp only [ExecCost.add, Nat.zero_add, hca, unifiedRowCalls_eq],
    by simp only [ExecCost.add, Nat.zero_add, hbl, hca]⟩
  intro i hi
  have endAt := gt.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt

theorem unified_traced_leaf_return {im : Image} {base : Word} {l : Fin 4}
    {tree lf src dst : Nat} {s : MachineState} {co : List Nat}
    (hc : CodeAt im base unifiedCode) (sp : Space src dst) (hlo : lf < htN l)
    (hp : s.pc = base + W (4 * entryOff l true))
    (h : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Trace.Cursor l (Trace.first l lf) s) :
    SimRun im s (htLeafM l tree lf co true) (unifiedLeafSteps l true)
      (fun t y k => t.pc = s.getReg .x1 &&& ~~~1#64 ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (W (dst + 24 * i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧
        Trace.Compact.Move l dst (Trace.first l lf) (Trace.afterLeaf l lf) s t ∧
        Trace.Recorded l lf y.2 t ∧
        k.steps ≤ unifiedLeafSteps l true ∧ k.cycles ≤ unifiedLeafCycles l true ∧
        k.calls = (Trace.Compact.price l (Trace.first l lf) (row91 l).size).calls ∧ k.blocks = k.calls) := by
  have bound : lf < 1024 := hlo.trans_le (by fin_cases l <;> decide)
  have size : (row91 l).size = htL l := (row91 l).shape.2.1
  have hi : Trace.first l lf + Trace.offset l (row91 l).size ≤ Trace.limit l := by
    rw [Trace.count, Trace.first, Trace.limit]
    split
    next ht =>
      have : l = 3 := Fin.ext (of_decide_eq_true ht)
      subst l; change lf < 412 at hlo; change lf * 946 + 946 ≤ 389752; omega
    · simp
  obtain ⟨u, kE, hkE, sE, pu, u4, rE, mE⟩ := entry_run hc (Or.inl rfl) hp
  have gu := gen_of_regs_mem h rE mE (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have mE' : Trace.Compact.Move l dst (Trace.first l lf) (Trace.first l lf) s u :=
    ⟨rE.mono (by decide), fun a _ => mE a, by
      simp only [Trace.Cursor, rE .x14 (by decide), rE .x15 (by decide), rE .x31 (by decide)]
      exact cur,
     fun a _ y p => by
      simp only [Trace.Point, lowAt, Trace.acc, NodeAt, mE, rE .x15 (by decide)] at p ⊢
      exact p, le_rfl⟩
  have loop := outer_loop_trace hc sp bound (row91 l).size 0 0 (fun _ _ => 0) u
    (by rw [size_eq_21_add]; omega) (Nat.zero_add _) (Or.inl rfl) hi pu u4 gu
    (by simpa [show Trace.offset l 0 = 0 from rfl] using mE'.cursor)
    (fun _ h => False.elim (by omega))
  rw [generate_eq, runs, runM_eq_runFrom]
  refine (simMapBind (SimRun.steps_then sE loop) _).conseq (by unfold unifiedLeafSteps; omega) ?_
  rintro t y k ⟨v, ⟨k', ⟨pt, gt, mAll, pts, hst, hcy, hca, hbl⟩, _, rfl⟩, rfl⟩ _
  have hcnt : Trace.first l lf + Trace.offset l (row91 l).size = Trace.afterLeaf l lf := by
    rw [Trace.count]; rfl
  rw [show Trace.offset l 0 = 0 from rfl, Nat.add_zero, hcnt] at mAll
  rw [hcnt] at pts
  refine ⟨pt.trans (by rw [rE .x1 (by decide)]), rfl, ?_, gt.restart, mE'.trans mAll,
    ⟨by simp [Scheme.saved], ?_, ?_⟩,
    by simp only [ExecCost.add, unifiedLeafSteps]; omega,
    by simp only [ExecCost.add, unifiedLeafCycles]; omega,
    by simp only [ExecCost.add, Nat.zero_add, hca, unifiedRowCalls_eq, trace_price_calls_eq],
    by simp only [ExecCost.add, Nat.zero_add, hbl, hca]⟩
  · intro j hj
    have nd := gt.outs j (by unfold S54F.Row.size; omega)
    interval_cases j <;> exact nd
  · intro c hc'
    change ((Scheme.saved l v).getD c []).length = _
    rw [Trace.saved_chain v hc']; simp
  · intro c hc' j hj
    change Trace.Point _ _ _ _ (((Scheme.saved l v).getD c []).getD j 0)
    rw [Trace.saved_chain v hc']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, hj, if_true,
      Option.map_some, Option.getD_some]
    exact pts c (by omega) j hj



end ShrincsGolfCandidate.S2769.Machine.Survive.Fold91.Unified
