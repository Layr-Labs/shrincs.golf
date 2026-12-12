import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun
import ShrincsGolfCandidate.Match.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.Machine.HtSignBase

/-! # Shared `restore` helper and `CODE_SG_ht_leaf_open` (`htLeafOpenM`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgLeaf

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeafN foldChainM foldChainAllM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT ShrincsGolfCandidate.S2769.Machine.HtS

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Shared `restore+0` and `restore+8` epilogues -/

shrincs_block rest0Sym := symRun {} (CODE_restore.drop 0) SG_PC_restore 40
shrincs_block rest2Sym := symRun {} (CODE_restore.drop 2) (SG_PC_restore + 8#64) 40

/-- Registers saved by `save+0` (`ra, s0..s11`, 13 regs) at `F + 0..96`. -/
def sgSaved0 (F : Nat) (s t : MachineState) : Prop :=
  ∀ i < 13, t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i)

/-- Registers saved by `save+8` (`ra, s0..s9`, 11 regs) at `F + 0..80`. -/
def sgSaved2 (F : Nat) (s t : MachineState) : Prop :=
  ∀ i, 2 ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i)

theorem sgSaved0_keep {rs : List (Nat × Nat)} {F : Nat} {s t u : MachineState} (h : sgSaved0 F s t)
    (hm : MemEqOutside rs t u) (hF : F + 104 < 2 ^ 64) (hd : ∀ r ∈ rs, r.2 ≤ F ∨ F + 104 ≤ r.1) : sgSaved0 F s u := fun i hi =>
  (fr hm (by omega) fun r hr => by have := hd r hr; omega).trans (h i hi)

theorem sgSaved2_keep {rs : List (Nat × Nat)} {F : Nat} {s t u : MachineState} (h : sgSaved2 F s t)
    (hm : MemEqOutside rs t u) (hF : F + 88 < 2 ^ 64) (hd : ∀ r ∈ rs, r.2 ≤ F ∨ F + 88 ≤ r.1) : sgSaved2 F s u := fun i h2 hi =>
  (fr hm (by omega) fun r hr => by have := hd r hr; omega).trans (h i h2 hi)

theorem sgRestore0_spec {s t : MachineState} {F N : Nat} (hpc : t.pc = SG_PC_restore) (hF8 : F % 8 = 0)
    (hFN : F + N ≤ MEMORY_BYTES) (hN : 104 ≤ N) (h2 : t.getReg .x2 = BitVec.ofNat 64 F)
    (h5 : t.getReg .x5 = BitVec.ofNat 64 (F + N)) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + N))
    (hs : sgSaved0 F s t) (hkeep : RegsPreserved (callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]) s t) :
    ∃ u, Steps signImage t 15 15 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      (∀ a, u.getMem a = t.getMem a) ∧ (∀ r ∈ ([.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] : List Reg), u.getReg r = t.getReg r) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := symRun_sound rest0Sym codeAt_SG_restore t hpc (by
    ev [rest0Sym.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega)⟩)
  set u := rest0Sym.res.toState t
  have ru : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] t u := SymState.regsPreserved rfl t _
  have mu : ∀ a, u.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have h12 : t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := by simpa [SgSave.saveReg, SgSave.saveRegs] using hs 12 (by decide)
  have hother : ∀ r, r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) →
      r ∉ callerClob → u.getReg r = s.getReg r := fun r h1 h2 =>
    (ru r h1).trans (hkeep r (by simp only [List.mem_append, not_or]; exact ⟨h2, fun h => h1 (List.mem_cons_of_mem _ h)⟩))
  refine ⟨u, st, ?_, fun r hr => ?_, mu, fun r hr => ru r (by revert hr; cases r <;> decide)⟩
  · dsimp only [u]; ev [rest0Sym.res, h2, h12]; rfl
  · cases r with
    | x1 => exact absurd (by decide) hr
    | x2 => dsimp only [u]; ev [rest0Sym.res, h5, hsp]
    | x8 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 11 (by decide)
    | x9 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 10 (by decide)
    | x18 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 9 (by decide)
    | x19 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 8 (by decide)
    | x20 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 7 (by decide)
    | x21 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 6 (by decide)
    | x22 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 5 (by decide)
    | x23 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 4 (by decide)
    | x24 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 3 (by decide)
    | x25 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 2 (by decide)
    | x26 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 1 (by decide)
    | x27 => dsimp only [u]; ev [rest0Sym.res, h2]; exact hs 0 (by decide)
    | _ => exact hother _ (by decide) hr

theorem sgRestore2_spec {s t : MachineState} {F N : Nat} (hpc : t.pc = SG_PC_restore + 8#64) (hF8 : F % 8 = 0)
    (hFN : F + N ≤ MEMORY_BYTES) (hN : 88 ≤ N) (h2 : t.getReg .x2 = BitVec.ofNat 64 F)
    (h5 : t.getReg .x5 = BitVec.ofNat 64 (F + N)) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + N))
    (hs : sgSaved2 F s t) (hkeep : RegsPreserved (callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25]) s t) :
    ∃ u, Steps signImage t 13 13 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      (∀ a, u.getMem a = t.getMem a) ∧ (∀ r ∈ ([.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] : List Reg), u.getReg r = t.getReg r) := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := symRun_sound rest2Sym (CodeAt.sub codeAt_SG_restore 2 13 (by decide)) t hpc (by
    ev [rest2Sym.res, h2]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega),
      accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set u := rest2Sym.res.toState t
  have ru : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] t u := SymState.regsPreserved rfl t _
  have mu : ∀ a, u.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have h12 : t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 := by simpa [SgSave.saveReg, SgSave.saveRegs] using hs 12 (by decide) (by decide)
  have hother : ∀ r, r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25] : List Reg) →
      r ∉ callerClob → u.getReg r = s.getReg r := fun r h1 h2 =>
    (ru r h1).trans (hkeep r (by simp only [List.mem_append, not_or]; exact ⟨h2, fun h => h1 (List.mem_cons_of_mem _ h)⟩))
  refine ⟨u, st, ?_, fun r hr => ?_, mu, fun r hr => ru r (by revert hr; cases r <;> decide)⟩
  · dsimp only [u]; ev [rest2Sym.res, h2, h12]; rfl
  · cases r with
    | x1 => exact absurd (by decide) hr
    | x2 => dsimp only [u]; ev [rest2Sym.res, h5, hsp]
    | x8 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 11 (by decide) (by decide)
    | x9 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 10 (by decide) (by decide)
    | x18 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 9 (by decide) (by decide)
    | x19 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 8 (by decide) (by decide)
    | x20 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 7 (by decide) (by decide)
    | x21 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 6 (by decide) (by decide)
    | x22 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 5 (by decide) (by decide)
    | x23 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 4 (by decide) (by decide)
    | x24 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 3 (by decide) (by decide)
    | x25 => dsimp only [u]; ev [rest2Sym.res, h2]; exact hs 2 (by decide) (by decide)
    | _ => exact hother _ (by decide) hr

theorem fieldSG : FieldAt signImage SG_PC_mulmod :=
  ⟨⟨rfl, rfl⟩, codeAt_SG_mulmod, codeAt_SG_coefs, codeAt_SG_poly_at⟩

theorem pairKeep {s t : MachineState} {l tree : Nat} {es : List Node} {rs : List (Nat × Nat)}
    (hl : l < 4) (h : PairBlk s l tree es) (hm : MemEqOutside rs s t) (ho : ∀ rng ∈ rs, rng.2 ≤ 0x3600 ∨ 0x38d0 ≤ rng.1) : PairBlk t l tree es := by
  have hm10 : foldM l ≤ 10 := by interval_cases l <;> decide
  intro p hp
  have ke : ∀ o ≤ 64, t.getMem (BitVec.ofNat 64 (pairA p + o)) = s.getMem (BitVec.ofNat 64 (pairA p + o)) := fun o ho' =>
    fr hm (by unfold pairA; omega) fun r hr => by have := ho r hr; unfold pairA; omega
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h p hp
  exact ⟨(ke 0 (by omega)).trans h0, (ke 16 (by omega)).trans h1, (ke 40 (by omega)).trans h2,
         (ke 48 (by omega)).trans h3, (ke 56 (by omega)).trans h4, (ke 64 (by omega)).trans h5⟩

theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j ≤ xs.length) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  by_cases h : j < xs.length
  · rw [if_pos h, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [if_neg h, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

theorem packHdr0_leaf (l lf hm : Nat) (hl : l < 4) (hlf : lf < 1024) (hhm : hm < 2 ^ 24) :
    ((((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 256#64) ||| (BitVec.ofNat 64 hm <<< 40) : Word) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm := by
  unfold packHdr0 KIND_WOTS_LEAF
  apply BitVec.eq_of_toNat_eq
  have hl12 : (BitVec.ofNat 64 l <<< 12).toNat = l * 2 ^ 12 := by
    rw [bv_shl_ofNat_eq l 12 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have h1 : (BitVec.ofNat 64 lf <<< 16).toNat = lf * 2 ^ 16 := by
    rw [bv_shl_ofNat_eq lf 16 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 hm <<< 40).toNat = hm * 2 ^ 40 := by
    rw [bv_shl_ofNat_eq hm 40 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hor1 : ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)).toNat = l * 2 ^ 12 + lf * 2 ^ 16 := by
    rw [BitVec.toNat_or, hl12, h1, Nat.or_comm, Nat.mul_comm lf,
        ← Nat.two_pow_add_eq_or_of_lt (by omega : l * 2 ^ 12 < 2 ^ 16)]; omega
  have hor2 : (((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 256#64).toNat = 256 + l * 2 ^ 12 + lf * 2 ^ 16 := by
    rw [BitVec.toNat_or, hor1, show (256#64 : Word).toNat = 256 from rfl]
    have hsplit : l * 2 ^ 12 + lf * 2 ^ 16 = 2 ^ 12 * (l + lf * 2 ^ 4) := by omega
    rw [hsplit, ← Nat.two_pow_add_eq_or_of_lt (by decide : 256 < 2 ^ 12)]; omega
  have hor3 : ((((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) ||| 256#64) ||| (BitVec.ofNat 64 hm <<< 40)).toNat =
      256 + l * 2 ^ 12 + lf * 2 ^ 16 + hm * 2 ^ 40 := by
    rw [BitVec.toNat_or, hor2, h2, Nat.or_comm, Nat.mul_comm hm,
        ← Nat.two_pow_add_eq_or_of_lt (by omega : 256 + l * 2 ^ 12 + lf * 2 ^ 16 < 2 ^ 40)]; omega
  rw [hor3]; simp only [BitVec.toNat_ofNat]; omega

theorem packHdr0_chain (l lf c : Nat) (hl : l < 4) (hlf : lf < 1024) (hc : c < 22) :
    ((BitVec.ofNat 64 c <<< 28) ||| ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) : Word) =
      packHdr0 0 KIND_F_HT l lf c 0 0 := by
  unfold packHdr0 KIND_F_HT
  apply BitVec.eq_of_toNat_eq
  have hl12 : (BitVec.ofNat 64 l <<< 12).toNat = l * 2 ^ 12 := by
    rw [bv_shl_ofNat_eq l 12 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have h1 : (BitVec.ofNat 64 lf <<< 16).toNat = lf * 2 ^ 16 := by
    rw [bv_shl_ofNat_eq lf 16 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 c <<< 28).toNat = c * 2 ^ 28 := by
    rw [bv_shl_ofNat_eq c 28 (by decide) (by omega), bv_ofNat_toNat_of_lt (by omega)]
  have hor1 : ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)).toNat = l * 2 ^ 12 + lf * 2 ^ 16 := by
    rw [BitVec.toNat_or, hl12, h1, Nat.or_comm, Nat.mul_comm lf,
        ← Nat.two_pow_add_eq_or_of_lt (by omega : l * 2 ^ 12 < 2 ^ 16)]; omega
  have hor2 : ((BitVec.ofNat 64 c <<< 28) ||| ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))).toNat =
      l * 2 ^ 12 + lf * 2 ^ 16 + c * 2 ^ 28 := by
    rw [BitVec.toNat_or, h2, hor1, Nat.mul_comm c,
        ← Nat.two_pow_add_eq_or_of_lt (by omega : l * 2 ^ 12 + lf * 2 ^ 16 < 2 ^ 28)]; omega
  rw [hor2]; simp only [BitVec.toNat_ofNat]; omega

/-! ### `CODE_SG_ht_leaf_open` (`SG_PC_ht_leaf_open`, 59 insns) -/

abbrev LO (k : Nat) : Word := SG_PC_ht_leaf_open + BitVec.ofNat 64 (4 * k)
abbrev loC (i n : Nat) : List (BitVec 32) := (CODE_SG_ht_leaf_open.drop i).take n

theorem lo_steps (i n : Nat) {r : Result} (h : symRun {} (loC i n) (LO i) 60 = some r) (hin : i + n ≤ CODE_SG_ht_leaf_open.length)
    (s : MachineState) (hpc : s.pc = LO i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_SG_ht_leaf_open i n hin) s hpc ho

shrincs_block loP1 := symRun {} (loC 2 10) (LO 2) 40
shrincs_block loP2 := symRun {} (loC 15 4) (LO 15) 40
shrincs_block loA := symRun {} (loC 19 6) (LO 19) 40
shrincs_block loB := symRun {} (loC 26 10) (LO 26) 40
shrincs_block loC1 := symRun { noAlias := true } (loC 37 11) (LO 37) 40
shrincs_block loD := symRun { noAlias := true } (loC 49 8) (LO 49) 40
shrincs_block loE := symRun {} (loC 57 2) (LO 57) 40

private def loClob : List Reg := callerClob ++ [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

private def loRunM (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) : OracleComp HashSpec Node :=
  if c < foldA l then htChainM l tree lf c st n x else foldChainM l tree lf c es st n x

private def loOneM (l tree lf : Nat) (cs ds : List Nat) (es : List Node) (c : Nat) : OracleComp HashSpec (Node × Node) := do
  let mid ← loRunM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
  let fin ← loRunM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
  pure (fin, mid)

private def loRt (l c r a b : Nat) : Prop :=
  (c < foldA l ∧ r = 32 ∧ a = 21 ∧ b = 23) ∨ (c = foldA l ∧ r = 221 ∧ a = 26 ∧ b = 28) ∨ (foldA l < c ∧ r = 45 ∧ a = 26 ∧ b = 28)

private structure LoInv (F l tree lf dst : Nat) (cb : Word) (s : MachineState) (c : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if c < htL l then LO 19 else LO 57
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r8 : t.getReg .x8 = BitVec.ofNat 64 l
  r9 : t.getReg .x9 = BitVec.ofNat 64 tree
  r18 : t.getReg .x18 = BitVec.ofNat 64 lf
  r19 : t.getReg .x19 = BitVec.ofNat 64 dst
  r20 : t.getReg .x20 = BitVec.ofNat 64 (htL l)
  r21 : t.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  r22 : t.getReg .x22 = cb
  r23 : t.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)
  r24 : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  r27 : t.getReg .x27 = BitVec.ofNat 64 c
  keep : RegsPreserved loClob s t
  sav : sgSaved0 F s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 32 * htL l), (F - 32, F + 128)] s t
  len : xs.length = c
  ends : ∀ j < c, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧
                  t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  z19 : c ≤ foldA l → t.getMem (BitVec.ofNat 64 (0x1610 + 16 * foldA l)) = 0#64 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * foldA l)) = 0#64
  mids : ∀ j < c, NodeAt t (BitVec.ofNat 64 (dst + 32 * j)) (xs.getD j 0).2
  pairs : foldA l < c → PairBlk t l tree ((xs.map Prod.fst).take (foldA l))

private theorem lo_runFold {l tree lf c st n r a b : Nat} {es : List Node} {x : Node} {s : MachineState} {ret : Word}
    (hl : l < 4) (hc : c < htL l) (hsn : st + n ≤ htW l - 1)
    (hpc : s.pc = SG_PC_run_fold) (hgp : s.getReg .x3 = 0x1000#64) (hret : s.getReg .x1 &&& ~~~1#64 = ret)
    (harg : ChainArgs s l tree lf c st n x) (hR : loRt l c r a b)
    (hhi : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn s l es else PairBlk s l tree es)) :
    SimRun signImage s (loRunM l tree lf c es st n x) (r + a * n) (fun u y k =>
      u.pc = ret ∧ NodeRegs u .x10 .x11 .x12 y ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s u ∧ (foldA l ≤ c → PairBlk u l tree es) ∧ Cost k (r + b * n) n) := by
  have hbd := TreeT.htL_bd hl
  by_cases hlt : c < foldA l
  · simp only [loRunM, if_pos hlt]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (runFoldLow_SG s l tree lf c st n x hpc hgp hl hlt (by omega) harg).conseq (by omega) ?_
      rintro u y k ⟨hnd, ⟨hu1, hu2, hu3⟩, hkc⟩ _
      exact ⟨hu1.trans hret, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide),
        fun a ha => hu3 a (by rngat ha; rng; exact ha.1), fun h => absurd h (by omega), HtS.cost_mono hkc (by omega) le_rfl⟩
    all_goals omega
  · simp only [loRunM, if_neg hlt]
    obtain ⟨helen, hFP⟩ := hhi (by omega)
    have hC : r = 1 + foldC l c ∧ a = 26 ∧ b = 28 := by
      unfold foldC
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    refine (runFoldHigh_SG s l tree lf c st n x es hpc hgp hl (by omega) hc hsn helen harg hFP).conseq (by omega) ?_
    rintro u y k ⟨hnd, hpb, ⟨hu1, hu2, hu3⟩, hkc⟩ _
    exact ⟨hu1.trans hret, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide), hu3, fun _ => hpb, HtS.cost_mono hkc (by omega) le_rfl⟩

set_option maxHeartbeats 600000 in
private theorem lo_step {F l tree lf dst : Nat} {cb : Word} {cs ds : List Nat} {s : MachineState}
    (hl : l < 4) (hlf : lf < htN l) (hF8 : F % 8 = 0) (hFlo : 0x200020 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hdst8 : dst % 8 = 0) (hdstLo : 0x2000 ≤ dst) (hdstHi : dst + 32 * htL l ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : WDigs s ds (htL l))
    {c r a b : Nat} {xs : List (Node × Node)} {t : MachineState} (hc : c < htL l) (I : LoInv F l tree lf dst cb s c xs t)
    (es : List Node) (hes : foldA l ≤ c → es = (xs.map Prod.fst).take (foldA l)) (hR : loRt l c r a b) :
    SimRun signImage t (loOneM l tree lf cs ds es c) (590 + 2 * r + a * (htW l - 1)) (fun u y k =>
      LoInv F l tree lf dst cb s (c + 1) (xs ++ [y]) u ∧ Cost k (820 + 2 * r + b * (htW l - 1)) (htW l - 1)) := by
  have hbd := TreeT.htL_bd hl
  have hN := TreeT.htN_bd hl
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcb_lo : 0x4100 ≤ cb.toNat ∧ cb.toNat + 296 ≤ 0x4830 := by rcases hcb with rfl | rfl | rfl <;> decide
  have hpc0 : t.pc = LO 19 := by rw [I.pc, if_pos hc]
  -- 19..24 -> poly_at
  have sA := lo_steps 19 6 loA (by decide) t hpc0 trivial
  set t1 := loA.res.toState t
  have rA : RegsPreserved [.x5, .x10, .x11] t t1 := SymState.regsPreserved rfl t _
  have mA : ∀ x, t1.getMem x = t.getMem x := SymState.memEq_of_nil rfl t _
  have hcallP : CallAt signImage (LO 25) SG_PC_poly_at := ⟨0xa8cfe0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_open 25 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t2, sCP, pCP, raP, rCP, mCP⟩ := call_step hcallP t1 (by dsimp only [t1]; ev [loA.res])
  have r02 : RegsPreserved [.x1, .x5, .x10, .x11] t t2 := rA.trans rCP (by decide) (by decide)
  have m02 : ∀ x, t2.getMem x = t.getMem x := fun x => (mCP x).trans (mA x)
  have hx10_2 : t2.getReg .x10 = BitVec.ofNat 64 ((lf % 4) * 22 + c + 1) := by
    rw [rCP .x10 (by decide)]; dsimp only [t1]; ev [loA.res, I.r18, I.r27]
    have h1 : (BitVec.ofNat 64 lf &&& 3#64) = BitVec.ofNat 64 (lf % 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl,
          Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by omega)]
    have h2 : BitVec.ofNat 64 (lf % 4) * 22#64 = BitVec.ofNat 64 ((lf % 4) * 22) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, bv_ofNat_toNat_of_lt (by omega), show (22#64 : Word).toNat = 22 from rfl,
          Nat.mod_eq_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    rw [h1, h2, bv_ofNat_add, show 1#64 = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hcs2 : CoefAt t2 cb cs := TreeT.coef_keep (fun x hx => (m02 x).trans (I.mem x hx)) hcs hcb (by
    intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
  have ht2sp : (t2.getReg .x2).toNat = F := by rw [r02 .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hsp2 : StackOK t2 32 := ⟨by rw [ht2sp]; exact hF8, by rw [ht2sp]; omega, by rw [ht2sp]; omega⟩
  obtain ⟨t3, kp, cyp, hkp, hcyp, sPoly, ndStart, ⟨p3, rPoly, mPoly⟩⟩ :=
    polyAt_spec fieldSG t2 pCP ((lf % 4) * 22 + c + 1) cb cs (by omega) hcb hcs2 hsp2 hx10_2 ((rCP .x11 (by decide)).trans (by dsimp only [t1]; ev [loA.res, I.r22]))
  have p3' : t3.pc = LO 26 := by rw [p3, raP]; decide
  have r03 : RegsPreserved callerClob t t3 := r02.trans rPoly (by decide) (fun _ h => h)
  have m03 : MemEqOutside [(F - 32, F)] t t3 := fun x hx => by
    rw [mPoly x (by simp only [stk, ht2sp]; exact hx), m02]
  -- 26..35: setup first run_fold (st = 0, n = W - 1 - d)
  set d := ds.getD c 0 with hd_def
  have hd_lt : d < htW l := hds c
  have hwd3 : t3.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 d := by
    have h1 := fr (a := 0x1260 + 8 * c) m03 (by omega) (by rng; omega)
    have h2 := fr (a := 0x1260 + 8 * c) I.mem (by omega) (by rng; omega)
    have h3 := hw c hc
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at h3
    exact h1.trans (h2.trans h3)
  have r3_3 : t3.getReg .x3 = 0x1000#64 := (r03 .x3 (by decide)).trans I.r3
  have r27_3 : t3.getReg .x27 = BitVec.ofNat 64 c := (r03 .x27 (by decide)).trans I.r27
  have r23_3 : t3.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (r03 .x23 (by decide)).trans I.r23
  have r9_3 : t3.getReg .x9 = BitVec.ofNat 64 tree := (r03 .x9 (by decide)).trans I.r9
  have r21_3 : t3.getReg .x21 = BitVec.ofNat 64 (htW l - 1) := (r03 .x21 (by decide)).trans I.r21
  have sB := lo_steps 26 10 loB (by decide) t3 p3' (by
    ev [loB.res, r3_3, r27_3, sh3, shlN (a := c) (k := 3) (by decide) (by omega), show 4096 + c * 2 ^ 3 + 608 = 0x1260 + 8 * c by omega]
    exact accN0 (by omega) (by omega))
  set t4 := loB.res.toState t3
  have rB : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17, .x25, .x26] t3 t4 := SymState.regsPreserved rfl t3 _
  have mB : ∀ x, t4.getMem x = t3.getMem x := SymState.memEq_of_nil rfl t3 _
  have hcallF1 : CallAt signImage (LO 36) SG_PC_run_fold := ⟨0xffcff0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_open 36 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t5, sCF1, pCF1, raF1, rCF1, mCF1⟩ := call_step hcallF1 t4 (by dsimp only [t4]; ev [loB.res])
  have r35 : RegsPreserved [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17, .x25, .x26] t3 t5 := rB.trans rCF1 (by decide) (by decide)
  have m35 : ∀ x, t5.getMem x = t3.getMem x := fun x => (mCF1 x).trans (mB x)
  have hd_sub : BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d = BitVec.ofNat 64 (htW l - 1 - d) := bv_ofNat_sub (by omega) (by omega)
  have x25_5 : t5.getReg .x25 = BitVec.ofNat 64 d := by
    rw [rCF1 .x25 (by decide)]; dsimp only [t4]; ev [loB.res, r3_3, r27_3, sh3, shlN (a := c) (k := 3) (by decide) (by omega), show 4096 + c * 2 ^ 3 + 608 = 0x1260 + 8 * c by omega, hwd3]
  have x26_5 : t5.getReg .x26 = BitVec.ofNat 64 (htW l - 1 - d) := by
    rw [rCF1 .x26 (by decide)]; dsimp only [t4]; ev [loB.res, r3_3, r27_3, r21_3, sh3, shlN (a := c) (k := 3) (by decide) (by omega), show 4096 + c * 2 ^ 3 + 608 = 0x1260 + 8 * c by omega, hwd3, hd_sub]
  have hstart : BitVec.ofNat 129 (polyAt ((lf % 4) * 22 + c + 1) cs) = startOf cs lf c := by
    unfold startOf; rw [show L_MAX = 22 from rfl, Nat.mul_comm]
  rw [hstart] at ndStart
  have harg1 : ChainArgs t5 l tree lf c 0 (htW l - 1 - d) (startOf cs lf c) := by
    refine ⟨⟨(r35 .x10 (by decide)).trans ndStart.1, (r35 .x11 (by decide)).trans ndStart.2.1, (r35 .x12 (by decide)).trans ndStart.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rCF1 .x13 (by decide)]; dsimp only [t4]; ev [loB.res, r27_3, r23_3]; exact packHdr0_chain l lf c hl (by omega) (by omega)
    · rw [rCF1 .x14 (by decide)]; dsimp only [t4]; ev [loB.res, r9_3]
    · rw [rCF1 .x15 (by decide)]; dsimp only [t4]; ev [loB.res]
    · rw [rCF1 .x16 (by decide)]; dsimp only [t4]; ev [loB.res, r3_3, r27_3, r21_3, sh3, shlN (a := c) (k := 3) (by decide) (by omega), show 4096 + c * 2 ^ 3 + 608 = 0x1260 + 8 * c by omega, hwd3, hd_sub]
    · rw [rCF1 .x17 (by decide)]; dsimp only [t4]; ev [loB.res]
  have hFP5 : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t5 l es else PairBlk t5 l tree es) := fun hge => by
    have hes' := hes hge
    have helen : es.length = foldA l := by rw [hes', List.length_take, List.length_map, I.len]; omega
    refine ⟨helen, ?_⟩
    split_ifs with heq
    · refine ⟨fun i hi => ?_, ((r35 .x24 (by decide)).trans ((r03 .x24 (by decide)).trans I.r24)).trans (by rw [hes', List.take_of_length_le (by rw [List.length_map, I.len]; omega)])⟩
      have hm5 : ∀ o < 16, t5.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = t.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
        (m35 _).trans (fr m03 (by omega) (by rng; omega))
      by_cases hiA : i < foldA l
      · have e1 := I.ends i (by omega)
        have e2 : es.getD i 0 = (xs.getD i 0).1 := by
          rw [hes', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hiA, List.getElem?_map]
          cases xs[i]? <;> rfl
        rw [e2]
        have h0 := hm5 0 (by omega); rw [Nat.add_zero] at h0
        have h8 := hm5 8 (by omega); rw [show 0x1610 + 16 * i + 8 = 0x1618 + 16 * i by omega] at h8
        exact ⟨h0.trans e1.1, h8.trans e1.2⟩
      · have hiEq : i = foldA l := by omega
        subst hiEq
        have e2 : es.getD (foldA l) 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [e2]
        obtain ⟨z0, z8⟩ := I.z19 (by omega)
        have h0 := hm5 0 (by omega); rw [Nat.add_zero] at h0
        have h8 := hm5 8 (by omega); rw [show 0x1610 + 16 * foldA l + 8 = 0x1618 + 16 * foldA l by omega] at h8
        exact ⟨h0.trans z0, h8.trans z8⟩
    · have hP := I.pairs (by omega)
      rw [← hes'] at hP
      exact pairKeep hl hP (fun x hx => (m35 x).trans (m03 x hx)) (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)
  have run1 := lo_runFold hl hc (by omega) pCF1 ((r35 .x3 (by decide)).trans r3_3) (by rw [raF1]) harg1 hR hFP5
  have sPre : Steps signImage t (6 + 1 + kp + 10 + 1) (9 + 1 + cyp + 10 + 1) t5 :=
    ((((sA.trans sCP).trans sPoly).trans sB).trans sCF1).of_eq (by simp only [loA.res, loB.res]) (by simp only [loA.res, loB.res])
  unfold loOneM
  refine TreeT.steps_run (m := (r + a * (htW l - 1 - d)) + (12 + (r + a * d) + 8)) sPre ?_ (by
    rcases hR with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;> omega)
  refine SimRun.bind_flat run1 ?_
  rintro t6 mid k1 ⟨p6, ndMid, rF1, mF1, pb6, hc1⟩ _
  -- 37..47: store mid to dst + 32*c, setup second run_fold (st = W - 1 - d, n = d)
  have r19_6 : t6.getReg .x19 = BitVec.ofNat 64 dst := (rF1 .x19 (by decide)).trans ((r35 .x19 (by decide)).trans ((r03 .x19 (by decide)).trans I.r19))
  have r27_6 : t6.getReg .x27 = BitVec.ofNat 64 c := (rF1 .x27 (by decide)).trans ((r35 .x27 (by decide)).trans r27_3)
  have r23_6 : t6.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (rF1 .x23 (by decide)).trans ((r35 .x23 (by decide)).trans r23_3)
  have r9_6 : t6.getReg .x9 = BitVec.ofNat 64 tree := (rF1 .x9 (by decide)).trans ((r35 .x9 (by decide)).trans r9_3)
  have r25_6 : t6.getReg .x25 = BitVec.ofNat 64 d := (rF1 .x25 (by decide)).trans x25_5
  have r26_6 : t6.getReg .x26 = BitVec.ofNat 64 (htW l - 1 - d) := (rF1 .x26 (by decide)).trans x26_5
  have e5c : BitVec.ofNat 64 c <<< 5 = BitVec.ofNat 64 (32 * c) := by rw [bv_shl_ofNat_eq c 5 (by decide) (by omega)]; congr 1; omega
  have sC1 := lo_steps 37 11 loC1 (by decide) t6 p6 (by
    ev [loC1.res, r19_6, r27_6, sh5, e5c]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set t7 := loC1.res.toState t6
  have rC1 : RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] t6 t7 := SymState.regsPreserved rfl t6 _
  have mC1 : MemEqOutside [(dst + 32 * c, dst + 32 * c + 24)] t6 t7 := memOne (by omega) fun a ha => by
    dsimp only [t7]; ev [loC1.res, r19_6, r27_6, sh5, e5c]
    rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
  have hmid7 : NodeAt t7 (BitVec.ofNat 64 (dst + 32 * c)) mid := by
    have h0 : t7.getMem (BitVec.ofNat 64 (dst + 32 * c)) = nodeLo0 mid := by
      have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x19) (.bin .sll (.reg .x27) (.c 5#64))), 0#64⟩) (ws := loC1.res.st.mem) rfl t6 (by simp)
      dsimp only [t7]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r19_6, r27_6, sh5, e5c, bv_ofNat_add, BitVec.add_zero] at h
      exact h.trans ndMid.1
    have h8 : t7.getMem (BitVec.ofNat 64 (dst + 32 * c) + 8#64) = nodeLo1 mid := by
      have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x19) (.bin .sll (.reg .x27) (.c 5#64))), 8#64⟩) (ws := loC1.res.st.mem) rfl t6 (by simp)
      dsimp only [t7]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r19_6, r27_6, sh5, e5c, bv_ofNat_add] at h
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
      exact h.trans ndMid.2.1
    have h16 : t7.getMem (BitVec.ofNat 64 (dst + 32 * c) + 16#64) = BitVec.ofNat 64 (nodeHiBit mid) := by
      have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x19) (.bin .sll (.reg .x27) (.c 5#64))), 16#64⟩) (ws := loC1.res.st.mem) rfl t6 (by simp)
      dsimp only [t7]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r19_6, r27_6, sh5, e5c, bv_ofNat_add] at h
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
      exact h.trans ndMid.2.2
    exact ⟨h0, h8, h16⟩
  have hcallF2 : CallAt signImage (LO 48) SG_PC_run_fold := ⟨0xfccff0ef#32, _, CodeAt.sub codeAt_SG_ht_leaf_open 48 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t8, sCF2, pCF2, raF2, rCF2, mCF2⟩ := call_step hcallF2 t7 (by dsimp only [t7]; ev [loC1.res])
  have r68 : RegsPreserved [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] t6 t8 := rC1.trans rCF2 (by decide) (by decide)
  have m68 : MemEqOutside [(dst + 32 * c, dst + 32 * c + 24)] t6 t8 := fun a ha => (mCF2 a).trans (mC1 a ha)
  have harg2 : ChainArgs t8 l tree lf c (htW l - 1 - d) d mid := by
    refine ⟨⟨(r68 .x10 (by decide)).trans ndMid.1, (r68 .x11 (by decide)).trans ndMid.2.1, (r68 .x12 (by decide)).trans ndMid.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [rCF2 .x13 (by decide)]; dsimp only [t7]; ev [loC1.res, r27_6, r23_6]; exact packHdr0_chain l lf c hl (by omega) (by omega)
    · rw [rCF2 .x14 (by decide)]; dsimp only [t7]; ev [loC1.res, r9_6]
    · rw [rCF2 .x15 (by decide)]; dsimp only [t7]; ev [loC1.res, r26_6]
    · rw [rCF2 .x16 (by decide)]; dsimp only [t7]; ev [loC1.res, r25_6]
    · rw [rCF2 .x17 (by decide)]; dsimp only [t7]; ev [loC1.res]
  have hFP8 : foldA l ≤ c → es.length = foldA l ∧ (if c = foldA l then EndsIn t8 l es else PairBlk t8 l tree es) := fun hge => by
    obtain ⟨helen, hfp5⟩ := hFP5 hge
    refine ⟨helen, ?_⟩
    split_ifs with heq
    · rw [if_pos heq] at hfp5
      refine ⟨fun i hi => ?_, ((r68 .x24 (by decide)).trans ((rF1 .x24 (by decide)).trans hfp5.2))⟩
      have hm8 : ∀ o < 16, t8.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = t5.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
        (fr m68 (by omega) (by rng; omega)).trans (fr mF1 (by omega) (by rng; omega))
      obtain ⟨e0, e8⟩ := hfp5.1 i hi
      have h0 := hm8 0 (by omega); rw [Nat.add_zero] at h0
      have h8 := hm8 8 (by omega); rw [show 0x1610 + 16 * i + 8 = 0x1618 + 16 * i by omega] at h8
      exact ⟨h0.trans e0, h8.trans e8⟩
    · exact pairKeep hl (pb6 hge) m68 (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)
  have run2 := lo_runFold hl hc (by omega) pCF2 ((r68 .x3 (by decide)).trans ((rF1 .x3 (by decide)).trans ((r35 .x3 (by decide)).trans r3_3))) (by rw [raF2]) harg2 hR hFP8
  refine TreeT.steps_run (m := (r + a * d) + 8) (sC1.trans sCF2) ?_ (by simp only [loC1.res]; omega)
  rw [show (do let fin ← loRunM l tree lf c es (htW l - 1 - d) d mid; pure (fin, mid)) =
      (fun fin => (fin, mid)) <$> loRunM l tree lf c es (htW l - 1 - d) d mid from (map_eq_bind_pure_comp ..).symm]
  refine ((run2.map (fun fin => (fin, mid))).then_steps_var (M := 8) ?_).conseq le_rfl (fun _ _ _ h _ => h)
  rintro t9 _ k2 ⟨fin, ⟨p9, ndFin, rF2, mF2, pb9, hc2⟩, rfl⟩ _
  -- 49..56: store fin to 0x1610 + 16*c, update hiMask, inc c, branch
  have r3_9 : t9.getReg .x3 = 0x1000#64 := (rF2 .x3 (by decide)).trans ((r68 .x3 (by decide)).trans ((rF1 .x3 (by decide)).trans ((r35 .x3 (by decide)).trans r3_3)))
  have r20_9 : t9.getReg .x20 = BitVec.ofNat 64 (htL l) := (rF2 .x20 (by decide)).trans ((r68 .x20 (by decide)).trans ((rF1 .x20 (by decide)).trans ((r35 .x20 (by decide)).trans ((r03 .x20 (by decide)).trans I.r20))))
  have r24_9 : t9.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst)) := (rF2 .x24 (by decide)).trans ((r68 .x24 (by decide)).trans ((rF1 .x24 (by decide)).trans ((r35 .x24 (by decide)).trans ((r03 .x24 (by decide)).trans I.r24))))
  have r27_9 : t9.getReg .x27 = BitVec.ofNat 64 c := (rF2 .x27 (by decide)).trans ((r68 .x27 (by decide)).trans r27_6)
  have e4c : BitVec.ofNat 64 c <<< 4 = BitVec.ofNat 64 (16 * c) := by rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; congr 1; omega
  have sD := lo_steps 49 8 loD (by decide) t9 p9 (by
    ev [loD.res, r3_9, r27_9, sh4, e4c, show 4096 + 16 * c + 1552 = 0x1610 + 16 * c by omega, show 4096 + 16 * c + 1560 = 0x1618 + 16 * c by omega]
    exact ⟨accN0 (by omega) (by omega), accN0 (by omega) (by omega)⟩)
  set t10 := loD.res.toState t9
  have rD : RegsPreserved [.x5, .x6, .x24, .x27] t9 t10 := SymState.regsPreserved rfl t9 _
  have mD : MemEqOutside [(0x1610 + 16 * c, 0x1610 + 16 * c + 16)] t9 t10 := memOne (by omega) fun a ha => by
    dsimp only [t10]; ev [loD.res, r3_9, r27_9, sh4, e4c, show 4096 + 16 * c + 1552 = 0x1610 + 16 * c by omega, show 4096 + 16 * c + 1560 = 0x1618 + 16 * c by omega]
    rw [if_neg (ha _ (by omega) (by omega)), if_neg (ha _ (by omega) (by omega))]
  have rAll : RegsPreserved loClob t t10 :=
    ((((((r03.trans r35 (c := loClob) (by decide) (by decide)).trans rF1 (fun _ h => h) (by decide)).trans r68 (fun _ h => h) (by decide)).trans rF2 (fun _ h => h) (by decide)).trans rD (fun _ h => h) (by decide)))
  have M10 : MemEqOutside [(0x1000, 0x1060), (0x1610 + 16 * c, 0x1610 + 16 * c + 16), (0x3600, 0x38d0), (dst + 32 * c, dst + 32 * c + 24), (F - 32, F)] t t10 := fun a ha => by
    rngat ha
    rw [mD a (by rng; exact ha.2.1), mF2 a (by rng; exact ⟨ha.1, ha.2.2.1⟩), m68 a (by rng; exact ha.2.2.2.1),
        mF1 a (by rng; exact ⟨ha.1, ha.2.2.1⟩), m35, m03 a (by rng; exact ha.2.2.2.2)]
  have p10 : t10.pc = if c + 1 < htL l then LO 19 else LO 57 := by
    dsimp only [t10]; ev [loD.res, r27_9, r20_9]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : c + 1 < htL l <;> simp [hlt] <;> decide
  have r24_10 : t10.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ((xs ++ [(fin, mid)]).map Prod.fst)) := by
    dsimp only [t10]; ev [loD.res, r24_9, r27_9, ndFin.2.2]
    rw [List.map_append, List.map_singleton, show (BitVec.ofNat 64 c).toNat % 64 = c by rw [bv_ofNat_toNat_of_lt (by omega)]; omega,
        show c = (xs.map Prod.fst).length by rw [List.length_map, I.len]]
    exact hiMaskOf_or_append (xs.map Prod.fst) fin (by rw [List.length_map, I.len]; omega)
  have r27_10 : t10.getReg .x27 = BitVec.ofNat 64 (c + 1) := by dsimp only [t10]; ev [loD.res, r27_9]
  have hfin10 : t10.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = nodeLo0 fin ∧ t10.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = nodeLo1 fin := by
    constructor
    · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x3) (.bin .sll (.reg .x27) (.c 4#64))), 1552#64⟩) (ws := loD.res.st.mem) rfl t9 (by simp)
      dsimp only [t10]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r3_9, r27_9, sh4, e4c, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl,
        show (1552#64 : Word) = BitVec.ofNat 64 1552 from rfl, bv_ofNat_add, show 0x1000 + 16 * c + 1552 = 0x1610 + 16 * c by omega] at h
      exact h.trans ndFin.1
    · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x3) (.bin .sll (.reg .x27) (.c 4#64))), 1560#64⟩) (ws := loD.res.st.mem) rfl t9 (by simp)
      dsimp only [t10]; rw [Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, r3_9, r27_9, sh4, e4c, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl,
        show (1560#64 : Word) = BitVec.ofNat 64 1560 from rfl, bv_ofNat_add, show 0x1000 + 16 * c + 1560 = 0x1618 + 16 * c by omega] at h
      exact h.trans ndFin.2.1
  have hmid10 : NodeAt t10 (BitVec.ofNat 64 (dst + 32 * c)) mid :=
    node_frame mD (node_frame mF2 (node_frame (rs := []) (fun a _ => mCF2 a) hmid7 (by omega) (by simp)) (by omega) (by rng; omega)) (by omega) (by rng; omega)
  refine ⟨8, 8, t10, le_rfl, sD, ⟨p10,
    (rD .x2 (by decide)).trans ((rF2 .x2 (by decide)).trans ((r68 .x2 (by decide)).trans ((rF1 .x2 (by decide)).trans ((r35 .x2 (by decide)).trans ((r03 .x2 (by decide)).trans I.r2))))),
    (rD .x3 (by decide)).trans r3_9,
    (rD .x8 (by decide)).trans ((rF2 .x8 (by decide)).trans ((r68 .x8 (by decide)).trans ((rF1 .x8 (by decide)).trans ((r35 .x8 (by decide)).trans ((r03 .x8 (by decide)).trans I.r8))))),
    (rD .x9 (by decide)).trans ((rF2 .x9 (by decide)).trans ((r68 .x9 (by decide)).trans r9_6)),
    (rD .x18 (by decide)).trans ((rF2 .x18 (by decide)).trans ((r68 .x18 (by decide)).trans ((rF1 .x18 (by decide)).trans ((r35 .x18 (by decide)).trans ((r03 .x18 (by decide)).trans I.r18))))),
    (rD .x19 (by decide)).trans ((rF2 .x19 (by decide)).trans ((r68 .x19 (by decide)).trans r19_6)),
    (rD .x20 (by decide)).trans r20_9,
    (rD .x21 (by decide)).trans ((rF2 .x21 (by decide)).trans ((r68 .x21 (by decide)).trans ((rF1 .x21 (by decide)).trans ((r35 .x21 (by decide)).trans r21_3)))),
    (rD .x22 (by decide)).trans ((rF2 .x22 (by decide)).trans ((r68 .x22 (by decide)).trans ((rF1 .x22 (by decide)).trans ((r35 .x22 (by decide)).trans ((r03 .x22 (by decide)).trans I.r22))))),
    (rD .x23 (by decide)).trans ((rF2 .x23 (by decide)).trans ((r68 .x23 (by decide)).trans r23_6)),
    r24_10, r27_10, I.keep.trans rAll (fun _ h => h) (fun _ h => h),
    sgSaved0_keep I.sav M10 (by omega) (by intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
    fun a ha => by
      rngat ha
      exact (M10 a (by rng; exact ⟨ha.1, by omega, ha.2.2.1, by omega, by omega⟩)).trans (I.mem a (by rng; exact ha)),
    by simp [I.len], fun j hj => ?_, fun hle => ?_, fun j hj => ?_, fun hgt => ?_⟩, ?_⟩
  · rw [getD_snoc _ _ _ _ (by simp [I.len]; omega), I.len]
    split_ifs with hlt
    · obtain ⟨e0, e8⟩ := I.ends j hlt
      exact ⟨(fr M10 (by omega) (by rng; omega)).trans e0, (fr M10 (by omega) (by rng; omega)).trans e8⟩
    · obtain rfl : j = c := by omega
      exact hfin10
  · obtain ⟨z0, z8⟩ := I.z19 (by omega)
    exact ⟨(fr M10 (by omega) (by rng; omega)).trans z0, (fr M10 (by omega) (by rng; omega)).trans z8⟩
  · rw [getD_snoc _ _ _ _ (by simp [I.len]; omega), I.len]
    split_ifs with hlt
    · exact node_frame M10 (I.mids j hlt) (by omega) (by rng; omega)
    · obtain rfl : j = c := by omega
      exact hmid10
  · have htk : ((xs ++ [(fin, mid)]).map Prod.fst).take (foldA l) = es := by
      rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; omega)]
    rw [htk]
    exact pairKeep hl (pb9 (by omega)) mD (by intro rng hr; simp only [List.mem_singleton] at hr; subst hr; omega)
  · have hcc := HtS.cost_add (TreeT.cost_steps (6 + 1 + kp + 10 + 1) (9 + 1 + cyp + 10 + 1))
      (HtS.cost_add hc1 (HtS.cost_add (TreeT.cost_steps (loC1.res.steps + 1) (loC1.res.cycles + 1)) (HtS.cost_add hc2 (TreeT.cost_steps 8 8))))
    refine HtS.cost_mono hcc ?_ (by omega)
    simp only [loC1.res]
    rcases hR with ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩ <;> omega

/-- **`CODE_SG_ht_leaf_open`**: computes `htLeafOpenM l tree lf cs ds`, storing `htL l` opened chain values at `dst + 32*c`. -/
theorem sg_htLeafOpen_spec (s : MachineState) (hpc : s.pc = SG_PC_ht_leaf_open)
    (l tree lf dst : Nat) (cs ds : List Nat) (cb : Word) (hl : l < 4) (hlf : lf < htN l)
    (hdst8 : dst % 8 = 0) (hdstLo : 0x2000 ≤ dst) (hdstHi : dst + 32 * htL l ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : WDigs s ds (htL l))
    (hsp : StackOK s 160) (hgp : s.getReg .x3 = 0x1000#64)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 dst)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    SimRun signImage s (htLeafOpenM l tree lf cs ds) 41100 (fun t mids c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (dst, dst + 32 * htL l), stk s 160] ∧
      (∀ i < htL l, NodeAt t (BitVec.ofNat 64 (dst + 32 * i)) (mids.getD i 0)) ∧
      Cost c 48500 (htL l * (htW l - 1))) := by
  have hbd := TreeT.htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi
  -- Prologue: save+0 (16 steps), move regs (10 steps), zeroLoop (144 steps), init (4 steps)
  obtain ⟨t0, s0, p0, u2, r0, sv0, m0⟩ := SgSave.pro_spec (CodeAt.sub codeAt_SG_ht_leaf_open 0 2 (by decide +kernel)) 0 (by decide)
    0xf80#12 0x1ffe68#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩ (by decide) s (hpc.trans (by decide)) F
    (SgSave.sp_sub 128 _ hx2 (by decide) (by decide) (by omega)) (by omega) (by omega)
  have m0' : MemEqOutside [(F, F + 104)] s t0 := SgSave.save_out (by omega) m0 104 (by decide)
  have r0' : RegsPreserved loClob s t0 := fun r hr => r0 r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)
  have s1 := lo_steps 2 10 loP1 (by decide) t0 (p0.trans (by decide)) trivial
  set t1 := loP1.res.toState t0
  have r1 : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] t0 t1 := SymState.regsPreserved rfl t0 _
  have m1 : ∀ x, t1.getMem x = t0.getMem x := SymState.memEq_of_nil rfl t0 _
  have t0_gp : t0.getReg .x3 = 0x1000#64 := (r0 .x3 (by decide) (by decide)).trans hgp
  obtain ⟨t2, s2, p2, r2, z2, m2⟩ := zeroLoop_spec (CodeAt.sub codeAt_SG_ht_leaf_open 12 3 (by decide +kernel))
    0x1600 0x1780 (by decide) (by decide) (by decide) (by decide) 47 0x1600 (by decide) le_rfl (by decide) t1
    (by dsimp only [t1]; ev [loP1.res])
    (by dsimp only [t1]; ev [loP1.res, t0_gp]) (by dsimp only [t1]; ev [loP1.res, t0_gp])
  have s3 := lo_steps 15 4 loP2 (by decide) t2 (p2.trans (by decide)) trivial
  set t3 := loP2.res.toState t2
  have r3 : RegsPreserved [.x5, .x23, .x27] t2 t3 := SymState.regsPreserved rfl t2 _
  have m3 : ∀ x, t3.getMem x = t2.getMem x := SymState.memEq_of_nil rfl t2 _
  have k13 : ∀ r, r ∉ ([.x5, .x23, .x27] : List Reg) → t3.getReg r = t1.getReg r := fun r hr =>
    (r3 r hr).trans (r2 r (by revert hr; cases r <;> decide))
  have m03 : MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t3 := fun a ha => by
    rngat ha; rw [m3, m2 a (by rng; exact ha.1), m1, m0' a (by rng; exact ha.2)]
  have I0 : LoInv F l tree lf dst cb s 0 [] t3 := by
    refine ⟨by rw [if_pos (by omega)]; dsimp only [t3]; ev [loP2.res],
      (k13 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans u2),
      (k13 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans t0_gp),
      (k13 .x8 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x10 (by decide) (by decide), ha0]),
      (k13 .x9 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x11 (by decide) (by decide), ha1]),
      (k13 .x18 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x12 (by decide) (by decide), ha2]),
      (k13 .x19 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x13 (by decide) (by decide), ha3]),
      (k13 .x20 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x14 (by decide) (by decide), ha4]),
      (k13 .x21 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x15 (by decide) (by decide), ha5]),
      (k13 .x22 (by decide)).trans (by dsimp only [t1]; ev [loP1.res, r0 .x16 (by decide) (by decide), ha6]),
      ?_, (k13 .x24 (by decide)).trans (by dsimp only [t1]; ev [loP1.res]; rfl),
      by dsimp only [t3]; ev [loP2.res],
      ((r0'.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun i hi => (fr (rs := [(0x1600, 0x1780)]) (fun a ha => (m3 a).trans (m2 a ha)) (by omega) (by rng; omega)).trans ((m1 _).trans (sv0 i (Nat.zero_le _) hi)),
      fun a ha => by rngat ha; exact m03 a (by rng; exact ⟨ha.2.1, by omega⟩),
      rfl, fun _ h => absurd h (by omega),
      fun _ => ⟨(m3 _).trans (z2 _ (by omega) (by omega) (by omega)), (m3 _).trans (z2 _ (by omega) (by omega) (by omega))⟩,
      fun _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    dsimp only [t3]; ev [loP2.res]
    rw [r2 .x8 (by decide), r2 .x18 (by decide)]
    dsimp only [t1]; ev [loP1.res, r0 .x10 (by decide) (by decide), r0 .x12 (by decide) (by decide), ha0, ha2]; rfl
  -- Chain loops: ordinary (foldA l) + absorbing (3)
  have step := fun c r a b xs t hc I es hes hR =>
    lo_step (tree := tree) hl hlf (by omega) (by omega) sphi hdst8 hdstLo hdstHi hcb hcs hds hw (c := c) (r := r) (a := a) (b := b) (xs := xs) (t := t) hc I es hes hR
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = loOneM l tree lf cs ds [] c := fun c hc => by simp only [f1, loOneM, loRunM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = loOneM l tree lf cs ds es c := fun es c hc => by simp only [f2, loOneM, loRunM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := TreeT.seqM_run (image := signImage) (f := f1) (I := LoInv F l tree lf dst cb s) (n := foldA l)
    (m := 590 + 2 * 32 + 21 * (htW l - 1)) (K := 820 + 2 * 32 + 23 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i 32 21 23 xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩))
    (foldA l) 0 [] t3 (by omega) I0
  have num : foldA l * (590 + 2 * 32 + 21 * (htW l - 1)) + (590 + 2 * 221 + 26 * (htW l - 1) + 2 * (590 + 2 * 45 + 26 * (htW l - 1))) ≤ 40850 ∧
      foldA l * (820 + 2 * 32 + 23 * (htW l - 1)) + (820 + 2 * 221 + 28 * (htW l - 1) + 2 * (820 + 2 * 45 + 28 * (htW l - 1))) ≤ 48200 ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by interval_cases l <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  have hOpenEq : htLeafOpenM l tree lf cs ds =
      seqM f1 (foldA l) 0 >>= fun ws => (fun ys => (ws ++ ys).map Prod.snd) <$> seqM (f2 (ws.map Prod.fst)) 3 (foldA l) := by
    unfold htLeafOpenM; simp only [map_eq_bind_pure_comp, Function.comp_def]; rfl
  rw [hOpenEq]
  refine TreeT.steps_run (m := foldA l * (590 + 2 * 32 + 21 * (htW l - 1)) + ((590 + 2 * 221 + 26 * (htW l - 1) + 2 * (590 + 2 * 45 + 26 * (htW l - 1))) + 17))
    (((s0.trans s1).trans s2).trans s3) ?_ (by simp only [loP1.res, loP2.res]; omega)
  refine SimRun.bind_flat loop1 ?_
  rintro t4 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < htL l → LoInv F l tree lf dst cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → loRt l i r a b →
      SimRun signImage t (f2 (ws.map Prod.fst) i) (590 + 2 * r + a * (htW l - 1)) (fun u y c =>
        (LoInv F l tree lf dst cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
        Cost c (820 + 2 * r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i _ _ _ xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := TreeT.seqM_run_first (image := signImage) (f := f2 (ws.map Prod.fst)) (n := htL l)
    (I := fun i xs t => foldA l < i ∧ LoInv F l tree lf dst cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
    (m := 590 + 2 * 45 + 26 * (htW l - 1)) (K := 820 + 2 * 45 + 28 * (htW l - 1)) (B := htW l - 1)
    (m0 := 590 + 2 * 221 + 26 * (htW l - 1)) (K0 := 820 + 2 * 221 + 28 * (htW l - 1))
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
    2 (foldA l) ws t4 (by omega)
    ((step2 (foldA l) ws t4 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine (loop2.map (fun ys => (ws ++ ys).map Prod.snd)).then_steps_var (M := 17) ?_
  rintro u mids c2 ⟨ys, ⟨⟨-, I, -, -⟩, hc2⟩, rfl⟩ _
  -- Epilogue: 57..58 -> restore+0
  have sE := lo_steps 57 2 loE (by decide) u (by rw [I.pc, if_neg (by omega)]) trivial
  set v := loE.res.toState u
  have rE : RegsPreserved [.x5] u v := SymState.regsPreserved rfl u _
  have mE : ∀ x, v.getMem x = u.getMem x := SymState.memEq_of_nil rfl u _
  have v5 : v.getReg .x5 = BitVec.ofNat 64 (F + 128) := by dsimp only [v]; ev [loE.res, I.r2]
  obtain ⟨w, sR, pR, rR, mR, -⟩ := sgRestore0_spec (s := s) (t := v) (F := F) (N := 128)
    (by dsimp only [v]; ev [loE.res]) (by omega) sphi (by decide) ((rE .x2 (by decide)).trans I.r2) v5 hx2
    (fun i hi => (mE _).trans (I.sav i hi)) (I.keep.trans rE (fun _ h => h) (by decide))
  refine ⟨17, 17, w, le_rfl, (sE.trans sR).of_eq (by simp only [loE.res]) (by simp only [loE.res]),
    ⟨pR, rR, fun a ha => by
      rngat ha; rw [mR, mE, I.mem a (by rng; refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ?_⟩; simp only [stk, hF] at ha; omega)]⟩,
    fun i hi => by
      have hm := I.mids i hi
      have e : ((ws ++ ys).map Prod.snd).getD i 0 = ((ws ++ ys).getD i 0).2 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (ws ++ ys)[i]? <;> rfl
      rw [e]; exact node_frame (rs := []) (fun a _ => (mR a).trans (mE a)) hm (by omega) (by simp),
    HtS.cost_mono (HtS.cost_add (TreeT.cost_steps _ _) (HtS.cost_add hc1 (HtS.cost_add hc2 (TreeT.cost_steps 17 17)))) (by simp only [loP1.res, loP2.res]; omega) (by omega)⟩

end ShrincsGolfCandidate.S2769.Machine.SgLeaf
