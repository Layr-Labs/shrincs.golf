import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.TreeAllRun
import ShrincsGolfCandidate.Match.Machine.SrAll

/-! # Specialized layer-3 keygen routines: `poly_at`, `coefs`, `ht_leaf`, `ht_tree` -/

namespace ShrincsGolfCandidate.S2769.Machine.KgTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT ShrincsGolfCandidate.S2769.Machine.FieldRun

set_option maxRecDepth 8000

private theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j ≤ xs.length) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  by_cases h : j < xs.length
  · rw [if_pos h, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [if_neg h, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

/-! ### Shared 16-byte `ra`-only frame -/

private def save1C : List (BitVec 32) := [0xff010113#32, 0x00113023#32]
private def rest1C : List (BitVec 32) := [0x00013083#32, 0x01010113#32]
shrincs_block save1Sym := symRun {} save1C 0x1000#64 10
shrincs_block rest1Sym := symRun {} rest1C 0x1000#64 10
private theorem save1Ind : allPcIndep save1C = true := rfl
private theorem rest1Ind : allPcIndep rest1C = true := rfl

private theorem sv_addi_kg {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch keygenImage s = some (.base (.ADDI rd rs1 imm))) :
    Steps keygenImage s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem sv_sd_kg {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch keygenImage s = some (.base (.SD rs1 rs2 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    Steps keygenImage s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem sv_getReg_setMem_kg (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem save1_spec {p : Word} (hc : CodeAt keygenImage p save1C) (s : MachineState) (hpc : s.pc = p)
    (F : Nat) (hF8 : F % 8 = 0) (hFlo : 0x50000 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 16)) :
    ∃ t, Steps keygenImage s 2 2 t ∧ t.pc = p + 8#64 ∧ RegsPreserved [.x2] s t ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
      t.getMem (BitVec.ofNat 64 F) = s.getReg .x1 ∧ MemEqOutside [(F, F + 16)] s t := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hse : (signExtend12 0xff0#12).toNat = 2 ^ 64 - 16 := by decide
  have hsub : s.getReg .x2 + signExtend12 0xff0#12 = BitVec.ofNat 64 F := by
    rw [hsp]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hse, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hf0 : fetch keygenImage s = some (.base (.ADDI .x2 .x2 0xff0#12)) := by
    rw [CodeAt.fetch_at hc 0 0xff010113#32 rfl s (hpc.trans (BitVec.add_zero p).symm)]; rfl
  have st0 := sv_addi_kg hf0
  set u := (s.setReg .x2 (s.getReg .x2 + signExtend12 0xff0#12)).setPC (s.pc + 4#64) with hu
  have upc : u.pc = p + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
  have u2 : u.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hsub]
  have u1 : u.getReg .x1 = s.getReg .x1 := by
    rw [hu, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  have hf1 : fetch keygenImage u = some (.base (.SD .x2 .x1 0#12)) := by
    rw [CodeAt.fetch_at hc 1 0x00113023#32 rfl u upc]; rfl
  have haddr : u.getReg .x2 + signExtend12 0#12 = BitVec.ofNat 64 F := by
    rw [u2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (u.getReg .x2 + signExtend12 0#12) 8 = true := by
    rw [haddr]; apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have st1 := sv_sd_kg hf1 hv
  set t := (u.setMem (u.getReg .x2 + signExtend12 0#12) (u.getReg .x1)).setPC (u.pc + 4#64) with ht
  refine ⟨t, st0.trans st1, ?_, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [upc, BitVec.add_assoc]; rfl
  · intro r hr
    have hne : r ≠ .x2 := fun h => hr (by simp [h])
    rw [ht, MachineState.getReg_setPC, sv_getReg_setMem_kg, hu, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hne)]
  · rw [ht, MachineState.getReg_setPC, sv_getReg_setMem_kg, u2]
  · rw [ht, MachineState.getMem_setPC, haddr, MachineState.getMem_setMem_eq, u1]
  · intro a ha
    have ha' := ha _ (List.mem_singleton.mpr rfl); dsimp only at ha'
    have hne : a ≠ BitVec.ofNat 64 F := by
      rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha'; omega
    rw [ht, MachineState.getMem_setPC, haddr, MachineState.getMem_setMem_ne hne, hu,
      MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem rest1_spec {p : Word} (hc : CodeAt keygenImage p (rest1C ++ [0x00008067#32])) (s : MachineState) (hpc : s.pc = p)
    (F : Nat) (hF8 : F % 8 = 0) (hFhi : F + 16 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, Steps keygenImage s 3 3 t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2] s t ∧
      t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 16) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by unfold MEMORY_BYTES; omega
  have s1 := symRun_reloc rest1Sym rest1Ind (by have h := CodeAt.sub hc 0 2 (by decide); rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at h) s hpc (by
    simp only [Result.obligs, rest1Sym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, BitVec.add_zero]
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega)
  set u := rest1Sym.res.st.toState s (rest1Sym.res.pc.eval s + (p - 0x1000#64)) with hu
  have upc : u.pc = p + BitVec.ofNat 64 (4 * 2) := bv_reloc_eq p _ _ rfl
  have u1 : u.getReg .x1 = s.getMem (BitVec.ofNat 64 F) := by
    rw [hu, SymState.toState_getReg]; simp only [rest1Sym.res, RegFile.get, E.eval, hsp, BitVec.add_zero]
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (F + 16) := by
    rw [hu, SymState.toState_getReg]; simp only [rest1Sym.res, RegFile.get, E.eval, BinOp.eval, hsp]; exact bv_ofNat_add F 16
  have ur : RegsPreserved [.x1, .x2] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s2 := Steps.of_ret hc 2 rfl u upc
  refine ⟨_, s1.trans s2, by change u.getReg .x1 &&& ~~~1#64 = _; rw [u1], fun r hr => (MachineState.getReg_setPC ..).trans (ur r hr),
    (MachineState.getReg_setPC ..).trans u1, (MachineState.getReg_setPC ..).trans u2, fun a => (MachineState.getMem_setPC ..).trans (um a)⟩

/-! ### 1. `KG_poly_at` -/

theorem kg_polyAt_spec (s : MachineState) (hpc : s.pc = KG_PC_poly_at) (x : Nat) (cs : List Nat) (hx : x < 2 ^ 32)
    (hcs : CoefAt s ADDR_COEF_A cs) (hsp : StackOK s 16) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = ADDR_COEF_A) :
    ∃ t k cyc, k ≤ 600 ∧ cyc ≤ 760 ∧ Steps keygenImage s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t (.x8 :: .x9 :: callerClob) [stk s 16] := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hlen := hcs.len
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_poly_at 0 2 (by decide +kernel); rwa [show KG_PC_poly_at + BitVec.ofNat 64 (4 * 0) = KG_PC_poly_at from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hspF
  have hA : (ADDR_COEF_A : Word).toNat = 0x4100 := rfl
  have hk : ∀ k < 296, t1.getMem (ADDR_COEF_A + BitVec.ofNat 64 k) = s.getMem (ADDR_COEF_A + BitVec.ofNat 64 k) := fun k hk => m1 _ fun r hr => by
    rw [List.mem_singleton.1 hr, add_nat (by omega), hA]; omega
  have hcs1 : CoefAt t1 ADDR_COEF_A cs := ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    exact ⟨(hk _ (by omega)).trans h0, by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1], by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]⟩,
    (hk 288 (by omega)).trans hcs.last⟩
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_body_gen codeAt_KG_mulmod
    (CodeAt.sub codeAt_KG_poly_at 2 6 (by decide +kernel))
    (by have h := CodeAt.sub codeAt_KG_poly_at 8 3 (by decide +kernel); exact h)
    ⟨0xe35ff0ef#32, _, CodeAt.sub codeAt_KG_poly_at 11 1 (by decide +kernel), rfl, by decide⟩
    (by have h := CodeAt.sub codeAt_KG_poly_at 12 2 (by decide +kernel); exact h)
    (by decide) t1 (p1.trans (by decide)) x ADDR_COEF_A cs hx (Or.inl rfl) hcs1 ((r1 .x10 (by decide)).trans ha0) ((r1 .x11 (by decide)).trans ha1)
  obtain ⟨t3, s3, p3, r3, _, e2', m3⟩ := rest1_spec (CodeAt.sub codeAt_KG_poly_at 14 3 (by decide +kernel)) t2 (p2.trans (by decide)) F (by omega) (by omega) ((r2 .x2 (by decide)).trans e2)
  refine ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, ?_, ?_, ?_, ?_⟩
  · have n2 := nodeRegs_nat (polyAt_lt x cs) v2
    exact ⟨(r3 .x10 (by decide)).trans n2.1, (r3 .x11 (by decide)).trans n2.2.1, (r3 .x12 (by decide)).trans n2.2.2⟩
  · rw [p3, m2, w1]
  · intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact e2'.trans hspF.symm
    · rw [r3 r (by revert hr h2; cases r <;> decide), r2 r hr, r1 r (by revert h2; cases r <;> decide)]
  · intro a ha
    rw [m3, m2, m1 a (by simp only [List.forall_mem_singleton, stk, hFn] at ha ⊢; omega)]

/-! ### 2. `KG_coefs` (`l = 3, tree = 0, m = 4`, `dst = ADDR_COEF_A`) -/

def kgCfClob : List Reg := [.x9, .x18, .x19, .x20, .x21] ++ callerClob

private abbrev KCF (k : Nat) : Word := KG_PC_coefs + BitVec.ofNat 64 (4 * k)
shrincs_block kgCfInitSym := symRun { noAlias := true } ((CODE_KG_coefs.drop 2).take 25) (KCF 2) 40

private theorem divAt_KG : DivAt keygenImage KG_PC_mulmod (KCF 34) :=
  ⟨by decide,
   CodeAt.sub codeAt_KG_coefs 34 8 (by decide +kernel),
   by have h := CodeAt.sub codeAt_KG_coefs 42 1 (by decide +kernel); rwa [show KCF 34 + BitVec.ofNat 64 (4 * 8) = KCF 42 from rfl],
   ⟨0xe9dff0ef#32, _, by have h := CodeAt.sub codeAt_KG_coefs 43 1 (by decide +kernel); rwa [show KCF 34 + BitVec.ofNat 64 (4 * 9) = KCF 43 from rfl], rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_KG_coefs 44 2 (by decide +kernel); rwa [show KCF 34 + BitVec.ofNat 64 (4 * 10) = KCF 44 from rfl],
   ⟨0xe91ff0ef#32, _, by have h := CodeAt.sub codeAt_KG_coefs 46 1 (by decide +kernel); rwa [show KCF 34 + BitVec.ofNat 64 (4 * 12) = KCF 46 from rfl], rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_KG_coefs 47 3 (by decide +kernel); rwa [show KCF 34 + BitVec.ofNat 64 (4 * 13) = KCF 47 from rfl],
   by have h := CodeAt.sub codeAt_KG_coefs 50 5 (by decide +kernel); rwa [show KCF 34 + BitVec.ofNat 64 (4 * 16) = KCF 50 from rfl]⟩

theorem kg_coefs_spec (s : MachineState) (hpc : s.pc = KG_PC_coefs) (seed : BitVec 128) (g : Nat) (hg : g < 103)
    (hsp : StackOK s 16) (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 g) (ha4 : s.getReg .x14 = ADDR_COEF_A) :
    SimRun keygenImage s (coefsM seed 3 0 g) 20000 (fun t cs c =>
      Ret s t kgCfClob [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), stk s 16] ∧
      CoefAt t ADDR_COEF_A cs ∧ cs.length = 9 ∧ Cost c 26500 5) := by
  have hgm : grpLeaves 3 g = 4 := by unfold grpLeaves; simp only [htN]; omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_coefs 0 2 (by decide +kernel); rwa [show KG_PC_coefs + BitVec.ofNat 64 (4 * 0) = KG_PC_coefs from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hspF
  have hgp1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have ha2' : t1.getReg .x12 = BitVec.ofNat 64 g := (r1 .x12 (by decide)).trans ha2
  have ha4' : t1.getReg .x14 = ADDR_COEF_A := (r1 .x14 (by decide)).trans ha4
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
  have s2 := symRun_sound kgCfInitSym (CodeAt.sub codeAt_KG_coefs 2 25 (by decide +kernel)) t1 (p1.trans (by decide)) (by
    simp only [Result.obligs, kgCfInitSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp1, ha4']; decide)
  set t2 := kgCfInitSym.res.toState t1 with ht2
  have p2 : t2.pc = KCF 27 := rfl
  have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x19, .x20] t1 t2 := SymState.regsPreserved rfl t1 _
  have f6 : t2.getReg .x6 = packHdr0 TAG_PRF 0 3 g 0 0 0 := by
    rw [← packHdr0_prfHt 3 g 0 (by decide) (by omega) (by decide)]
    simp only [ht2, Result.toState, SymState.toState_getReg, kgCfInitSym.res, RegFile.get, E.eval, BinOp.eval, ha2']
    rw [show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero]
    rw [show (12288#64 ||| BitVec.ofNat 64 g <<< 16) ||| 1#64 = (1#64 ||| (BitVec.ofNat 64 3 <<< 12)) ||| BitVec.ofNat 64 g <<< 16 by
      rw [BitVec.or_comm 12288#64, BitVec.or_assoc, show (12288#64 ||| 1#64 : Word) = 1#64 ||| (BitVec.ofNat 64 3 <<< 12) by decide, BitVec.or_comm]]
  have fR : PrfRegs t2 := ⟨rfl, rfl, hgp1, rfl, hgp1⟩
  have f12 : t2.getReg .x12 = 0x4000#64 := rfl
  have f13 : t2.getReg .x13 = 4#64 := rfl
  have f18 : t2.getReg .x18 = 0x4000#64 := rfl
  have f19 : t2.getReg .x19 = 0x4100#64 := ha4'
  have f20 : t2.getReg .x20 = BitVec.ofNat 64 (0x4100 + 32 * 9) := by
    simp only [ht2, Result.toState, SymState.toState_getReg, kgCfInitSym.res, RegFile.get, E.eval, BinOp.eval, ha4']; decide
  have fB : PrfBuf t2 seed 0 := by
    have rd3 : ∀ (off : Word) (v : E), readMem { noAlias := true } ⟨some (.reg .x3), off⟩ kgCfInitSym.res.st.mem = some (v, []) →
        t2.getMem (0x1000#64 + off) = v.eval t1 := fun off v hr => by
      rw [← hgp1, ht2, Result.toState, SymState.toState_getMem]; exact readMem_sound hr t1 (by simp)
    exact ⟨rd3 8#64 (.c 0#64) rfl, (rd3 16#64 (.ld (.c 16#64)) rfl).trans hseed1.1,
      (rd3 24#64 (.ld (.c 24#64)) rfl).trans hseed1.2, rd3 32#64 (.c 0#64) rfl, rd3 40#64 (.c 0#64) rfl,
      rd3 48#64 (.c 0#64) rfl, rd3 56#64 (.c 0#64) rfl⟩
  have fL : t2.getMem (ADDR_COEF_A + 288#64) = ADDR_COEF_A + BitVec.ofNat 64 (32 * 8) := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 288#64⟩) (ws := kgCfInitSym.res.st.mem) rfl t1 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, hgp1, ha4'] <;> decide)
    rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, ha4'] at h ⊢; exact h
  have m2 : MemEqOutside [(0x1000, 0x1040), (0x4220, 0x4228)] t1 t2 := by
    refine SymState.memEqOutside t1 _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [kgCfInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hgp1, ha4'] <;> rintro rfl <;> revert h1 h2 <;> decide
  unfold coefsM grpCalls grpCoefs
  rw [hgm]
  have hR := ((cf_prf (CodeAt.sub codeAt_KG_coefs 27 7 (by decide +kernel)) seed 3 0 g 4 0 (by decide) t2 p2 f6 fR f12 f13 fB).map
    (fun as => coefsOf 9 (joinAns as))).then_steps_var (M := 19000) (Q := fun t cs c =>
      Ret s t kgCfClob [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), stk s 16] ∧
      CoefAt t ADDR_COEF_A cs ∧ cs.length = 9 ∧ Cost c 26450 5) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, g9, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : Lims t3 20 (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h; rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * 20) := lt_of_lt_of_le (joinAns_lt as) (by rw [hlen])
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := cf_digs codeAt_KG_mulmod divAt_KG 20 0x4100 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 8 0 (joinAns as) rfl
      t3 (p3.trans (by decide)) g9 ((r3 .x18 (by decide)).trans f18) ((r3 .x19 (by decide)).trans f19) ((r3 .x20 (by decide)).trans f20) hX hL
    have e2_4 : t4.getReg .x2 = BitVec.ofNat 64 F := (r4 .x2 (by decide)).trans ((r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans e2))
    obtain ⟨t5, s5, p5, r5, _, e2_5, m5⟩ := rest1_spec (CodeAt.sub codeAt_KG_coefs 55 3 (by decide +kernel)) t4 (p4.trans (by decide)) F (by omega) (by omega) e2_4
    have M41 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228)] t1 t4 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    refine ⟨_, _, t5, by decide, s4.trans s5, ⟨?_, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_⟩
    · rw [p5, M41 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), w1]
    · intro r hr
      by_cases h2 : r = .x2
      · subst h2; exact e2_5.trans hspF.symm
      · rw [r5 r (by revert hr h2; cases r <;> decide), r4 r (by revert hr; cases r <;> decide), r3 r (by revert hr; cases r <;> decide),
            r2 r (by revert hr; cases r <;> decide), r1 r (by revert h2; cases r <;> decide)]
    · intro a ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, hFn] at ha
      rw [m5, M41 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.1, ha.2.2.1⟩),
          m1 a (by simp only [List.forall_mem_singleton]; omega)]
    · refine ⟨by rw [coefsOf_length]; decide, by rw [coefsOf_length], coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i hi
        rw [← coefsOf_getD 9 _ i hi, Nat.zero_add, ← bv_ofNat_add] at h
        simpa only [NodeAt, m5] using h
      · rw [coefsOf_length, m5, m4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide),
            m3 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; decide), fL]
    · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; constructor <;> omega)
  have hR2 := SimRun.steps_then (s1.trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  refine hR2.conseq (by simp only [kgCfInitSym.res]; decide) ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨hc1, hc2⟩ := h4
  simp only [Cost, ExecCost.add, kgCfInitSym.res, ORACLE_QUERY_RISCV_CYCLES] at hc1 hc2 ⊢
  constructor <;> omega

/-! ### 3. `KG_ht_leaf` (`l = 3, tree = 0, sv = 0, ds = []`) -/

def kgLfClob : List Reg := [.x8, .x9, .x24, .x27] ++ callerClob
private abbrev KLF (k : Nat) : Word := KG_PC_ht_leaf + BitVec.ofNat 64 (4 * k)

shrincs_block kgLfP1Sym := symRun {} ((CODE_KG_ht_leaf.drop 2).take 3) (KLF 2) 10
shrincs_block kgLfZSym := symRun {} ((CODE_KG_ht_leaf.drop 5).take 3) (KLF 5) 10
shrincs_block kgLfI0Sym := symRun {} ((CODE_KG_ht_leaf.drop 8).take 1) (KLF 8) 10
shrincs_block kgLfASym := symRun {} ((CODE_KG_ht_leaf.drop 9).take 7) (KLF 9) 20
shrincs_block kgLfBSym := symRun {} ((CODE_KG_ht_leaf.drop 17).take 9) (KLF 17) 20
shrincs_block kgLfCSym := symRun { noAlias := true } ((CODE_KG_ht_leaf.drop 27).take 9) (KLF 27) 20
shrincs_block kgLfDSym := symRun {} ((CODE_KG_ht_leaf.drop 36).take 1) (KLF 36) 10
shrincs_block kgLfESym := symRun { noAlias := true } ((CODE_KG_ht_leaf.drop 38).take 11) (KLF 38) 30

/-- Zero-fill loop `[0x1600, 0x1780)`. -/
private theorem kg_zero_loop : ∀ n k, k + (n + 1) = 48 → ∀ s : MachineState, s.pc = KLF 5 →
    s.getReg .x5 = BitVec.ofNat 64 (0x1600 + 8 * k) → s.getReg .x6 = 0x1780#64 →
    (∀ i < k, s.getMem (BitVec.ofNat 64 (0x1600 + 8 * i)) = 0#64) →
    ∃ t, Steps keygenImage s (3 * (n + 1)) (3 * (n + 1)) t ∧ t.pc = KLF 8 ∧ RegsPreserved [.x5] s t ∧
      (∀ i < 48, t.getMem (BitVec.ofNat 64 (0x1600 + 8 * i)) = 0#64) ∧ MemEqOutside [(0x1600, 0x1780)] s t
  | 0, k, hk, s, hpc, h5, h6, hz => by
    obtain rfl : k = 47 := by omega
    have s1 := symRun_sound kgLfZSym (CodeAt.sub codeAt_KG_ht_leaf 5 3 (by decide +kernel)) s hpc (by
      simp only [Result.obligs, kgLfZSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
    set t := kgLfZSym.res.toState s with ht
    have p1 : t.pc = KLF 8 := by
      simp only [ht, Result.toState, SymState.toState_pc, kgLfZSym.res, E.eval, BinOp.eval, h5, h6]; decide
    have m1 : ∀ a, a ≠ BitVec.ofNat 64 (0x1600 + 8 * 47) → t.getMem a = s.getMem a := fun a ha => by
      rw [ht, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
      intro kv hkv; simp only [kgLfZSym.res, List.mem_singleton] at hkv; subst hkv
      simpa only [Addr.eval, E.eval, h5, BitVec.add_zero] using ha
    have m47 : t.getMem (BitVec.ofNat 64 (0x1600 + 8 * 47)) = 0#64 := by
      rw [ht, Result.toState, SymState.toState_getMem]; simp only [kgLfZSym.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    refine ⟨t, s1, p1, SymState.regsPreserved rfl s _, fun i hi => ?_, fun a ha => m1 a ?_⟩
    · by_cases h : i = 47
      · subst h; exact m47
      · exact (m1 _ (by intro e; replace e := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at e; omega)).trans (hz i (by omega))
    · simp only [List.forall_mem_singleton] at ha; rintro rfl; revert ha; decide
  | n + 1, k, hk, s, hpc, h5, h6, hz => by
    have s1 := symRun_sound kgLfZSym (CodeAt.sub codeAt_KG_ht_leaf 5 3 (by decide +kernel)) s hpc (by
      simp only [Result.obligs, kgLfZSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, BitVec.add_zero]
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> (try unfold MEMORY_BYTES) <;> omega)
    set t1 := kgLfZSym.res.toState s with ht1
    have h5' : t1.getReg .x5 = BitVec.ofNat 64 (0x1600 + 8 * (k + 1)) := by
      simp only [ht1, Result.toState, SymState.toState_getReg, kgLfZSym.res, RegFile.get, E.eval, BinOp.eval, h5]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
    have hlt : (BitVec.ofNat 64 (0x1600 + 8 * (k + 1))).ult 0x1780#64 = true := by
      rw [bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [decide_eq_true_eq]; omega
    have p1 : t1.pc = KLF 5 := by
      simp only [ht1, Result.toState, SymState.toState_pc, kgLfZSym.res, E.eval, BinOp.eval, CmpOp.eval, h5, h6]
      have ha : BitVec.ofNat 64 (0x1600 + 8 * k) + 8#64 = BitVec.ofNat 64 (0x1600 + 8 * (k + 1)) := by
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
      rw [ha, hlt]
      decide
    have r1 : RegsPreserved [.x5] s t1 := SymState.regsPreserved rfl s _
    have m1 : ∀ a, a ≠ BitVec.ofNat 64 (0x1600 + 8 * k) → t1.getMem a = s.getMem a := fun a ha => by
      rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
      intro kv hkv; simp only [kgLfZSym.res, List.mem_singleton] at hkv; subst hkv
      simpa only [Addr.eval, E.eval, h5, BitVec.add_zero] using ha
    have mk : t1.getMem (BitVec.ofNat 64 (0x1600 + 8 * k)) = 0#64 := by
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [kgLfZSym.res, memEval, Addr.eval, E.eval, h5, BitVec.add_zero, beq_self_eq_true, ↓reduceIte]
    have hz1 : ∀ i < k + 1, t1.getMem (BitVec.ofNat 64 (0x1600 + 8 * i)) = 0#64 := fun i hi => by
      by_cases h : i = k
      · subst h; exact mk
      · exact (m1 _ (by intro e; replace e := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at e; omega)).trans (hz i (by omega))
    obtain ⟨t2, s2, p2, r2, hz2, m2⟩ := kg_zero_loop n (k + 1) (by omega) t1 p1 h5' ((r1 .x6 (by decide)).trans h6) hz1
    refine ⟨t2, (s1.trans s2).of_eq (by simp only [kgLfZSym.res]; omega) (by simp only [kgLfZSym.res]; omega), p2,
      r1.trans r2 (fun _ h => h) (fun _ h => h), hz2, fun a ha => (m2 a ha).trans (m1 a ?_)⟩
    simp only [List.forall_mem_singleton] at ha; rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega

/-- When `ds = []`, `oneChainM` runs a single 42-step chain and duplicates its result. -/
private theorem oneChainM_nil (lf c : Nat) (cs : List Nat) (es : List Node) :
    TreeT.oneChainM 3 0 lf cs [] es c = (fun x => (x, x)) <$> TreeT.runM 3 0 lf c es 0 42 (startOf cs lf c) := by
  simp only [TreeT.oneChainM, List.getD_nil, htW, Nat.sub_zero, TreeT.runM]
  split_ifs
  · simp [htChainM, seqM]
  · simp [foldChainM, seqM]

/-- Invariant across the 22 chains of `KG_ht_leaf`. -/
private structure KgLeafInv (F lf : Nat) (s : MachineState) (c : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if c < 22 then KLF 9 else KLF 36
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r23 : t.getReg .x23 = BitVec.ofNat 64 lf
  r27 : t.getReg .x27 = BitVec.ofNat 64 c
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved (.x2 :: kgLfClob) s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x19c0), (F, F + 16), (F - 16, F)] s t
  ra : t.getMem (BitVec.ofNat 64 F) = s.getReg .x1
  len : xs.length = c
  ends : ∀ j < c, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero15 : c ≤ 15 → t.getMem 0x1700#64 = 0#64 ∧ t.getMem 0x1708#64 = 0#64
  pairs : 15 < c → PairBlk t 3 0 ((xs.take 15).map Prod.fst)

private theorem seqM_congr {α : Type} (f g : Nat → OracleComp HashSpec α) :
    ∀ n k, (∀ i, k ≤ i → i < k + n → f i = g i) → seqM f n k = seqM g n k
  | 0, _, _ => rfl
  | n + 1, k, h => by simp only [seqM, h k le_rfl (by omega), seqM_congr f g n (k + 1) (fun i h1 h2 => h i (by omega) (by omega))]

set_option maxHeartbeats 400000 in
private theorem kg_leaf_step (F lf : Nat) (cs : List Nat) (s : MachineState) (hlf : lf < 412)
    (hF8 : F % 8 = 0) (hFlo : 0x200010 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES) (hcs : CoefAt s ADDR_COEF_A cs)
    (c : Nat) (xs : List (Node × Node)) (t : MachineState) (hc : c < 22) (I : KgLeafInv F lf s c xs t)
    (es : List Node) (hes : 15 ≤ c → es = (xs.take 15).map Prod.fst) {r a b : Nat} (hR : TreeT.Rt 3 c r a b) :
    SimRun keygenImage t (TreeT.oneChainM 3 0 lf cs [] es c) (640 + r + 42 * a) (fun u y k =>
      KgLeafInv F lf s (c + 1) (xs ++ [y]) u ∧ Cost k (810 + r + 42 * b) 42) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hcsT : CoefAt t ADDR_COEF_A cs := by
    have hclen := hcs.len
    have hA : (ADDR_COEF_A : Word).toNat = 0x4100 := rfl
    have hk : ∀ k < 296, t.getMem (ADDR_COEF_A + BitVec.ofNat 64 k) = s.getMem (ADDR_COEF_A + BitVec.ofNat 64 k) := fun k hk => I.mem _ (by
      rw [add_nat (by omega), hA]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    exact ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
      obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
      rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
      exact ⟨(hk _ (by omega)).trans h0, by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1], by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]⟩,
      (hk 288 (by omega)).trans hcs.last⟩
  -- A: 9..15
  have sA := symRun_sound kgLfASym (CodeAt.sub codeAt_KG_ht_leaf 9 7 (by decide +kernel)) t (by rw [I.pc, if_pos hc]) trivial
  set t1 := kgLfASym.res.toState t
  have rA : RegsPreserved [.x5, .x10, .x11] t t1 := SymState.regsPreserved rfl t _
  have mA : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have x10_1 : t1.getReg .x10 = BitVec.ofNat 64 ((lf % 4) * 22 + c + 1) := by
    simp only [t1, Result.toState, SymState.toState_getReg, kgLfASym.res, RegFile.get, E.eval, BinOp.eval, I.r23, I.r27]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have : lf &&& 3 = lf % 4 := by
      simpa only [show 2 ^ 2 - 1 = 3 by rfl] using Nat.and_two_pow_sub_one_eq_mod lf 2
    rw [Nat.mod_eq_of_lt (show lf < 18446744073709551616 by omega), Nat.mod_eq_of_lt (show c < 18446744073709551616 by omega), this]; omega
  have x11_1 : t1.getReg .x11 = ADDR_COEF_A := rfl
  -- call poly_at at idx 16
  have hcallP : CallAt keygenImage (KLF 16) KG_PC_poly_at := ⟨0xf7dff0ef#32, _, CodeAt.sub codeAt_KG_ht_leaf 16 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t2, sC1, pC1, ra1, rC1, mC1⟩ := call_step hcallP t1 rfl
  have sp2 : (t2.getReg .x2).toNat = F := by rw [rC1 .x2 (by decide), rA .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hcs2 : CoefAt t2 ADDR_COEF_A cs := ⟨hcsT.pos, hcsT.len, hcsT.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcsT.mem j hj; exact ⟨(mC1 _).trans ((mA _).trans h0), (mC1 _).trans ((mA _).trans h1), (mC1 _).trans ((mA _).trans h2)⟩,
    (mC1 _).trans ((mA _).trans hcsT.last)⟩
  obtain ⟨t3, kp, cycp, hkp, hcycp, sP, vP, pP, rP, mP⟩ := kg_polyAt_spec t2 pC1 ((lf % 4) * 22 + c + 1) cs (by omega) hcs2
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; omega⟩ ((rC1 .x10 (by decide)).trans x10_1) ((rC1 .x11 (by decide)).trans x11_1)
  have p3 : t3.pc = KLF 17 := by rw [pP, ra1]; decide
  have r3 : RegsPreserved (.x8 :: .x9 :: callerClob) t t3 :=
    (rA.trans rC1 (c := .x8 :: .x9 :: callerClob) (by decide) (by decide)).trans rP (fun _ h => h) (fun _ h => h)
  have m3 : MemEqOutside [(F - 16, F)] t t3 := fun a ha => by
    rw [mP a (by simp only [List.forall_mem_singleton, stk, sp2] at ha ⊢; exact ha), mC1, mA]
  -- B: 17..25
  have sB := symRun_sound kgLfBSym (CodeAt.sub codeAt_KG_ht_leaf 17 9 (by decide +kernel)) t3 p3 trivial
  set t4 := kgLfBSym.res.toState t3
  have rB : RegsPreserved [.x5, .x13, .x14, .x15, .x16, .x17] t3 t4 := SymState.regsPreserved rfl t3 _
  have mB : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have r4 : RegsPreserved (.x8 :: .x9 :: callerClob) t t4 := r3.trans rB (fun _ h => h) (by decide)
  have hdr4 : t4.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 := by
    have r23' : t3.getReg .x23 = BitVec.ofNat 64 lf := (r3 .x23 (by decide)).trans I.r23
    have r27' : t3.getReg .x27 = BitVec.ofNat 64 c := (r3 .x27 (by decide)).trans I.r27
    rw [← packHdr0_fHt 3 lf c (by decide) (by omega) (by omega)]
    simp only [t4, Result.toState, SymState.toState_getReg, kgLfBSym.res, RegFile.get, E.eval, BinOp.eval, r23', r27']
    rw [show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl,
        show (BitVec.ofNat 64 3 : Word) <<< 12 = 12288#64 from by decide]
  have arg4 : ChainArgs t4 3 0 lf c 0 42 (startOf cs lf c) := by
    have hst : startOf cs lf c = BitVec.ofNat 129 (polyAt ((lf % 4) * 22 + c + 1) cs) := by
      unfold startOf; simp only [L_MAX, Nat.mul_comm]
    rw [hst]
    exact ⟨⟨(rB .x10 (by decide)).trans vP.1, (rB .x11 (by decide)).trans vP.2.1, (rB .x12 (by decide)).trans vP.2.2⟩, hdr4, rfl, rfl, rfl, rfl⟩
  -- call run_fold at idx 26
  have hcallF : CallAt keygenImage (KLF 26) KG_PC_run_fold := ⟨0x118000ef#32, _, CodeAt.sub codeAt_KG_ht_leaf 26 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t5, sC2, pC2, ra2, rC2, mC2⟩ := call_step hcallF t4 rfl
  have r5 : RegsPreserved (.x8 :: .x9 :: callerClob) t t5 := r4.trans rC2 (fun _ h => h) (by decide)
  have m5 : MemEqOutside [(F - 16, F)] t t5 := fun a ha => (mC2 a).trans ((mB a).trans (m3 a ha))
  have arg5 : ChainArgs t5 3 0 lf c 0 42 (startOf cs lf c) :=
    ⟨⟨(rC2 .x10 (by decide)).trans arg4.node.1, (rC2 .x11 (by decide)).trans arg4.node.2.1, (rC2 .x12 (by decide)).trans arg4.node.2.2⟩,
      (rC2 .x13 (by decide)).trans arg4.hdr, (rC2 .x14 (by decide)).trans arg4.tree, (rC2 .x15 (by decide)).trans arg4.st,
      (rC2 .x16 (by decide)).trans arg4.n, (rC2 .x17 (by decide)).trans arg4.z⟩
  have hgp5 : t5.getReg .x3 = 0x1000#64 := (r5 .x3 (by decide)).trans I.r3
  have sPre := (((sA.trans sC1).trans sP).trans sB).trans sC2
  have hrun : SimRun keygenImage t5 (TreeT.runM 3 0 lf c es 0 42 (startOf cs lf c)) (r + 42 * a) (fun u y k =>
      u.pc = KLF 27 ∧ NodeRegs u .x10 .x11 .x12 y ∧ RegsPreserved callerClob t5 u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1780, 0x19c0)] t5 u ∧ (15 ≤ c → PairBlk u 3 0 es) ∧ Cost k (r + 42 * b) 42) := by
    by_cases h15 : c < 15
    · simp only [TreeT.runM, foldA, htL, if_pos h15]
      obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
      · refine (runFoldLow_KG t5 3 0 lf c 0 42 (startOf cs lf c) pC2 hgp5 (by decide) h15 (by decide) arg5).conseq (by omega) ?_
        rintro u y k ⟨hnd, ⟨hu1, hu2, hu3⟩, hkc⟩ _
        exact ⟨by rw [hu1, ra2]; decide, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide),
          fun a ha => hu3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; exact ha.1),
          fun h => absurd h (by omega), cost_mono hkc (by omega) (by omega)⟩
      all_goals (simp only [foldA, htL] at z; omega)
    · have hFA : foldA 3 = 15 := by decide
      have hFM : foldM 3 = 8 := by decide
      simp only [TreeT.runM, hFA, if_neg h15]
      have hes' := hes (by omega)
      have helen : es.length = foldA 3 := by rw [hes', List.length_map, List.length_take, I.len, hFA]; omega
      have hFP : if c = foldA 3 then EndsIn t5 3 es else PairBlk t5 3 0 es := by
        split_ifs with heq
        · rw [hFA] at heq
          refine ⟨fun i hi => ?_, ((r5 .x24 (by decide)).trans I.hi).trans ?_⟩
          · have hi16 : i < 16 := by rw [hFM] at hi; exact hi
            have hm5 : ∀ o < 16, t5.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = t.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
              m5 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            by_cases hi15 : i < 15
            · have e1 := I.ends i (by omega)
              have e2 : es.getD i 0 = (xs.getD i 0).1 := by
                rw [hes', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi15]
                cases xs[i]? <;> rfl
              rw [e2]
              have z0 := hm5 0 (by omega); rw [Nat.add_zero] at z0
              have z8 := hm5 8 (by omega); rw [show 0x1610 + 16 * i + 8 = 0x1618 + 16 * i by omega] at z8
              exact ⟨z0.trans e1.1, z8.trans e1.2⟩
            · obtain rfl : i = 15 := by omega
              have e2 : es.getD 15 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [helen]; decide)]; rfl
              rw [e2]; obtain ⟨z0, z8⟩ := I.zero15 (by omega)
              have h0 := hm5 0 (by omega); have h8 := hm5 8 (by omega)
              exact ⟨h0.trans z0, h8.trans z8⟩
          · rw [hes', List.take_of_length_le (by rw [I.len]; omega)]
        · rw [hFA] at heq
          have hP := I.pairs (by omega)
          rw [← hes'] at hP
          exact TreeT.pairKeep (by decide) hP m5 (by simp only [List.forall_mem_singleton]; omega)
      have hC : r = 1 + foldC 3 c ∧ a = 26 ∧ b = 28 := by
        unfold TreeT.Rt at hR
        unfold foldC
        rw [hFA] at hR ⊢
        rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
        · omega
        · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hC
      refine (runFoldHigh_KG t5 3 0 lf c 0 42 (startOf cs lf c) es pC2 hgp5 (by decide) (by rw [hFA]; omega) (by show c < 22; omega) (by show 0 + 42 ≤ htW 3 - 1; decide) helen arg5 hFP).conseq (by omega) ?_
      rintro u y k ⟨hnd, hpb, ⟨hu1, hu2, hu3⟩, hkc⟩ _
      exact ⟨by rw [hu1, ra2]; decide, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide), hu3, fun _ => hpb, cost_mono hkc (by omega) (by omega)⟩
  rw [oneChainM_nil]
  refine SimRun.steps_then sPre ((hrun.map (fun x => (x, x))).then_steps_var (M := 9)
    (Q := fun u y k => KgLeafInv F lf s (c + 1) (xs ++ [y]) u ∧ Cost k (r + 42 * b + 9) 42) ?_) |>.conseq (by simp only [kgLfASym.res, kgLfBSym.res]; omega) ?_
  · rintro t6 y k ⟨x, ⟨p6, v6, r6, m6, pb6, hc6⟩, rfl⟩ -
    have r27_6 : t6.getReg .x27 = BitVec.ofNat 64 c := (r6 .x27 (by decide)).trans ((r5 .x27 (by decide)).trans I.r27)
    have r3_6 : t6.getReg .x3 = 0x1000#64 := (r6 .x3 (by decide)).trans hgp5
    have r24_6 : t6.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst)) := (r6 .x24 (by decide)).trans ((r5 .x24 (by decide)).trans I.hi)
    have hsh : BitVec.ofNat 64 c <<< 4 = BitVec.ofNat 64 (16 * c) := by rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; congr 1; omega
    have h4m : (4#64 : Word).toNat % 64 = 4 := rfl
    have haddr : (0x1000#64 + (BitVec.ofNat 64 c <<< ((4#64 : Word).toNat % 64)) : Word) = BitVec.ofNat 64 (0x1000 + 16 * c) := by
      rw [h4m, hsh, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]
    have haddr0 : BitVec.ofNat 64 (0x1000 + 16 * c) + 1552#64 = BitVec.ofNat 64 (0x1610 + 16 * c) := by
      rw [show (1552#64 : Word) = BitVec.ofNat 64 1552 from rfl, bv_ofNat_add]; congr 1; omega
    have haddr8 : BitVec.ofNat 64 (0x1000 + 16 * c) + 1560#64 = BitVec.ofNat 64 (0x1618 + 16 * c) := by
      rw [show (1560#64 : Word) = BitVec.ofNat 64 1560 from rfl, bv_ofNat_add]; congr 1; omega
    have sC := symRun_sound kgLfCSym (CodeAt.sub codeAt_KG_ht_leaf 27 9 (by decide +kernel)) t6 p6 (by
      simp only [Result.obligs, kgLfCSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, r3_6, r27_6, haddr, haddr0, haddr8]
      constructor <;> apply accessValid_of_nat <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    set t7 := kgLfCSym.res.toState t6 with ht7
    have rC : RegsPreserved [.x5, .x6, .x24, .x27] t6 t7 := SymState.regsPreserved rfl t6 _
    have p7 : t7.pc = if c + 1 < 22 then KLF 9 else KLF 36 := by
      simp only [ht7, Result.toState, SymState.toState_pc, kgLfCSym.res, E.eval, BinOp.eval, CmpOp.eval, r27_6]
      rw [bv_ofNat_add, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (22#64 : Word).toNat = 22 from rfl]
      by_cases hlt : c + 1 < 22
      · rw [if_pos hlt, if_pos (decide_eq_true hlt)]; decide
      · rw [if_neg hlt, if_neg (by rw [decide_eq_true_eq]; exact hlt)]; decide
    have r27_7 : t7.getReg .x27 = BitVec.ofNat 64 (c + 1) := by
      simp only [ht7, Result.toState, SymState.toState_getReg, kgLfCSym.res, RegFile.get, E.eval, BinOp.eval, r27_6]; exact bv_ofNat_add c 1
    have r24_7 : t7.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ((xs ++ [(x, x)]).map Prod.fst)) := by
      simp only [ht7, Result.toState, SymState.toState_getReg, kgLfCSym.res, RegFile.get, E.eval, BinOp.eval, r24_6, r27_6, v6.2.2]
      rw [List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map, I.len]; omega),
        List.length_map, I.len, show (BitVec.ofNat 64 c).toNat % 64 = c by rw [bv_ofNat_toNat_of_lt (by omega)]; omega]
    have mC : MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] t6 t7 := by
      refine SymState.memEqOutside t6 _ fun kv hkv a ha => ?_
      simp only [List.forall_mem_singleton] at ha
      simp only [kgLfCSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, r3_6, r27_6, haddr, haddr0, haddr8] <;> rintro rfl <;>
        (rw [bv_ofNat_toNat_of_lt (by omega)] at ha; omega)
    have hne08 : BitVec.ofNat 64 (0x1610 + 16 * c) ≠ BitVec.ofNat 64 (0x1618 + 16 * c) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    have st0 : t7.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = nodeLo0 x := by
      simp only [ht7, Result.toState_getMem, memEval, kgLfCSym.res, Addr.eval, E.eval, BinOp.eval, r3_6, r27_6, haddr, haddr0, haddr8, if_neg hne08, ite_true]
      exact v6.1
    have st8 : t7.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = nodeLo1 x := by
      simp only [ht7, Result.toState_getMem, memEval, kgLfCSym.res, Addr.eval, E.eval, BinOp.eval, r3_6, r27_6, haddr, haddr0, haddr8, ite_true]
      exact v6.2.1
    have rAll : RegsPreserved kgLfClob t t7 := ((r5.trans r6 (c := kgLfClob) (by decide) (by decide)).trans rC (fun _ h => h) (by decide))
    have mAll : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x19c0), (F - 16, F)] t t7 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mC a (by simp only [List.forall_mem_singleton]; omega),
          m6 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, by omega⟩),
          m5 a (by simp only [List.forall_mem_singleton]; exact ha.2.2)]
    refine ⟨9, 9, t7, le_rfl, sC, ⟨p7, (rAll .x2 (by decide)).trans I.r2, (rAll .x3 (by decide)).trans I.r3,
      (rAll .x23 (by decide)).trans I.r23, r27_7, r24_7, I.keep.trans rAll (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h),
      fun a ha => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
        exact (mAll a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.1, ha.2.2.2⟩)).trans (I.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ha)),
      (mAll _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans I.ra,
      by simp [I.len], fun j hj => ?_, fun h15 => ?_, fun h15 => ?_⟩, ?_⟩
    · have hlen := I.len
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · have e := I.ends j h
        have hm' : ∀ o < 16, t7.getMem (BitVec.ofNat 64 (0x1610 + 16 * j + o)) = t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j + o)) := fun o ho => by
          rw [mC _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              m6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              m5 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        have z0 := hm' 0 (by omega); rw [Nat.add_zero] at z0
        have z8 := hm' 8 (by omega); rw [show 0x1610 + 16 * j + 8 = 0x1618 + 16 * j by omega] at z8
        exact ⟨z0.trans e.1, z8.trans e.2⟩
      · obtain rfl : j = c := by omega
        exact ⟨st0, st8⟩
    · have h0 := I.zero15 (by omega)
      have hm' : ∀ a : Word, a.toNat = 0x1700 ∨ a.toNat = 0x1708 → t7.getMem a = t.getMem a := fun a ha => by
        rw [mC a (by simp only [List.forall_mem_singleton]; omega),
            m6 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
            m5 a (by simp only [List.forall_mem_singleton]; omega)]
      exact ⟨(hm' 0x1700#64 (by decide)).trans h0.1, (hm' 0x1708#64 (by decide)).trans h0.2⟩
    · have hlen := I.len
      have htk : ((xs ++ [(x, x)]).take 15).map Prod.fst = es := by
        rw [hes (by omega), List.take_append_of_le_length (by omega)]
      rw [htk]
      exact TreeT.pairKeep (by decide) (pb6 (by omega)) mC (by simp only [List.forall_mem_singleton]; omega)
    · exact cost_mono (cost_add hc6 (cost_steps _ _)) (by omega) (by omega)
  · rintro u y k ⟨k', ⟨h1, h2⟩, -, rfl⟩ _
    exact ⟨h1, cost_mono (cost_add (cost_steps _ _) h2) (by simp only [kgLfASym.res, kgLfBSym.res]; omega) (by omega)⟩

theorem kg_htLeaf_spec (s : MachineState) (hpc : s.pc = KG_PC_ht_leaf) (lf : Nat) (cs : List Nat) (hlf : lf < 412)
    (hcs : CoefAt s ADDR_COEF_A cs) (hsp : StackOK s 32) (hgp : s.getReg .x3 = 0x1000#64) (h23 : s.getReg .x23 = BitVec.ofNat 64 lf) :
    SimRun keygenImage s (htLeafM 3 0 lf cs []) 41000 (fun t r c =>
      Ret s t kgLfClob [(0x1000, 0x1060), (0x1600, 0x19c0), stk s 32] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ r.1.toNat < MERKLE_RADIX ∧ Cost c 46600 (22 * 42 + 2)) := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_ht_leaf 0 2 (by decide +kernel); rwa [show KG_PC_ht_leaf + BitVec.ofNat 64 (4 * 0) = KG_PC_ht_leaf from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hspF
  have s2 := symRun_sound kgLfP1Sym (CodeAt.sub codeAt_KG_ht_leaf 2 3 (by decide +kernel)) t1 (p1.trans (by decide)) trivial
  set t2 := kgLfP1Sym.res.toState t1
  have r2 : RegsPreserved [.x5, .x6, .x24] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have h5_2 : t2.getReg .x5 = BitVec.ofNat 64 (0x1600 + 8 * 0) := by
    simp only [t2, Result.toState, SymState.toState_getReg, kgLfP1Sym.res, RegFile.get, E.eval, BinOp.eval, r1 .x3 (by decide), hgp]; decide
  have h6_2 : t2.getReg .x6 = 0x1780#64 := by
    simp only [t2, Result.toState, SymState.toState_getReg, kgLfP1Sym.res, RegFile.get, E.eval, BinOp.eval, r1 .x3 (by decide), hgp]; decide
  obtain ⟨t3, s3, p3, r3, hz3, m3⟩ := kg_zero_loop 47 0 rfl t2 rfl h5_2 h6_2 (fun _ h => absurd h (by omega))
  have s4 := symRun_sound kgLfI0Sym (CodeAt.sub codeAt_KG_ht_leaf 8 1 (by decide +kernel)) t3 p3 trivial
  set t4 := kgLfI0Sym.res.toState t3
  have r4 : RegsPreserved [.x27] t3 t4 := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have aPre := ((s1.trans s2).trans s3).trans s4
  have I0 : KgLeafInv F lf s 0 [] t4 := ⟨rfl, (r4 .x2 (by decide)).trans ((r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans e2)),
    (r4 .x3 (by decide)).trans ((r3 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp))),
    (r4 .x23 (by decide)).trans ((r3 .x23 (by decide)).trans ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans h23))),
    rfl, (r4 .x24 (by decide)).trans (r3 .x24 (by decide)),
    fun r hr => by rw [r4 r (by revert hr; cases r <;> decide), r3 r (by revert hr; cases r <;> decide), r2 r (by revert hr; cases r <;> decide), r1 r (by revert hr; cases r <;> decide)],
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m4, m3 a (by simp only [List.forall_mem_singleton]; omega), m2, m1 a (by simp only [List.forall_mem_singleton]; exact ha.2.2.1)],
    (m4 _).trans ((m3 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans ((m2 _).trans w1)),
    rfl, fun _ h => absurd h (by omega), fun _ => ⟨(m4 _).trans (hz3 32 (by decide)), (m4 _).trans (hz3 33 (by decide))⟩,
    fun h => absurd h (by omega)⟩
  have step := kg_leaf_step F lf cs s hlf (by omega) (by omega) (by omega) hcs
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM 3 0 lf c 0 42 (startOf cs lf c)
    let fin ← htChainM 3 0 lf c 42 0 mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM 3 0 lf c es 0 42 (startOf cs lf c)
    let fin ← foldChainM 3 0 lf c es 42 0 mid
    pure (fin, mid)
  have e1 : ∀ c < 15, f1 c = TreeT.oneChainM 3 0 lf cs [] [] c := fun c hc => by simp only [f1, TreeT.oneChainM, TreeT.runM, foldA, htL, htW, List.getD_nil, Nat.sub_zero, if_pos hc]
  have e2 : ∀ es c, 15 ≤ c → f2 es c = TreeT.oneChainM 3 0 lf cs [] es c := fun es c hc => by simp only [f2, TreeT.oneChainM, TreeT.runM, foldA, htL, htW, List.getD_nil, Nat.sub_zero, if_neg (Nat.not_lt.2 hc)]
  have loop1 := TreeT.seqM_run (image := keygenImage) (f := f1) (I := KgLeafInv F lf s) (n := 15) (m := 640 + 32 + 42 * 21) (K := 810 + 32 + 42 * 23) (B := 42)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) 15 0 [] t4 (by omega) I0
  have e : htLeafM 3 0 lf cs [] = seqM f1 15 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 7 15 >>= fun ys =>
      hQuery (wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans => pure (merkleNodeOf ans, (xs ++ ys).map Prod.snd) := by
    unfold htLeafM
    simp only [foldA, htL, htW, List.getD_nil, Nat.sub_zero]
    rfl
  rw [e]
  refine TreeT.steps_run (m := 15 * (640 + 32 + 42 * 21) + ((640 + 186 + 42 * 26 + 6 * (640 + 46 + 42 * 26)) + 50)) aPre ?_ (by simp only [kgLfP1Sym.res, kgLfI0Sym.res]; decide)
  refine VfCommonHelpers.SimRun.bind_flat loop1 ?_
  rintro t5 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take 15 = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < 22 → KgLeafInv F lf s i xs t ∧ 15 ≤ i ∧ (xs.map Prod.fst).take 15 = ws.map Prod.fst → TreeT.Rt 3 i r a b →
      SimRun keygenImage t (f2 (ws.map Prod.fst) i) (640 + r + 42 * a) (fun u y c =>
        (KgLeafInv F lf s (i + 1) (xs ++ [y]) u ∧ 15 ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take 15 = ws.map Prod.fst) ∧ Cost c (810 + r + 42 * b) 42) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm.trans (List.map_take ..).symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := TreeT.seqM_run_first (image := keygenImage) (f := f2 (ws.map Prod.fst)) (n := 22)
    (I := fun i xs t => 15 < i ∧ KgLeafInv F lf s i xs t ∧ 15 ≤ i ∧ (xs.map Prod.fst).take 15 = ws.map Prod.fst)
    (m := 640 + 46 + 42 * 26) (K := 810 + 46 + 42 * 28) (B := 42) (m0 := 640 + 186 + 42 * 26) (K0 := 810 + 186 + 42 * 28)
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨by simp only [foldA, htL]; omega, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 6 15 ws t5 (by decide)
    ((step2 15 ws t5 (by decide) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine VfCommonHelpers.SimRun.bind_flat loop2 ?_
  rintro t6 ys c2 ⟨⟨-, I2, -, -⟩, hc2⟩ _
  -- tail: 36..53
  have sD := symRun_sound kgLfDSym (CodeAt.sub codeAt_KG_ht_leaf 36 1 (by decide +kernel)) t6 (by rw [I2.pc]; decide) trivial
  set t7 := kgLfDSym.res.toState t6
  have rD : RegsPreserved [.x10] t6 t7 := SymState.regsPreserved rfl t6 _
  have mD : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
  have hcallB : CallAt keygenImage (KLF 37) KG_PC_fold_buf := ⟨0x0d4000ef#32, _, CodeAt.sub codeAt_KG_ht_leaf 37 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t8, sCB, pCB, raB, rCB, mCB⟩ := call_step hcallB t7 rfl
  obtain ⟨t9, sFB, x10_9, x24_9, pFB, rFB, mFB⟩ := foldBuf_KG t8 22 pCB ((rCB .x3 (by decide)).trans ((rD .x3 (by decide)).trans I2.r3)) (by decide) (by decide) (rCB .x10 (by decide))
  have r9 : RegsPreserved [.x1, .x5, .x6, .x10, .x24] t6 t9 :=
    (rD.trans rCB (c := [.x1, .x5, .x6, .x10, .x24]) (by decide) (by decide)).trans rFB (fun _ h => h) (by decide)
  have m9 : ∀ a, t9.getMem a = t6.getMem a := fun a => (mFB a).trans ((mCB a).trans (mD a))
  have hhm : hiMaskOf (ys.map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (by rw [List.length_map]; have := I2.len; rw [List.length_append, I1.len] at this; exact Nat.pow_le_pow_right (by decide) (by omega))
  have h24_9 : t9.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (ys.map Prod.fst)) := by
    rw [x24_9, rCB .x24 (by decide), rD .x24 (by decide), I2.hi, List.map_append, TreeT.hiMaskOf_append, List.length_map, I1.len]
    have hlt := hiMaskOf_lt_pow (ws.map Prod.fst)
    rw [List.length_map, I1.len] at hlt
    have hall := hiMaskOf_lt_pow ((ws ++ ys).map Prod.fst)
    rw [List.length_map, I2.len] at hall
    rw [List.map_append, TreeT.hiMaskOf_append, List.length_map, I1.len] at hall
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hall.trans (by decide)),
        Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 15),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
  have x10_9' : t9.getReg .x10 = 0x16f0#64 := x10_9
  have x3_9 : t9.getReg .x3 = 0x1000#64 := (r9 .x3 (by decide)).trans I2.r3
  have x23_9 : t9.getReg .x23 = BitVec.ofNat 64 lf := (r9 .x23 (by decide)).trans I2.r23
  have sE := symRun_sound kgLfESym (CodeAt.sub codeAt_KG_ht_leaf 38 11 (by decide +kernel)) t9 (by rw [pFB, raB]; decide) (by
    simp only [Result.obligs, kgLfESym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x10_9']; decide)
  set t10 := kgLfESym.res.toState t9 with ht10
  have rE : RegsPreserved [.x5, .x6, .x7, .x11, .x12] t9 t10 := SymState.regsPreserved rfl t9 _
  have hf : fetch keygenImage t10 = some (.base .ECALL) := (CodeAt.fetch_at codeAt_KG_ht_leaf 49 0x00000073#32 rfl t10 rfl).trans decode_ecall
  have x5_10 : t10.getReg .x5 = 0#64 := rfl
  have x10_10 : t10.getReg .x10 = 0x16f0#64 := (rE .x10 (by decide)).trans x10_9'
  have x11_10 : t10.getReg .x11 = 128#64 := rfl
  have x12_10 : t10.getReg .x12 = ADDR_HOUT := by
    simp only [ht10, Result.toState, SymState.toState_getReg, kgLfESym.res, RegFile.get, E.eval, BinOp.eval, x3_9]; decide
  have hv : hashArgumentsValid t10 = true := hashArgumentsValid_of t10 0x16f0#64 ADDR_HOUT 2 x10_10 x11_10 x12_10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have mE : MemEqOutside [(0x16f0, 0x1700)] t9 t10 := by
    refine SymState.memEqOutside t9 _ fun kv hkv a ha => ?_
    simp only [List.forall_mem_singleton] at ha
    simp only [kgLfESym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10_9'] <;> rintro rfl <;> revert ha <;> decide
  have g0 : t10.getMem 0x16f0#64 = packHdr0 0 KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf (ys.map Prod.fst)) := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 0#64⟩) (ws := kgLfESym.res.st.mem) rfl t9 (by simp)
    rw [ht10, Result.toState, SymState.toState_getMem]
    simp only [Addr.eval, E.eval, BinOp.eval, x10_9', x23_9, h24_9, BitVec.add_zero] at h
    rw [h, ← packHdr0_wotsLeaf 3 lf (hiMaskOf (ys.map Prod.fst)) (by decide) (by omega) hhm]
    rw [show (16#64 : Word).toNat % 64 = 16 from rfl, show (40#64 : Word).toNat % 64 = 40 from rfl,
        show (12544#64 : Word) = 256#64 ||| 3#64 <<< 12 from by decide]
  have g8 : t10.getMem 0x16f8#64 = 0#64 := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 8#64⟩) (ws := kgLfESym.res.st.mem) rfl t9 (by simp)
    rw [ht10, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_9'] at h; exact h
  have hq : hashInput t10 = wireFoldLeaf 3 0 lf (ys.map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery t10 0x16f0#64 2 (by decide) _ x10_10 x11_10 (by decide) (by decide)
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1; exact g8
    simp only [hj0, hj1, if_false]
    rw [mE _ (by simp only [List.forall_mem_singleton]; rw [add_nat (by show (0x16f0#64 : Word).toNat + 8 * j < 2 ^ 64; simp; omega)]; show (0x16f0#64 : Word).toNat + 8 * j < 0x16f0 ∨ 0x1700 ≤ (0x16f0#64 : Word).toNat + 8 * j; simp; omega), m9]
    unfold nodesPayloadWord
    have hge : (ys.map Prod.fst)[(j - 2) / 2]? = some ((ws ++ ys).getD (15 + (j - 2) / 2) 0).1 := by
      have hyl : ys.length = 7 := by have := I2.len; rw [List.length_append, I1.len] at this; omega
      rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [I1.len]; omega), I1.len, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]; dsimp only
    have e := I2.ends (15 + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show (0x16f0#64 + BitVec.ofNat 64 (8 * j) : Word) = BitVec.ofNat 64 (0x1610 + 16 * (15 + (j - 2) / 2)) by
        rw [show (0x16f0#64 : Word) = BitVec.ofNat 64 0x16f0 from rfl, bv_ofNat_add]; congr 1; omega]; exact e.1
    · rw [show (0x16f0#64 + BitVec.ofNat 64 (8 * j) : Word) = BitVec.ofNat 64 (0x1618 + 16 * (15 + (j - 2) / 2)) by
        rw [show (0x16f0#64 : Word) = BitVec.ofNat 64 0x16f0 from rfl, bv_ofNat_add]; congr 1; omega]; exact e.2
  have sTailPre := ((sD.trans sCB).trans sFB).trans sE
  have hTail := ((SimRun.steps_then sTailPre (SimRun.of_hash hf x5_10 hv hq)).map (fun ans => (merkleNodeOf ans, (ws ++ ys).map Prod.snd))).then_steps_var (M := 22) (Q := fun v r c =>
      Ret s v kgLfClob [(0x1000, 0x1060), (0x1600, 0x19c0), stk s 32] ∧
      NodeRegs v .x10 .x11 .x12 r.1 ∧ r.1.toNat < MERKLE_RADIX ∧ Cost c 100 2) (by
    rintro u r c ⟨ans, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, rfl⟩ -
    have hwo := writeHash_getMem_words t10 ans; rw [x12_10] at hwo
    have mWH : MemEqOutside [(0x1040, 0x1060)] t10 (writeHash t10 ans) := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      apply writeHash_getMem_ne <;> rw [x12_10] <;> rintro rfl <;> revert ha <;> decide
    have hcallH : CallAt keygenImage (KLF 50) KG_PC_hout_nodem := ⟨0xce1ff0ef#32, _, CodeAt.sub codeAt_KG_ht_leaf 50 1 (by decide +kernel), rfl, by decide⟩
    obtain ⟨t11, sCH, pCH, raH, rCH, mCH⟩ := call_step hcallH (writeHash t10 ans) (by rw [writeHash_pc]; exact show KLF 49 + 4#64 = KLF 50 by decide)
    have x3_11 : t11.getReg .x3 = 0x1000#64 := (rCH .x3 (by decide)).trans ((writeHash_getReg t10 ans .x3).trans ((rE .x3 (by decide)).trans x3_9))
    obtain ⟨t12, sHN, pHN, v0, v1, v2, rHN, mHN⟩ := houtNodeM_spec codeAt_KG_hout_nodem t11 pCH x3_11 ans ((mCH _).trans hwo.1) ((mCH _).trans hwo.2.1) ((mCH _).trans hwo.2.2.1)
    have r12 : RegsPreserved kgLfClob t6 t12 := (((r9.trans rE (by decide) (by decide)).trans (writeHash_regsPreserved [] t10 ans) (fun _ h => h) (by decide)).trans rCH (fun _ h => h) (by decide)).trans rHN (fun _ h => h) (by decide)
    have m12 : MemEqOutside [(0x1040, 0x1060), (0x16f0, 0x1700)] t6 t12 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mHN, mCH, mWH a (by simp only [List.forall_mem_singleton]; exact ha.1), mE a (by simp only [List.forall_mem_singleton]; exact ha.2), m9]
    obtain ⟨t13, sR1, pR1, rR1, _, e2_13, mR1⟩ := rest1_spec (CodeAt.sub codeAt_KG_ht_leaf 51 3 (by decide +kernel)) t12 (by rw [pHN, raH]; decide) F (by omega) (by omega) ((r12 .x2 (by decide)).trans I2.r2)
    refine ⟨_, _, t13, by decide, (sCH.trans sHN).trans sR1, ⟨?_, ?_, ?_⟩,
      ⟨(rR1 .x10 (by decide)).trans v0, (rR1 .x11 (by decide)).trans v1, (rR1 .x12 (by decide)).trans v2⟩, TreeT.merkle_lt ans, ?_⟩
    · rw [pR1, m12 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), I2.ra]
    · intro r hr
      by_cases h2 : r = .x2
      · subst h2; exact e2_13.trans hspF.symm
      · rw [rR1 r (by revert hr h2; cases r <;> decide), r12 r hr, I2.keep r (by simp [hr, h2])]
    · intro a ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, hFn] at ha
      rw [mR1, m12 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨by omega, by omega⟩),
          I2.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.1, by omega, by omega⟩)]
    · simp only [Cost, ExecCost.add, kgLfDSym.res, kgLfESym.res, wireFoldLeaf, wireCircuit, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]
      constructor <;> omega)
  rw [map_eq_bind_pure_comp] at hTail
  refine hTail.conseq (by simp only [kgLfDSym.res, kgLfESym.res]; decide) ?_
  rintro v r c3 ⟨h1, h2, h3, h4⟩ _
  exact ⟨h1, h2, h3, TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) (TreeT.cost_add hc1 (TreeT.cost_add hc2 h4))) (by simp only [kgLfP1Sym.res, kgLfI0Sym.res]; decide) (by omega)⟩

/-! ### 4. `KG_ht_tree` (`l = 3, tree = 0`, tail-calling `KG_ms_search`) -/

private abbrev KTR (k : Nat) : Word := KG_PC_ht_tree + BitVec.ofNat 64 (4 * k)
shrincs_block kgTrProSym := symRun {} ((CODE_KG_ht_tree.drop 2).take 2) (KTR 2) 10
shrincs_block kgTrChkSym := symRun {} ((CODE_KG_ht_tree.drop 4).take 2) (KTR 4) 10
shrincs_block kgTrCfSym := symRun {} ((CODE_KG_ht_tree.drop 6).take 3) (KTR 6) 10
shrincs_block kgTrPosSym := symRun {} ((CODE_KG_ht_tree.drop 11).take 5) (KTR 11) 15
shrincs_block kgTrStSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 17).take 13) (KTR 17) 30
shrincs_block kgTrTailSym := symRun {} ((CODE_KG_ht_tree.drop 30).take 6) (KTR 30) 20

private structure KgTreeInv (F : Nat) (s : MachineState) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r22 : t.getReg .x22 = ADDR_L3_HEAP
  r23 : t.getReg .x23 = BitVec.ofNat 64 i
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x19c0), (0x4000, 0x40a0), (0x4100, 0x4228), (0x50040, 0x58000), (F - 32, F + 16)] s t
  ra : t.getMem (BitVec.ofNat 64 F) = s.getReg .x1
  len : xs.length = i
  lt : ∀ x ∈ xs, x.1.toNat < MERKLE_RADIX
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 j)) (xs.getD j (0, [])).1

private theorem kg_leaf1_step (F : Nat) (s : MachineState) (co : List Nat) (hF8 : F % 8 = 0) (hFlo : 0xdd30a0 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (i : Nat) (xs : List (Node × List Node)) (t : MachineState) (hi : i < 412) (I : KgTreeInv F s i xs t) (hpc : t.pc = KTR 10) (hco : CoefAt t ADDR_COEF_A co) :
    SimRun keygenImage t (htLeafM 3 0 i co []) 41030 (fun u a c =>
      u.pc = (if i + 1 < 412 then KTR 4 else KTR 30) ∧ KgTreeInv F s (i + 1) (xs ++ [a]) u ∧ CoefAt u ADDR_COEF_A co ∧ Cost c 46630 (22 * 42 + 2)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hcallL : CallAt keygenImage (KTR 10) KG_PC_ht_leaf := ⟨0xf01ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 10 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t1, sCL, pCL, raL, rCL, mCL⟩ := call_step hcallL t hpc
  have sp1 : (t1.getReg .x2).toNat = F := by rw [rCL .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hco1 : CoefAt t1 ADDR_COEF_A co := ⟨hco.pos, hco.len, hco.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hco.mem j hj; exact ⟨(mCL _).trans h0, (mCL _).trans h1, (mCL _).trans h2⟩, (mCL _).trans hco.last⟩
  have runL := kg_htLeaf_spec t1 pCL i co hi hco1 ⟨by rw [sp1]; exact hF8, by rw [sp1]; omega, by rw [sp1]; omega⟩ ((rCL .x3 (by decide)).trans I.r3) ((rCL .x23 (by decide)).trans I.r23)
  refine (SimRun.steps_then sCL runL).then_steps_var (M := 28) (by
    rintro t2 a c ⟨c', ⟨⟨pL, rL, mL⟩, vL, ltL, hcL⟩, -, rfl⟩ -
    have p2 : t2.pc = KTR 11 := by rw [pL, raL]; decide
    have r23_2 : t2.getReg .x23 = BitVec.ofNat 64 i := (rL .x23 (by decide)).trans ((rCL .x23 (by decide)).trans I.r23)
    have sP := symRun_sound kgTrPosSym (CodeAt.sub codeAt_KG_ht_tree 11 5 (by decide +kernel)) t2 p2 trivial
    set t3 := kgTrPosSym.res.toState t2
    have rP : RegsPreserved [.x10, .x11, .x13, .x14, .x15] t2 t3 := SymState.regsPreserved rfl t2 _
    have mP : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil rfl t2 _
    have hcallP : CallAt keygenImage (KTR 16) KG_PC_leaf_pos := ⟨0xb84ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 16 1 (by decide +kernel), rfl, by decide⟩
    obtain ⟨t4, sCP, pCP, raP, rCP, mCP⟩ := call_step hcallP t3 rfl
    obtain ⟨t5, sLP, y10, y11, pLP, rLP, mLP⟩ := leafPos_spec codeAt_KG_leaf_pos t4 pCP 3 i (by decide) (by simp only [htN]; exact hi)
      ((rCP .x10 (by decide)).trans r23_2) (rCP .x11 (by decide))
    have p5 : t5.pc = KTR 17 := by rw [pLP, raP]; decide
    have r22_5 : t5.getReg .x22 = ADDR_L3_HEAP := (rLP .x22 (by decide)).trans ((rCP .x22 (by decide)).trans ((rP .x22 (by decide)).trans ((rL .x22 (by decide)).trans ((rCL .x22 (by decide)).trans I.r22))))
    have r23_5 : t5.getReg .x23 = BitVec.ofNat 64 i := (rLP .x23 (by decide)).trans ((rCP .x23 (by decide)).trans ((rP .x23 (by decide)).trans r23_2))
    have x13_5 : t5.getReg .x13 = nodeLo0 a.1 := (rLP .x13 (by decide)).trans ((rCP .x13 (by decide)).trans vL.1)
    have x14_5 : t5.getReg .x14 = nodeLo1 a.1 := (rLP .x14 (by decide)).trans ((rCP .x14 (by decide)).trans vL.2.1)
    have x15_5 : t5.getReg .x15 = BitVec.ofNat 64 (nodeHiBit a.1) := (rLP .x15 (by decide)).trans ((rCP .x15 (by decide)).trans vL.2.2)
    have hb := TreeT.leafSlot_bd (l := 3) (i := i) (by decide) (by simp only [htN]; exact hi)
    have hslot_eq : (ADDR_L3_HEAP + (((1#64 : Word) <<< ((9#64 - BitVec.ofNat 64 (shallow 3 i)).toNat % 64) + BitVec.ofNat 64 (leafIdx 3 i)) <<< ((5#64 : Word).toNat % 64))) =
        BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i) := by
      have hsh : shallow 3 i ≤ 9 := hb.2.2.2
      have hsub : (9#64 - BitVec.ofNat 64 (shallow 3 i) : Word) = BitVec.ofNat 64 (9 - shallow 3 i) := bv_ofNat_sub (by omega) (by omega)
      have hpow : 1 * 2 ^ (9 - shallow 3 i) < 2 ^ 64 := by
        rw [Nat.one_mul]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show 9 - shallow 3 i ≤ 9 by omega)) (by decide)
      rw [hsub, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), bv_shl_ofNat_eq 1 (9 - shallow 3 i) (by omega) hpow]
      rw [Nat.one_mul, bv_ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl,
          show 2 ^ (9 - shallow 3 i) + leafIdx 3 i = TreeT.leafSlot 3 i from rfl,
          bv_shl_ofNat_eq (TreeT.leafSlot 3 i) 5 (by decide) (by have := hb.2.1; simp only [htHeight] at this; omega), show 2 ^ 5 = 32 from rfl, Nat.mul_comm,
          show (ADDR_L3_HEAP : Word) = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
    have hslot_lt : 2 ≤ TreeT.leafSlot 3 i ∧ TreeT.leafSlot 3 i < 1024 := ⟨hb.1, by simp only [htHeight] at hb; omega⟩
    have sSt := symRun_sound kgTrStSym (CodeAt.sub codeAt_KG_ht_tree 17 13 (by decide +kernel)) t5 p5 (by
      simp only [Result.obligs, kgTrStSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, r22_5, y10, y11, hslot_eq]
      refine ⟨?_, ?_, ?_⟩ <;> (apply accessValid_of_nat <;> (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]) <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega))
    set t6 := kgTrStSym.res.toState t5 with ht6
    have rSt : RegsPreserved [.x5, .x6, .x23] t5 t6 := SymState.regsPreserved rfl t5 _
    have p6 : t6.pc = if i + 1 < 412 then KTR 4 else KTR 30 := by
      simp only [ht6, Result.toState, SymState.toState_pc, kgTrStSym.res, E.eval, BinOp.eval, CmpOp.eval, r23_5]
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (412#64 : Word).toNat = 412 from rfl]
      by_cases h412 : i + 1 < 412 <;> simp [h412] <;> decide
    have r23_6 : t6.getReg .x23 = BitVec.ofNat 64 (i + 1) := by
      simp only [ht6, Result.toState, SymState.toState_getReg, kgTrStSym.res, RegFile.get, E.eval, BinOp.eval, r23_5]; exact bv_ofNat_add i 1
    have mSt : MemEqOutside [(0x50000 + 32 * TreeT.leafSlot 3 i, 0x50000 + 32 * TreeT.leafSlot 3 i + 24)] t5 t6 := by
      refine SymState.memEqOutside t5 _ fun kv hkv b hb' => ?_
      simp only [List.forall_mem_singleton] at hb'
      simp only [kgTrStSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, r22_5, y10, y11, hslot_eq] <;> rintro rfl <;>
        ((try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)] at hb'); rw [bv_ofNat_toNat_of_lt (by omega)] at hb'; omega)
    have nd6 : NodeAt t6 (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i)) a.1 := by
      have h0 : t6.getMem (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i)) = nodeLo0 a.1 := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x22) (.bin .sll (.bin .add (.bin .sll (.c 1#64) (.bin .sub (.c 9#64) (.reg .x11))) (.reg .x10)) (.c 5#64))), 0#64⟩) (ws := kgTrStSym.res.st.mem) rfl t5 (by simp)
        rw [ht6, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, r22_5, y10, y11, hslot_eq, BitVec.add_zero] at h; exact h.trans x13_5
      have h8 : t6.getMem (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i) + 8#64) = nodeLo1 a.1 := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x22) (.bin .sll (.bin .add (.bin .sll (.c 1#64) (.bin .sub (.c 9#64) (.reg .x11))) (.reg .x10)) (.c 5#64))), 8#64⟩) (ws := kgTrStSym.res.st.mem) rfl t5 (by simp)
        rw [ht6, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, r22_5, y10, y11, hslot_eq] at h; exact h.trans x14_5
      have h16 : t6.getMem (BitVec.ofNat 64 (0x50000 + 32 * TreeT.leafSlot 3 i) + 16#64) = BitVec.ofNat 64 (nodeHiBit a.1) := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x22) (.bin .sll (.bin .add (.bin .sll (.c 1#64) (.bin .sub (.c 9#64) (.reg .x11))) (.reg .x10)) (.c 5#64))), 16#64⟩) (ws := kgTrStSym.res.st.mem) rfl t5 (by simp)
        rw [ht6, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, r22_5, y10, y11, hslot_eq] at h; exact h.trans x15_5
      exact ⟨h0, h8, h16⟩
    have M6 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x19c0), (0x50000 + 32 * TreeT.leafSlot 3 i, 0x50000 + 32 * TreeT.leafSlot 3 i + 24), (F - 32, F)] t t6 := fun b hb' => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
      rw [mSt b (by simp only [List.forall_mem_singleton]; exact hb'.2.2.1), mLP b (by simp), mCP, mP,
          mL b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, sp1]; exact ⟨hb'.1, hb'.2.1, hb'.2.2.2⟩), mCL]
    refine ⟨26, 26, t6, by decide, ((sP.trans sCP).trans sLP).trans sSt, p6, ⟨
      (rSt .x2 (by decide)).trans ((rLP .x2 (by decide)).trans ((rCP .x2 (by decide)).trans ((rP .x2 (by decide)).trans ((rL .x2 (by decide)).trans ((rCL .x2 (by decide)).trans I.r2))))),
      (rSt .x3 (by decide)).trans ((rLP .x3 (by decide)).trans ((rCP .x3 (by decide)).trans ((rP .x3 (by decide)).trans ((rL .x3 (by decide)).trans ((rCL .x3 (by decide)).trans I.r3))))),
      (rSt .x22 (by decide)).trans r22_5, r23_6,
      fun b hb' => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
        exact (M6 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hb'.1, hb'.2.1, by omega, by omega⟩)).trans (I.mem b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact hb')),
      (M6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans I.ra,
      by simp [I.len], fun x hx => by rcases List.mem_append.mp hx with h | h; exact I.lt x h; rw [List.mem_singleton.mp h]; exact ltL,
      fun j hj => ?_⟩, ?_, TreeT.cost_mono (TreeT.cost_add (TreeT.cost_add (TreeT.cost_steps 1 1) hcL) (TreeT.cost_steps 26 26)) (by omega) (by omega)⟩
    · rw [getD_snoc _ _ _ _ (by simp [I.len]; omega), I.len]
      split_ifs with h
      · have hhn : htN 3 = 412 := by decide
        have hht : htHeight 3 = 9 := by decide
        have hne := TreeT.leafSlot_inj (l := 3) (i := j) (j := i) (by decide) (by rw [hhn]; omega) (by rw [hhn]; exact hi) (by omega)
        have hbj := TreeT.leafSlot_bd (l := 3) (i := j) (by decide) (by rw [hhn]; omega)
        have hbj_lt : TreeT.leafSlot 3 j < 1024 := by rw [hht] at hbj; omega
        refine (I.nodes j h).of_memEqOutside M6 ?_ ?_ ?_ <;>
          (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · obtain rfl : j = i := by omega
        exact nd6
    · have hcolen := hco.len
      have hA : (ADDR_COEF_A : Word).toNat = 0x4100 := rfl
      have hk : ∀ k < 296, t6.getMem (ADDR_COEF_A + BitVec.ofNat 64 k) = t.getMem (ADDR_COEF_A + BitVec.ofNat 64 k) := fun k hk =>
        M6 _ (by rw [add_nat (by omega)]; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      exact ⟨hco.pos, hco.len, hco.lt, fun j hj => by
        obtain ⟨h0, h1, h2⟩ := hco.mem j hj
        rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
        exact ⟨(hk _ (by omega)).trans h0, by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1], by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]⟩,
        (hk 288 (by omega)).trans hco.last⟩) |>.conseq (by decide) (fun _ _ _ h _ => h)

private theorem kg_group_step (F : Nat) (s : MachineState) (seed : BitVec 128) (hF8 : F % 8 = 0) (hFlo : 0xdd30a0 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem s seed) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : g < 103) (hpc : t.pc = KTR 4) (I : KgTreeInv F s (4 * g) xs t) :
    SimRun keygenImage t (coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (4 * g + j) co []) 4 0) 186000 (fun u ys c =>
      u.pc = (if 4 * g + 4 < 412 then KTR 4 else KTR 30) ∧ KgTreeInv F s (4 * g + 4) (xs ++ ys) u ∧ Cost c 214000 (4 * (22 * 42 + 2) + 5)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  -- Check (4*g) & 3 == 0 -> fall through to idx 6, call KG_coefs
  have sChk0 := symRun_sound kgTrChkSym (CodeAt.sub codeAt_KG_ht_tree 4 2 (by decide +kernel)) t hpc trivial
  set t1 := kgTrChkSym.res.toState t
  have p1 : t1.pc = KTR 6 := by
    simp only [t1, Result.toState, SymState.toState_pc, kgTrChkSym.res, E.eval, BinOp.eval, I.r23]
    have : BitVec.ofNat 64 (4 * g) &&& 3#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [this]; decide
  have r1 : RegsPreserved [.x5] t t1 := SymState.regsPreserved rfl t _
  have m1 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have sCf := symRun_sound kgTrCfSym (CodeAt.sub codeAt_KG_ht_tree 6 3 (by decide +kernel)) t1 p1 trivial
  set t2 := kgTrCfSym.res.toState t1
  have r2 : RegsPreserved [.x12, .x14] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have hcallC : CallAt keygenImage (KTR 9) KG_PC_coefs := ⟨0xdd9ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 9 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t3, sCC, pCC, raC, rCC, mCC⟩ := call_step hcallC t2 rfl
  have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (mCC a).trans ((m2 a).trans (m1 a))
  have sp3 : (t3.getReg .x2).toNat = F := by rw [rCC .x2 (by decide), r2 .x2 (by decide), r1 .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hseed3 : SkSeedInMem t3 seed := hseed.of_memEqOutside (fun a ha => (M3 a).trans (I.mem a ha))
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have x12_3 : t3.getReg .x12 = BitVec.ofNat 64 g := by
    rw [rCC .x12 (by decide)]
    simp only [t2, Result.toState, SymState.toState_getReg, kgTrCfSym.res, RegFile.get, E.eval, BinOp.eval, r1 .x23 (by decide), I.r23]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, show 2 % 2 ^ 64 % 64 = 2 from rfl]; omega
  have runC := kg_coefs_spec t3 pCC seed g hg ⟨by rw [sp3]; exact hF8, by rw [sp3]; omega, by rw [sp3]; omega⟩
    ((rCC .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans I.r3))) hseed3 x12_3 (rCC .x14 (by decide))
  refine TreeT.steps_run (m := 20000 + 4 * 41034) ((sChk0.trans sCf).trans sCC) (VfCommonHelpers.SimRun.bind_flat (m₂ := 4 * 41034) runC ?_) (by simp only [kgTrChkSym.res, kgTrCfSym.res]; decide)
  rintro t4 co c1 ⟨⟨pC, rC, mC⟩, hco, -, hc1⟩ _
  have p4 : t4.pc = KTR 10 := by rw [pC, raC]; decide
  have M4 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x40a0), (0x4100, 0x4228), (F - 16, F)] t t4 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mC a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, sp3]; exact ha), M3]
  have I4 : KgTreeInv F s (4 * g) xs t4 := ⟨
    (rC .x2 (by decide)).trans ((rCC .x2 (by decide)).trans ((r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans I.r2))),
    (rC .x3 (by decide)).trans ((rCC .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans I.r3))),
    (rC .x22 (by decide)).trans ((rCC .x22 (by decide)).trans ((r2 .x22 (by decide)).trans ((r1 .x22 (by decide)).trans I.r22))),
    (rC .x23 (by decide)).trans ((rCC .x23 (by decide)).trans ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans I.r23))),
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      exact (M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨by omega, ha.2.2.1, ha.2.2.2.1, by omega⟩)).trans (I.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ha)),
    (M4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans I.ra,
    I.len, I.lt, fun j hj => by
      have hbj := TreeT.leafSlot_bd (l := 3) (i := j) (by decide) (by simp only [htN]; omega)
      refine (I.nodes j hj).of_memEqOutside M4 ?_ ?_ ?_ <;>
        (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  -- Run 4 leaves: j = 0, 1, 2, 3
  have loop4 := TreeT.seqM_run (image := keygenImage) (f := fun j => htLeafM 3 0 (4 * g + j) co []) (n := 4) (m := 41034) (K := 46634) (B := 22 * 42 + 2)
    (I := fun j ys u => (if j < 4 then u.pc = KTR 10 else u.pc = if 4 * g + j < 412 then KTR 4 else KTR 30) ∧
      KgTreeInv F s (4 * g + j) (xs ++ ys) u ∧ CoefAt u ADDR_COEF_A co)
    (fun j ys u hj ⟨hp, Iu, hco'⟩ => by
      rw [if_pos hj] at hp
      refine (SimRun.then_steps_var (M := 2) (kg_leaf1_step F s co hF8 hFlo hFhi (4 * g + j) (xs ++ ys) u (by omega) Iu hp hco') ?_).conseq (by decide) (fun _ _ _ h _ => h)
      rintro v a c ⟨pv, Iv, hcoV, hcV⟩ _
      rw [List.append_assoc] at Iv
      by_cases hj' : j + 1 < 4
      · have sChk := symRun_sound kgTrChkSym (CodeAt.sub codeAt_KG_ht_tree 4 2 (by decide +kernel)) v (by rw [pv, if_pos (by omega)]) trivial
        set w := kgTrChkSym.res.toState v
        have pw : w.pc = KTR 10 := by
          simp only [w, Result.toState, SymState.toState_pc, kgTrChkSym.res, E.eval, BinOp.eval, Iv.r23]
          have : BitVec.ofNat 64 (4 * g + j + 1) &&& 3#64 ≠ 0#64 := by
            intro e; replace e := congrArg BitVec.toNat e
            simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at e; omega
          simp only [CmpOp.eval, bne_iff_ne, ne_eq, this, not_false_eq_true, decide_true, ↓reduceIte]
          rfl
        have rw' : RegsPreserved [.x5] v w := SymState.regsPreserved rfl v _
        have mw' : ∀ b, w.getMem b = v.getMem b := SymState.memEq_of_nil rfl v _
        refine ⟨2, 2, w, le_rfl, sChk, ⟨by rw [if_pos hj']; exact pw,
          ⟨(rw' .x2 (by decide)).trans Iv.r2, (rw' .x3 (by decide)).trans Iv.r3,
          (rw' .x22 (by decide)).trans Iv.r22, (rw' .x23 (by decide)).trans Iv.r23, fun b hb => (mw' b).trans (Iv.mem b hb), (mw' _).trans Iv.ra,
          Iv.len, Iv.lt, fun k hk => by obtain ⟨a0, a1, a2⟩ := Iv.nodes k hk; exact ⟨(mw' _).trans a0, (mw' _).trans a1, (mw' _).trans a2⟩⟩,
          ⟨hcoV.pos, hcoV.len, hcoV.lt, fun k hk => by obtain ⟨a0, a1, a2⟩ := hcoV.mem k hk; exact ⟨(mw' _).trans a0, (mw' _).trans a1, (mw' _).trans a2⟩, (mw' _).trans hcoV.last⟩⟩,
          cost_mono (cost_add hcV (cost_steps _ _)) (by omega) (by omega)⟩
      · exact ⟨0, 0, v, by decide, Steps.refl _, ⟨by rw [if_neg hj']; exact pv, Iv, hcoV⟩,
          cost_mono (cost_add hcV (cost_steps _ _)) (by omega) (by omega)⟩)
    4 0 [] t4 (by decide) ⟨by rw [if_pos (by decide)]; exact p4, by simpa using I4, hco⟩
  refine loop4.conseq (by decide) ?_
  rintro u ys c2 ⟨⟨hp, Iu, -⟩, hc2⟩ _
  rw [if_neg (by decide)] at hp
  exact ⟨hp, Iu, cost_mono (cost_add (cost_steps _ _) (cost_add hc1 hc2)) (by simp only [kgTrChkSym.res, kgTrCfSym.res]; omega) (by omega)⟩

set_option maxHeartbeats 800000 in
/-- **The whole specialized `KG_ht_tree`**, including its tail call to `KG_ms_search`. -/
theorem kg_htTree_spec (s : MachineState) (seed : BitVec 128) (hpc : s.pc = KG_PC_ht_tree) (hgp : s.getReg .x3 = 0x1000#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 0xfffd80) (hseed : SkSeedInMem s seed) (htab : MsTabAt s 0xfffd80#64 3) :
    SimRun keygenImage s (htTreeS searchP seed 3 0 none []) (trCyc 3 + msCyc 3 + trBl 3) (fun t r c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = 0x1000#64 ∧ Cost c (trCyc 3 + msCyc 3) (trBl 3) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) := by
  set F : Nat := 0xfffd70
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_ht_tree 0 2 (by decide +kernel); rwa [show KG_PC_ht_tree + BitVec.ofNat 64 (4 * 0) = KG_PC_ht_tree from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hsp
  have s2 := symRun_sound kgTrProSym (CodeAt.sub codeAt_KG_ht_tree 2 2 (by decide +kernel)) t1 (p1.trans (by decide)) trivial
  set t2 := kgTrProSym.res.toState t1
  have r2 : RegsPreserved [.x22, .x23] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have I0 : KgTreeInv F s 0 [] t2 := ⟨(r2 .x2 (by decide)).trans e2, (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp), rfl, rfl,
    fun a ha => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; exact (m2 a).trans (m1 a (by simp only [List.forall_mem_singleton]; omega)),
    (m2 _).trans w1, rfl, by simp, fun _ h => absurd h (by omega)⟩
  have hLeaves : htLeavesM seed 3 0 none [] = List.flatten <$> seqM (fun g => coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (4 * g + j) co []) 4 0) 103 0 := by
    rw [map_eq_bind_pure_comp, htLeavesM]
    refine congrArg (· >>= _) (seqM_congr _ _ 103 0 fun g _ hg => ?_)
    have h4 : grpLeaves 3 g = 4 := by unfold grpLeaves; have : htN 3 = 412 := rfl; rw [this]; omega
    simp only [h4]
  have loopG := TreeT.seqM_run (image := keygenImage) (f := fun g => coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (4 * g + j) co []) 4 0)
    (I := fun g xss t => t.pc = (if 4 * g < 412 then KTR 4 else KTR 30) ∧ KgTreeInv F s (4 * g) xss.flatten t) (n := 103) (m := 186000) (K := 214000) (B := 4 * (22 * 42 + 2) + 5)
    (fun g xss t hg ⟨pg, Ig⟩ => (kg_group_step F s seed (by omega) (by omega) (by omega) hseed g xss.flatten t hg (by rw [pg, if_pos (by omega)]) Ig).conseq le_rfl (by
      rintro u ys c ⟨pu, Iu, hc⟩ _; rw [List.flatten_append, List.flatten_singleton]; exact ⟨⟨by simpa [Nat.mul_add] using pu, by simpa [Nat.mul_add] using Iu⟩, hc⟩)) 103 0 [] t2 (by decide) ⟨rfl, I0⟩
  have hng3 : nGrps 3 = 103 := by decide
  have hn3 : htN 3 = 412 := by decide
  have hl3 : htL 3 = 22 := by decide
  have hw3 : htW 3 = 43 := by decide
  obtain ⟨H3, hH3⟩ : ∃ H3, H3 = (htShape 3).hard := ⟨_, rfl⟩
  unfold htTreeS
  rw [hLeaves]
  refine TreeT.steps_run (m := 103 * 186000 + (6 + (msCyc 3 + H3))) (s1.trans s2) ?_ (by
    unfold trCyc trBl; rw [← hH3, hng3, hl3, hw3]; simp only [kgTrProSym.res]; omega)
  refine VfCommonHelpers.SimRun.bind_flat (loopG.map List.flatten) ?_
  rintro t3 xs c2 ⟨xss, ⟨⟨p3, I3⟩, hc2⟩, hxs⟩ _
  rw [List.nil_append, ← hxs] at I3
  -- Tail: 30..35 -> tail-jumps to KG_PC_ms_search!
  have sTail := symRun_sound kgTrTailSym (CodeAt.sub codeAt_KG_ht_tree 30 6 (by decide +kernel)) t3 (by rw [p3]; decide) (by
    simp only [Result.obligs, kgTrTailSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, I3.r2]; decide +kernel)
  set t4 := kgTrTailSym.res.toState t3 with ht4
  have p4 : t4.pc = KG_PC_ms_search := rfl
  have r4 : RegsPreserved [.x1, .x2, .x10, .x11, .x12] t3 t4 := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have x1_4 : t4.getReg .x1 = s.getReg .x1 := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgTrTailSym.res, RegFile.get, E.eval, I3.r2]; exact I3.ra
  have x2_4 : t4.getReg .x2 = 0xfffd80#64 := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgTrTailSym.res, RegFile.get, E.eval, BinOp.eval, I3.r2]; decide
  have x10_4 : t4.getReg .x10 = 0xfffd80#64 := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgTrTailSym.res, RegFile.get, E.eval, BinOp.eval, I3.r2]; decide
  have x11_4 : t4.getReg .x11 = ADDR_L3_HEAP := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgTrTailSym.res, RegFile.get, E.eval, I3.r22]
  have x12_4 : t4.getReg .x12 = 0#64 := rfl
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have htab4 : MsTabAt t4 0xfffd80#64 3 := fun i hi => by
    rw [m4, I3.mem _ (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rw [add_nat (by simp only [BitVec.toNat_ofNat]; omega), show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]
      simp only [F]; omega)]
    exact htab i hi
  have hnd4 : ∀ i, tip0 3 ≤ i → i < 2 * tip0 3 → NodeAt t4 (ADDR_L3_HEAP + BitVec.ofNat 64 (64 * i)) (msLv (htCtx 3 0 nds) (htHeight 3) i).1 ∧
      NodeAt t4 (ADDR_L3_HEAP + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx 3 0 nds) (htHeight 3) i).2 := fun i h1 h2 => by
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := TreeT.tipLeaf_slot (l := 3) (by decide) h1 h2
    have g1 := I3.nodes _ b1; have g2 := I3.nodes _ b3
    rw [← TreeT.fst_getD, hnds] at g1 g2
    rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
    rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
    exact ⟨⟨(m4 _).trans g1.1, (m4 _).trans g1.2.1, (m4 _).trans g1.2.2⟩, ⟨(m4 _).trans g2.1, (m4 _).trans g2.2.1, (m4 _).trans g2.2.2⟩⟩
  have hx2n : (t4.getReg .x2).toNat = 0xfffd80 := by rw [x2_4]; rfl
  have htabn : (0xfffd80#64 : Word).toNat = 0xfffd80 := rfl
  have hheapn : (ADDR_L3_HEAP : Word).toNat = 0x50000 := rfl
  have htip3 : tip0 3 = 206 := by decide
  have hmsS : MS_STATE = 0x110000 := rfl
  have hmsE : MS_TAB_END = 0xdd3000 := rfl
  have runMs := Sr.TopE.ms_spec_keygen t4 (htCtx 3 0 nds) (htShape 3) (htHeight 3) 3 0 0xfffd80#64 ADDR_L3_HEAP p4
    ((r4 .x3 (by decide)).trans I3.r3) (.ht 3 0 nds (by decide) (by decide)) rfl htab4
    (by have := htabn; omega) (by have := hx2n; have := htabn; omega) (by have := htabn; have := hmb; omega)
    (by have := hheapn; omega) (by have := hheapn; omega) (by have := hheapn; have := htip3; have := hmsS; omega) hnd4
    ⟨by have := hx2n; omega, by have := hx2n; have := hmsE; omega, by have := hx2n; have := hmb; omega⟩ x10_4 x11_4 x12_4
  rw [hnds]
  have hMap : (do let t ← searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3); pure (TreeOut.mk nds (xs.map Prod.snd) t)) =
      (fun top => (⟨nds, xs.map Prod.snd, top⟩ : TreeOut)) <$> searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [hMap]
  refine TreeT.steps_run (m := msCyc 3 + H3) sTail ((runMs.map (fun top => (⟨nds, xs.map Prod.snd, top⟩ : TreeOut))).conseq (by rw [hH3]) ?_) (by simp only [kgTrTailSym.res]; omega)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, -⟩, hc5, q5⟩, rfl⟩ _
  refine ⟨by rw [p5, x1_4], (r5 .x3 (by decide)).trans ((r4 .x3 (by decide)).trans I3.r3), ?_, q5⟩
  exact TreeT.cost_mono (TreeT.cost_add (TreeT.cost_steps _ _) (TreeT.cost_add hc2 (TreeT.cost_add (TreeT.cost_steps _ _) hc5))) (by unfold trCyc; rw [hng3]; simp only [kgTrProSym.res, kgTrTailSym.res]; omega) (by unfold trBl; rw [← hH3, hng3, hl3, hw3]; omega)

end ShrincsGolfCandidate.S2769.Machine.KgTree
