import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.VmSafe
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPoly
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldDiv
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.HtVerDbl
import ShrincsGolfCandidate.Match.Machine.PkAll
import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs

section -- KgTree
/-! # Specialized layer-3 keygen routines: `poly_at`, `coefs`, inlined `ht_tree` (PRF-12, VM-safe) -/

namespace ShrincsGolfCandidate.S2769.Machine.KgTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT ShrincsGolfCandidate.S2769.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine (CoefAt)

set_option maxRecDepth 65536

abbrev KG_COEF_A : BitVec 64 := 0x4200#64

private theorem getD_snoc {α : Type} (xs : List α) (a d : α) (j : Nat) (hj : j ≤ xs.length) :
    (xs ++ [a]).getD j d = if j < xs.length then xs.getD j d else a := by
  by_cases h : j < xs.length
  · rw [if_pos h, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_append_left h]
  · obtain rfl : j = xs.length := by omega
    rw [if_neg h, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right le_rfl]; simp

/-! ### Shared 16-byte `ra`-only frame -/

private theorem call_step_safe {image : Image} {p tgt : Word} (hc : CallAt image p tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x1 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hw, hd, ht⟩ := hc
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hw 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  refine ⟨_, SafeSteps.of_jal_ra hf, by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hw 1, fun r hr => jal_getReg_ne s _ _ (by simpa using hr), jal_getMem s _ _⟩

private theorem seqM_run_safe {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s →
      SafeSimRun image s (f i) m fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c K B) :
    ∀ k j xs s, j + k = n → I j xs s →
      SafeSimRun image s (seqM f k j) (k * m) fun t ys c =>
        I n (xs ++ ys) t ∧ Cost c (k * K) (k * B) := by
  intro k
  induction k with
  | zero =>
    intro j xs s hj hI
    obtain rfl : j = n := by omega
    refine (SafeSimRun.of_steps_val [] (SafeSteps.refl s)).conseq (by omega) ?_
    rintro t ys c ⟨rfl, rfl, rfl⟩ _
    exact ⟨by simpa using hI, by simp [Cost]⟩
  | succ k ih =>
    intro j xs s hj hI
    have h1 := hstep j xs s (by omega) hI
    have h2 : SafeSimRun image s (f j >>= fun x => (x :: ·) <$> seqM f k (j + 1)) (m + k * m) fun t ys c =>
        I n (xs ++ ys) t ∧ Cost c ((k + 1) * K) ((k + 1) * B) :=
      h1.bind_flat fun t x c1 ⟨hIt, hc1⟩ _ =>
        ((ih (j + 1) (xs ++ [x]) t (by omega) hIt).map (x :: ·)).conseq le_rfl fun u zs c2 ⟨ys, ⟨hIu, hc2⟩, hzs⟩ _ => by
          subst hzs
          exact ⟨by simpa [List.append_assoc] using hIu, cost_mono (cost_add hc1 hc2) (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)⟩
    have heq : seqM f (k + 1) j = (f j >>= fun x => (x :: ·) <$> seqM f k (j + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [heq]
    exact h2.conseq (by ring_nf; omega) fun _ _ _ h _ => h

private theorem seqM_run_first_safe {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B m0 K0 : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → SafeSimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B))
    (k i : Nat) (xs : List α) (s : MachineState) (hi : i + (k + 1) = n)
    (h0 : SafeSimRun image s (f i) m0 (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K0 B)) :
    SafeSimRun image s (seqM f (k + 1) i) (m0 + k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  refine SafeSimRun.bind_flat (m₂ := k * m) h0 (fun t a c ⟨h1, h2⟩ _ => ?_)
  have h3 := (seqM_run_safe hstep k (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
  rw [map_eq_bind_pure_comp] at h3
  refine h3.conseq le_rfl ?_
  rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
  exact ⟨by simpa using h4, cost_mono (cost_add h2 h5) le_rfl (by rw [Nat.succ_mul]; omega)⟩

private def save1C : List (BitVec 32) := [0xff010113#32, 0x00113023#32]
private def rest1C : List (BitVec 32) := [0x00013083#32, 0x01010113#32]
shrincs_block save1Sym := symRun {} save1C 0x1000#64 10
shrincs_block rest1Sym := symRun {} rest1C 0x1000#64 10
private theorem save1Ind : allPcIndep save1C = true := rfl
private theorem rest1Ind : allPcIndep rest1C = true := rfl

private theorem sv_addi_kg {s : MachineState} {rd rs1 : Reg} {imm : BitVec 12}
    (hf : fetch keygenImage s = some (.base (.ADDI rd rs1 imm))) :
    SafeSteps keygenImage s 1 1 ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI rd rs1 imm)) =
      some ((s.setReg rd (s.getReg rs1 + signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

private theorem sv_sd_kg {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch keygenImage s = some (.base (.SD rs1 rs2 off)))
    (hv : safeAccessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    SafeSteps keygenImage s 1 1 ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.SD rs1 rs2 off)) =
      some ((s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, safeAccessValid_accessValid hv, execInstrBr]
  exact SafeSteps.step hf hs (by simpa [SafeInstr, memAccess] using safeAccessValid_safeWord hv) (SafeSteps.refl _)

private theorem sv_getReg_setMem_kg (s : MachineState) (a v : Word) (r : Reg) : (s.setMem a v).getReg r = s.getReg r := by
  cases r <;> rfl

theorem save1_spec {p : Word} (hc : CodeAt keygenImage p save1C) (s : MachineState) (hpc : s.pc = p)
    (F : Nat) (hF8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 16)) :
    ∃ t, SafeSteps keygenImage s 2 2 t ∧ t.pc = p + 8#64 ∧ RegsPreserved [.x2] s t ∧ t.getReg .x2 = BitVec.ofNat 64 F ∧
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
  have hv : safeAccessValid (u.getReg .x2 + signExtend12 0#12) 8 = true := by
    rw [haddr]; apply safeAccessValid_of_nat
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    · right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega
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
    (F : Nat) (hF8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, SafeSteps keygenImage s 3 3 t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2] s t ∧
      t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 16) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by unfold MEMORY_BYTES; omega
  have s1 := symRun_safe_reloc rest1Sym rest1Ind (by have h := CodeAt.sub hc 0 2 (by decide); rwa [show p + BitVec.ofNat 64 (4 * 0) = p from BitVec.add_zero p] at h) s hpc (by
    simp only [Result.obligsSafe, rest1Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, BitVec.add_zero]
    apply safeAccessValid_of_nat; (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (right; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI; omega))
  set u := rest1Sym.res.st.toState s (rest1Sym.res.pc.eval s + (p - 0x1000#64)) with hu
  have upc : u.pc = p + BitVec.ofNat 64 (4 * 2) := bv_reloc_eq p _ _ rfl
  have u1 : u.getReg .x1 = s.getMem (BitVec.ofNat 64 F) := by
    rw [hu, SymState.toState_getReg]; simp only [rest1Sym.res, RegFile.get, E.eval, hsp, BitVec.add_zero]
  have u2 : u.getReg .x2 = BitVec.ofNat 64 (F + 16) := by
    rw [hu, SymState.toState_getReg]; simp only [rest1Sym.res, RegFile.get, E.eval, BinOp.eval, hsp]; exact bv_ofNat_add F 16
  have ur : RegsPreserved [.x1, .x2] s u := SymState.regsPreserved rfl s _
  have um : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s2 := SafeSteps.of_ret hc 2 rfl u upc
  refine ⟨_, s1.trans s2, by change u.getReg .x1 &&& ~~~1#64 = _; rw [u1], fun r hr => (MachineState.getReg_setPC ..).trans (ur r hr),
    (MachineState.getReg_setPC ..).trans u1, (MachineState.getReg_setPC ..).trans u2, fun a => (MachineState.getMem_setPC ..).trans (um a)⟩

private theorem decode_jal_x0_m228 : decodeInstruction 0xf1dff06f#32 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-228)))) := rfl

private theorem of_jal_x0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    SafeSteps image s 1 1 ((s.setReg .x0 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) =
      some ((s.setReg .x0 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact SafeSteps.step hf hs trivial (SafeSteps.refl _)

private theorem tail_rest1_spec {p : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt keygenImage p [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (htgt : p + signExtend21 off = KG_PC_poly_at + BitVec.ofNat 64 (4 * 14))
    (s : MachineState) (hpc : s.pc = p) (F : Nat) (hF8 : F % 8 = 0) (hFlo : 0xfe0000 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES) (hsp : s.getReg .x2 = BitVec.ofNat 64 F) :
    ∃ t, SafeSteps keygenImage s 4 4 t ∧ t.pc = s.getMem (BitVec.ofNat 64 F) &&& ~~~1#64 ∧ RegsPreserved [.x1, .x2] s t ∧
      t.getReg .x1 = s.getMem (BitVec.ofNat 64 F) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 16) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch keygenImage s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  have s0 := of_jal_x0 hf
  set u := (s.setReg .x0 (s.pc + 4#64)).setPC (s.pc + signExtend21 off) with hu
  have ur : ∀ r, u.getReg r = s.getReg r := fun r => by rw [hu, MachineState.getReg_setPC]; simp [MachineState.setReg]
  have um : ∀ a, u.getMem a = s.getMem a := fun a => by rw [hu, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have upc : u.pc = KG_PC_poly_at + BitVec.ofNat 64 (4 * 14) := by change s.pc + signExtend21 off = _; rw [hpc, htgt]
  obtain ⟨t, st, pt, rt, t1, t2, mt⟩ := rest1_spec (CodeAt.sub codeAt_KG_poly_at 14 3 (by decide +kernel)) u upc F hF8 hFlo hFhi ((ur .x2).trans hsp)
  exact ⟨t, (s0.trans st).of_eq rfl rfl, pt.trans (by rw [um]), fun r hr => (rt r hr).trans (ur r), t1.trans (um _), t2, fun a => (mt a).trans (um a)⟩

/-! ### 1. `KG_poly_at` -/

theorem kg_polyAt_spec (s : MachineState) (hpc : s.pc = KG_PC_poly_at) (x : Nat) (cs : List Nat) (hx : x < 2 ^ 32)
    (hcs : CoefAt s KG_COEF_A cs) (hsp : StackMS s 16) (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = KG_COEF_A) :
    ∃ t k cyc, k ≤ 1420 ∧ cyc ≤ 2020 ∧ SafeSteps keygenImage s k cyc t ∧ NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t (.x8 :: .x9 :: callerClob) [stk s 16] := by
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hlen := hcs.len
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_poly_at 0 2 (by decide +kernel); rwa [show KG_PC_poly_at + BitVec.ofNat 64 (4 * 0) = KG_PC_poly_at from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hspF
  have hA : (KG_COEF_A : Word).toNat = 0x4200 := rfl
  have hk : ∀ k < 808, t1.getMem (KG_COEF_A + BitVec.ofNat 64 k) = s.getMem (KG_COEF_A + BitVec.ofNat 64 k) := fun k hk => m1 _ fun r hr => by
    rw [List.mem_singleton.1 hr, add_nat (by omega), hA]; omega
  have hcs1 : CoefAt t1 KG_COEF_A cs := ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
    rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
    exact ⟨(hk _ (by omega)).trans h0, by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1], by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]⟩,
    (hk 800 (by omega)).trans hcs.last⟩
  obtain ⟨t2, s2, p2, r2, m2, v2⟩ := pa_body_gen_safe codeAt_KG_mulmod
    (CodeAt.sub codeAt_KG_poly_at 2 6 (by decide +kernel))
    (by have h := CodeAt.sub codeAt_KG_poly_at 8 3 (by decide +kernel); exact h)
    ⟨0xf0dff0ef#32, _, CodeAt.sub codeAt_KG_poly_at 11 1 (by decide +kernel), rfl, by decide⟩
    (by have h := CodeAt.sub codeAt_KG_poly_at 12 2 (by decide +kernel); exact h)
    (by decide) t1 (p1.trans (by decide)) x KG_COEF_A cs hx (by decide) (by decide) (by decide) hcs1 ((r1 .x10 (by decide)).trans ha0) ((r1 .x11 (by decide)).trans ha1)
  obtain ⟨t3, s3, p3, r3, _, e2', m3⟩ := rest1_spec (CodeAt.sub codeAt_KG_poly_at 14 3 (by decide +kernel)) t2 (p2.trans (by decide)) F (by omega) (by omega) (by omega) ((r2 .x2 (by decide)).trans e2)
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

/-! ### 2. `KG_coefs` (`l = 3, tree = 0`, groups of 12 / tail 4, `dst = KG_COEF_A`) -/

def kgCfClob : List Reg := [.x9, .x18, .x19, .x20, .x21] ++ callerClob
private def KgPrfRegs (s : MachineState) : Prop :=
  s.getReg .x5 = 0#64 ∧ s.getReg .x7 = 0x10000000#64 ∧ s.getReg .x10 = 0x1000#64 ∧ s.getReg .x11 = 64#64 ∧ s.getReg .x3 = 0x1000#64

private abbrev KCF (k : Nat) : Word := KG_PC_coefs + BitVec.ofNat 64 (4 * k)
shrincs_block kgCfHeadSym := symRun {} ((CODE_KG_coefs.drop 2).take 6) (KCF 2) 20
shrincs_block kgCfTailSym := symRun {} ((CODE_KG_coefs.drop 8).take 2) (KCF 8) 10
shrincs_block kgCfBodySym := symRun { noAlias := true } ((CODE_KG_coefs.drop 10).take 21) (KCF 10) 40
shrincs_block kgPrfP1Sym := symRun {} ((CODE_KG_coefs.drop 31).take 1) (KCF 31) 10
shrincs_block kgPrfP2Sym := symRun {} ((CODE_KG_coefs.drop 33).take 3) (KCF 33) 10
shrincs_block kgDivInitSym := symRun {} ((CODE_KG_coefs.drop 36).take 8) (KCF 36) 30
shrincs_block kgDivStoreSym := symRun {} ((CODE_KG_coefs.drop 49).take 5) (KCF 49) 30

private theorem divBody_KG : DivBodyKg keygenImage KG_PC_mulmod (KCF 36) :=
  ⟨by decide,
   by have h := CodeAt.sub codeAt_KG_coefs 44 1 (by decide +kernel); rwa [show KCF 36 + BitVec.ofNat 64 (4 * 8) = KCF 44 from rfl],
   ⟨0xe41ff0ef#32, _, by have h := CodeAt.sub codeAt_KG_coefs 45 1 (by decide +kernel); rwa [show KCF 36 + BitVec.ofNat 64 (4 * 9) = KCF 45 from rfl], rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_KG_coefs 46 3 (by decide +kernel); rwa [show KCF 36 + BitVec.ofNat 64 (4 * 10) = KCF 46 from rfl],
   by have h := CodeAt.sub codeAt_KG_coefs 49 5 (by decide +kernel); rwa [show KCF 36 + BitVec.ofNat 64 (4 * 13) = KCF 49 from rfl]⟩

private theorem kg_cf_turn (seed : BitVec 128) (g ncalls c : Nat) (hnc : ncalls ≤ 13) (hc : c < ncalls)
    (s : MachineState) (hpc : s.pc = KCF 31) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 3 g c 0 0)
    (hR : KgPrfRegs s) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (hB : PrfBuf s seed 0) :
    SafeSimRun keygenImage s (hQuery (wirePrfHt 3 0 g c seed)) 5 (fun t a k =>
      t.pc = (if c + 1 < ncalls then KCF 31 else KCF 36) ∧ RegsPreserved [.x6, .x12] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 3 g (c + 1) 0 0 ∧ t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨5, 4 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11, h3⟩ := hR
  have s1 := symRun_safe_sound kgPrfP1Sym (CodeAt.sub codeAt_KG_coefs 31 1 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, kgPrfP1Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h3]; decide)
  set t1 := kgPrfP1Sym.res.toState s with ht1
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : t1.getMem 0x1000#64 = packHdr0 TAG_PRF 0 3 g c 0 0 := by
    have := read_reg kgPrfP1Sym.res.st s (KCF 32) .x3 0#64 (v := .reg .x6) rfl
    rw [h3] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → t1.getMem m = s.getMem m := fun m hm => by
    rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [kgPrfP1Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simpa only [Addr.eval, E.eval, h3, BitVec.add_zero] using hm
  have p1 : t1.pc = KCF 32 := rfl
  have hf : fetch keygenImage t1 = some (.base .ECALL) := (CodeAt.fetch_at codeAt_KG_coefs 32 0x00000073#32 rfl t1 p1).trans decode_ecall
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1 ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
  have hq : hashInput t1 = wirePrfHt 3 0 g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [a1, (m1 _ (by decide)).trans b1, (m1 _ (by decide)).trans b2, (m1 _ (by decide)).trans b3,
      (m1 _ (by decide)).trans b4, (m1 _ (by decide)).trans b5, (m1 _ (by decide)).trans b6, (m1 _ (by decide)).trans b7]
  refine ((SafeSimRun.steps_then s1 (SafeSimRun.of_hash hf (by rw [r1, h5]) hva ⟨Or.inl (by rw [r1, h10, r1, h11]; decide), Or.inl (by rw [r1, h12, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)⟩ hq)).then_steps_var (M := 3) ?_).conseq (by simp [kgPrfP1Sym.res]) (fun _ _ _ h _ => h)
  rintro z a k ⟨k', ⟨rfl, rfl⟩, -, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = KCF 33 := by rw [writeHash_pc, p1]; decide
  generalize writeHash t1 a = z at *
  have s3 := symRun_safe_sound kgPrfP2Sym (CodeAt.sub codeAt_KG_coefs 33 3 (by decide +kernel)) z pz (by simp [Result.obligsSafe, kgPrfP2Sym.res, Oblig.allSafe])
  have e6 := (rz .x6).trans h6
  have e7 := (rz .x7).trans h7
  have e9 := (rz .x9).trans h9
  have e12' := (rz .x12).trans h12
  have h32 : BitVec.ofNat 64 (0x4000 + 32 * c) + 32#64 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  refine ⟨3, 3, kgPrfP2Sym.res.toState z, le_rfl, s3, ?_, fun r hr => (SymState.regsPreserved (clob := [.x6, .x12]) rfl z _ r hr).trans (rz r), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState, SymState.toState_pc, kgPrfP2Sym.res, E.eval, BinOp.eval, CmpOp.eval, e12', e9, h32]
    rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases hlt : c + 1 < ncalls
    · rw [if_pos hlt, if_pos (by rw [decide_eq_true_eq]; omega)]; decide
    · rw [if_neg hlt, if_neg (by rw [decide_eq_true_eq]; omega)]; decide
  · simp only [Result.toState, SymState.toState_getReg, kgPrfP2Sym.res, RegFile.get, E.eval, BinOp.eval, e6, e7]; exact hdr_succ 3 g c (by omega)
  · simp only [Result.toState, SymState.toState_getReg, kgPrfP2Sym.res, RegFile.get, E.eval, BinOp.eval, e12', h32]
  · intro i hi
    dsimp only [Result.toState]
    rw [SymState.memEq_of_nil rfl z _]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa using hwo.1
    · rw [show 8 * 1 = 8 from rfl, ← bv_ofNat_add]; exact hwo.2.1
    · rw [show 8 * 2 = 16 from rfl, ← bv_ofNat_add]; exact hwo.2.2.1
    · rw [show 8 * 3 = 24 from rfl, ← bv_ofNat_add]; exact hwo.2.2.2
  · intro m hm
    dsimp only [Result.toState]
    rw [SymState.memEq_of_nil rfl z _]
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have hne : ∀ k < 4, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 (8 * k) := fun k hk e => by
      rw [bv_ofNat_add] at e; subst e; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [hwn m (by simpa using hne 0 (by decide)) (hne 1 (by decide)) (hne 2 (by decide)) (hne 3 (by decide)),
        m1 m (by rintro rfl; revert h1; decide)]
  · simp [ExecCost.add, wirePrfHt, wirePrf, mkQuery_blocks, kgPrfP1Sym.res]; decide

private theorem kg_cf_prf (seed : BitVec 128) (g ncalls : Nat) (hnc : ncalls ≤ 13) :
    ∀ n c, 0 < n → c + n = ncalls → ∀ s : MachineState, s.pc = KCF 31 → s.getReg .x6 = packHdr0 TAG_PRF 0 3 g c 0 0 →
      KgPrfRegs s → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → PrfBuf s seed 0 →
      SafeSimRun keygenImage s (seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) n c) (5 * n) (fun t as k =>
        t.pc = KCF 36 ∧ RegsPreserved [.x6, .x12] s t ∧ as.length = n ∧
        (∀ j < n, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + n))] s t ∧
        k = ⟨5 * n, n * (4 + ORACLE_QUERY_RISCV_CYCLES), n, n⟩)
  | 0, c, hn, _, _, _, _, _, _, _, _ => by omega
  | 1, c, _, hc, s, hpc, h6, hR, h9, h12, hB => by
    have he : seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) 1 c = (fun a => [a]) <$> hQuery (wirePrfHt 3 0 g c seed) := by
      simp [seqM, map_eq_bind_pure_comp]
    rw [he, show 5 * 1 = 5 by decide]
    refine ((kg_cf_turn seed g ncalls c hnc (by omega) s hpc h6 hR h9 h12 hB).map (fun a => [a])).conseq le_rfl ?_
    rintro t as k ⟨a, ⟨p, r, -, -, w, m, rfl⟩, rfl⟩ -
    rw [if_neg (by omega)] at p
    refine ⟨p, r, rfl, fun j hj i hi => ?_, m, by simp⟩
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, List.getD_cons_zero]; exact w i hi
  | n + 2, c, _, hc, s, hpc, h6, hR, h9, h12, hB => by
    have he : seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) (n + 2) c =
        hQuery (wirePrfHt 3 0 g c seed) >>= fun a => (a :: ·) <$> seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) (n + 1) (c + 1) := by
      simp [seqM, map_eq_bind_pure_comp]
    rw [he]
    refine (SafeSimRun.bind_flat (kg_cf_turn seed g ncalls c hnc (by omega) s hpc h6 hR h9 h12 hB) (m₂ := 5 * (n + 1)) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t1 a k1 ⟨p1, r1, v6, v12, w1, m1, rfl⟩ -
    rw [if_pos (by omega)] at p1
    have hR1 : KgPrfRegs t1 := ⟨(r1 .x5 (by decide)).trans hR.1, (r1 .x7 (by decide)).trans hR.2.1, (r1 .x10 (by decide)).trans hR.2.2.1,
      (r1 .x11 (by decide)).trans hR.2.2.2.1, (r1 .x3 (by decide)).trans hR.2.2.2.2⟩
    have h9' : t1.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) := (r1 .x9 (by decide)).trans h9
    have hB1 : PrfBuf t1 seed 0 := by
      have km : ∀ o : Nat, 8 ≤ o → o < 64 → t1.getMem (BitVec.ofNat 64 (0x1000 + o)) = s.getMem (BitVec.ofNat 64 (0x1000 + o)) := fun o ho1 ho2 =>
        m1 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      exact ⟨(km 8 (by decide) (by decide)).trans hB.1, (km 16 (by decide) (by decide)).trans hB.2.1,
        (km 24 (by decide) (by decide)).trans hB.2.2.1, (km 32 (by decide) (by decide)).trans hB.2.2.2.1,
        (km 40 (by decide) (by decide)).trans hB.2.2.2.2.1, (km 48 (by decide) (by decide)).trans hB.2.2.2.2.2.1,
        (km 56 (by decide) (by decide)).trans hB.2.2.2.2.2.2⟩
    refine ((kg_cf_prf seed g ncalls hnc (n + 1) (c + 1) (by omega) (by omega) t1 p1 v6 hR1 h9' v12 hB1).map (a :: ·)).conseq le_rfl ?_
    rintro t2 as k2 ⟨bs, ⟨p2, r2, hl2, w2, m2, rfl⟩, rfl⟩ -
    refine ⟨p2, r1.trans r2 (fun _ h => h) (fun _ h => h), by simp [hl2], fun j hj i hi => ?_, ?_, ?_⟩
    · cases j with
      | zero =>
        rw [Nat.add_zero, List.getD_cons_zero]
        exact (m2 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (w1 i hi)
      | succ j =>
        rw [List.getD_cons_succ, show c + (j + 1) = (c + 1) + j by omega]
        exact w2 j (by omega) i hi
    · intro m hm
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hm
      rw [m2 m (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m1 m (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    · simp only [ExecCost.add]; congr 1 <;> ring

private def kgDigClob : List Reg := .x19 :: .x13 :: .x15 :: .x16 :: limbClobKg

private theorem kg_cf_dig (ncalls ncoefs X k : Nat) (hnc : 0 < ncalls ∧ ncalls ≤ 13) (hnco : ncoefs ≤ 25) (hk : k < ncoefs)
    (s : MachineState) (hpc : s.pc = KCF 36)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls)) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs))
    (hX : X < 2 ^ (64 * (4 * ncalls))) (hL : Lims s (4 * ncalls) X) :
    ∃ t, SafeSteps keygenImage s (110 * (4 * ncalls) + 13) (158 * (4 * ncalls) + 13) t ∧
      t.pc = (if k + 1 = ncoefs then KCF 54 else KCF 36) ∧ RegsPreserved kgDigClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * (k + 1)) ∧ Lims t (4 * ncalls) (X / P_F) ∧
      NodeAt t (BitVec.ofNat 64 (0x4200 + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x4000 + 32 * ncalls), (0x4200 + 32 * k, 0x4200 + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_safe_sound kgDivInitSym (CodeAt.sub codeAt_KG_coefs 36 8 (by decide +kernel)) s hpc (by simp [Result.obligsSafe, kgDivInitSym.res, Oblig.allSafe]) (by decide +kernel)
  set t1 := kgDivInitSym.res.toState s with ht1
  have r1 : RegsPreserved kgDigClob s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = KCF 36 + BitVec.ofNat 64 (4 * 8) := by change KCF 44 = _; decide
  have hneg4 : (18446744073709551612#64 : Word).toNat = 2 ^ 64 - 4 := by decide
  have t1_21 : t1.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * (4 * ncalls - 1) + 4) := by
    simp only [ht1, Result.toState, SymState.toState_getReg, kgDivInitSym.res, RegFile.get, E.eval, BinOp.eval, h9]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hneg4, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
  have t1_13 : t1.getReg .x13 = BitVec.ofNat 64 (2 ^ 32) := by
    simp only [ht1, Result.toState, SymState.toState_getReg, kgDivInitSym.res, RegFile.get, E.eval]; decide
  have t1_15 : t1.getReg .x15 = 0#64 := rfl
  have t1_16 : t1.getReg .x16 = 0#64 := rfl
  have t1_A : NatRegs t1 .x10 .x11 .x12 0 := ⟨rfl, rfl, rfl⟩
  have k1 : t1.getReg .x19 = s.getReg .x19 := rfl
  have hnl : (4 * ncalls - 1) + 1 = 4 * ncalls := by omega
  obtain ⟨t2, s2, p2, r2, l2, m2, v2⟩ := cf_limbs_kg_safe codeAt_KG_mulmod divBody_KG (4 * ncalls) X (by omega) (4 * ncalls - 1) (by omega) t1 p1 t1_21
    ((r1 _ (by decide)).trans h18) t1_13 t1_15 t1_16 (by rw [hnl, Nat.div_eq_of_lt hX]; exact t1_A) (fun j hj => by rw [m1]; exact hL j (by omega))
  rw [hnl] at s2 l2 m2
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have p2' : t2.pc = KCF 49 := p2.trans (by decide)
  have s3 := symRun_safe_sound kgDivStoreSym (CodeAt.sub codeAt_KG_coefs 49 5 (by decide +kernel)) t2 p2' (by
    simp only [Result.obligsSafe, kgDivStoreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e19]
    have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
    refine ⟨?_, ?_, ?_⟩ <;> (apply safeAccessValid_of_nat; (simp only [wadd, wof]; omega); (simp only [wadd, wof]; omega); (left; simp only [wadd, wof, VM_LO]; omega))) (by decide +kernel)
  have eg : BitVec.ofNat 64 (0x4200 + 32 * k) + 32#64 = BitVec.ofNat 64 (0x4200 + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ m, (∀ i < 3, m ≠ BitVec.ofNat 64 (0x4200 + 32 * k + 8 * i)) → (kgDivStoreSym.res.toState t2).getMem m = t2.getMem m := by
    intro m hm
    rw [Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [kgDivStoreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by simp only [kgDivInitSym.res, kgDivStoreSym.res]; omega) (by simp only [kgDivInitSym.res, kgDivStoreSym.res]; omega), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.toState, SymState.toState_pc, kgDivStoreSym.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = ncoefs
    · rw [if_pos h0, if_neg (by omega)]; decide
    · rw [if_neg h0, if_pos (by omega)]; decide
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [Result.toState, SymState.toState_getReg, kgDivStoreSym.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg kgDivStoreSym.res.st t2 (kgDivStoreSym.res.pc.eval t2) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg kgDivStoreSym.res.st t2 (kgDivStoreSym.res.pc.eval t2) .x19 8#64 (v := .reg .x11) rfl).trans v2.2.1,
      (read_reg kgDivStoreSym.res.st t2 (kgDivStoreSym.res.pc.eval t2) .x19 16#64 (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem m fun i hi => by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega,
        m2 m fun r hr => by rw [List.mem_singleton.1 hr]; dsimp only; omega, m1]

private theorem kg_cf_digs_safe (ncalls ncoefs : Nat) (hnc : 0 < ncalls ∧ ncalls ≤ 13) (hnco : ncoefs ≤ 25) :
    ∀ d k X, k + d + 1 = ncoefs → ∀ s : MachineState, s.pc = KCF 36 →
      s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k) →
      s.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) →
      X < 2 ^ (64 * (4 * ncalls)) → Lims s (4 * ncalls) X →
      ∃ t, SafeSteps keygenImage s ((110 * (4 * ncalls) + 13) * (d + 1)) ((158 * (4 * ncalls) + 13) * (d + 1)) t ∧
        t.pc = KCF 54 ∧ RegsPreserved kgDigClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (0x4200 + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x4000 + 32 * ncalls), (0x4200 + 32 * k, 0x4200 + 32 * ncoefs)] s t
  | 0, k, X, hk, s, hpc, h9, h18, h19, h20, hX, hL => by
    obtain ⟨t, st, pt, rt, -, -, nt, mt⟩ := kg_cf_dig ncalls ncoefs X k hnc hnco (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_pos (by omega)] at pt
    refine ⟨t, st.of_eq (by omega) (by omega), pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      rw [Nat.add_zero, pow_zero, Nat.div_one]; exact nt
    · rw [show ncoefs = k + 1 by omega]; exact mt
  | d + 1, k, X, hk, s, hpc, h9, h18, h19, h20, hX, hL => by
    obtain ⟨t, st, pt, rt, et, lt, nt, mt⟩ := kg_cf_dig ncalls ncoefs X k hnc hnco (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [if_neg (by omega)] at pt
    obtain ⟨u, su, pu, ru, nu, mu⟩ := kg_cf_digs_safe ncalls ncoefs hnc hnco d (k + 1) (X / P_F) (by omega) t pt
      ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et ((rt _ (by decide)).trans h20)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
    · cases i with
      | zero =>
        have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (0x4200 + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (0x4200 + 32 * k + 8 * j)) := fun j hj => mu _ fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega
        obtain ⟨n0, n1, n2⟩ := nt
        rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
        rw [pow_zero, Nat.div_one]
        exact ⟨(hf 0 (by omega)).trans n0, by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1,
          by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2⟩
      | succ i =>
        have h := nu i (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h; exact h
    · have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> (intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega)

theorem kg_coefs_spec (s : MachineState) (hpc : s.pc = KG_PC_coefs) (seed : BitVec 128) (g : Nat) (hg : g < 35)
    (hsp : StackMS s 16) (hgp : s.getReg .x3 = 0x1000#64) (hseed : SkSeedInMem s seed)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 g) (ha4 : s.getReg .x25 = KG_COEF_A) :
    SafeSimRun keygenImage s (S2769.Scheme.coefsM seed 3 0 g) 143500 (fun t cs c =>
      Ret s t kgCfClob [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528), stk s 16] ∧
      CoefAt t KG_COEF_A cs ∧ cs.length = S2769.grpCoefs 3 g ∧ Cost c 206000 (S2769.grpCalls 3 g)) := by
  have hgm : S2769.grpLeaves 3 g = if g = 34 then 4 else 12 := by
    unfold S2769.grpLeaves; have : htN 3 = 412 := rfl; rw [this]; split_ifs <;> omega
  set ncalls : Nat := S2769.grpCalls 3 g with hnc_def
  set ncoefs : Nat := S2769.grpCoefs 3 g with hnco_def
  have hnc_eq : ncalls = if g = 34 then 5 else 13 := by unfold ncalls S2769.grpCalls; rw [hgm]; split_ifs <;> omega
  have hnco_eq : ncoefs = if g = 34 then 9 else 25 := by unfold ncoefs S2769.grpCoefs; rw [hgm]; split_ifs <;> omega
  have hnc_bd : 0 < ncalls ∧ ncalls ≤ 13 := by split_ifs at hnc_eq <;> omega
  have hnco_bd : 1 ≤ ncoefs ∧ ncoefs ≤ 25 := by split_ifs at hnco_eq <;> omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  obtain ⟨F, hFn⟩ : ∃ F, (s.getReg .x2).toNat = F + 16 := ⟨(s.getReg .x2).toNat - 16, by omega⟩
  have hspF : s.getReg .x2 = BitVec.ofNat 64 (F + 16) := by rw [← hFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_coefs 0 2 (by decide +kernel); rwa [show KG_PC_coefs + BitVec.ofNat 64 (4 * 0) = KG_PC_coefs from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hspF
  have hgp1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have ha2' : t1.getReg .x12 = BitVec.ofNat 64 g := (r1 .x12 (by decide)).trans ha2
  have ha4' : t1.getReg .x25 = KG_COEF_A := (r1 .x25 (by decide)).trans ha4
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1 (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; omega)
  have sH := symRun_safe_sound kgCfHeadSym (CodeAt.sub codeAt_KG_coefs 2 6 (by decide +kernel)) t1 (p1.trans (by decide)) trivial
  set th := kgCfHeadSym.res.toState t1 with hth
  have rH : RegsPreserved [.x5, .x6, .x9, .x18, .x19] t1 th := SymState.regsPreserved rfl t1 _
  have mH : ∀ a, th.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  obtain ⟨t1', kbr, hkbr, sBr, p1', r1', m1', f5', f9', f18', f19'⟩ :
      ∃ t1' kbr, kbr ≤ 8 ∧ SafeSteps keygenImage t1 kbr kbr t1' ∧ t1'.pc = KCF 10 ∧
      RegsPreserved [.x5, .x6, .x9, .x18, .x19] t1 t1' ∧ (∀ a, t1'.getMem a = t1.getMem a) ∧
      t1'.getReg .x5 = KG_COEF_A + BitVec.ofNat 64 (32 * (ncoefs - 1)) ∧
      t1'.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) ∧
      t1'.getReg .x18 = 0x4000#64 ∧ t1'.getReg .x19 = KG_COEF_A := by
    by_cases hg34 : g = 34
    · rw [if_pos hg34] at hnc_eq hnco_eq
      have ph : th.pc = KCF 8 := by
        simp only [hth, Result.toState, SymState.toState_pc, kgCfHeadSym.res, E.eval, BinOp.eval, CmpOp.eval, ha2', hg34]; decide
      have sT := symRun_safe_sound kgCfTailSym (CodeAt.sub codeAt_KG_coefs 8 2 (by decide +kernel)) th ph trivial
      set tt := kgCfTailSym.res.toState th with htt
      refine ⟨tt, 8, le_rfl, (sH.trans sT).of_eq (by simp [kgCfHeadSym.res, kgCfTailSym.res]) (by simp [kgCfHeadSym.res, kgCfTailSym.res]),
        rfl, rH.trans (SymState.regsPreserved (clob := [.x5, .x9]) rfl th _) (fun _ h => h) (by decide),
        fun a => (SymState.memEq_of_nil rfl th _ a).trans (mH a), ?_, ?_, rfl, ha4'⟩
      · simp only [htt, Result.toState, SymState.toState_getReg, kgCfTailSym.res, RegFile.get, E.eval, BinOp.eval,
          rH .x25 (by decide), ha4', hnco_eq]
      · simp only [htt, Result.toState, SymState.toState_getReg, kgCfTailSym.res, RegFile.get, E.eval, BinOp.eval,
          show th.getReg .x18 = 0x4000#64 from rfl, hnc_eq]; decide
    · rw [if_neg hg34] at hnc_eq hnco_eq
      have hne34 : BitVec.ofNat 64 g ≠ 34#64 := by
        intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      have ph : th.pc = KCF 10 := by
        simp only [hth, Result.toState, SymState.toState_pc, kgCfHeadSym.res, E.eval, CmpOp.eval, ha2',
          bne_iff_ne, ne_eq, hne34, not_false_eq_true, ↓reduceIte]; rfl
      refine ⟨th, 6, by decide, sH.of_eq (by simp [kgCfHeadSym.res]) (by simp [kgCfHeadSym.res]),
        ph, rH, mH, ?_, ?_, rfl, ha4'⟩
      · simp only [hth, Result.toState, SymState.toState_getReg, kgCfHeadSym.res, RegFile.get, E.eval, BinOp.eval, ha4', hnco_eq]
      · simp only [hth, Result.toState, SymState.toState_getReg, kgCfHeadSym.res, RegFile.get, E.eval, hnc_eq]
  have hgp1' : t1'.getReg .x3 = 0x1000#64 := (r1' .x3 (by decide)).trans hgp1
  have ha2'' : t1'.getReg .x12 = BitVec.ofNat 64 g := (r1' .x12 (by decide)).trans ha2'
  have ha4'' : t1'.getReg .x25 = KG_COEF_A := (r1' .x25 (by decide)).trans ha4'
  have s2 := symRun_safe_sound kgCfBodySym (CodeAt.sub codeAt_KG_coefs 10 21 (by decide +kernel)) t1' p1' (by
    simp only [Result.obligsSafe, kgCfBodySym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp1', ha4'']; decide)
  set t2 := kgCfBodySym.res.toState t1' with ht2
  have p2 : t2.pc = KCF 31 := rfl
  have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x20] t1' t2 := SymState.regsPreserved rfl t1' _
  have f6 : t2.getReg .x6 = packHdr0 TAG_PRF 0 3 g 0 0 0 := by
    rw [← packHdr0_prfHt 3 g 0 (by decide) (by omega) (by decide)]
    simp only [ht2, Result.toState, SymState.toState_getReg, kgCfBodySym.res, RegFile.get, E.eval, BinOp.eval, ha2'']
    rw [show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero]
    rw [show (12288#64 ||| BitVec.ofNat 64 g <<< 16) ||| 1#64 = (1#64 ||| (BitVec.ofNat 64 3 <<< 12)) ||| BitVec.ofNat 64 g <<< 16 by
      rw [BitVec.or_comm 12288#64, BitVec.or_assoc, show (12288#64 ||| 1#64 : Word) = 1#64 ||| (BitVec.ofNat 64 3 <<< 12) by decide, BitVec.or_comm]]
  have fR : KgPrfRegs t2 := ⟨rfl, by simp only [ht2, Result.toState, SymState.toState_getReg, kgCfBodySym.res, RegFile.get, E.eval, BinOp.eval], hgp1', rfl, hgp1'⟩
  have f9 : t2.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) := (r2 .x9 (by decide)).trans f9'
  have f12 : t2.getReg .x12 = 0x4000#64 := f18'
  have f18 : t2.getReg .x18 = 0x4000#64 := (r2 .x18 (by decide)).trans f18'
  have f19 : t2.getReg .x19 = 0x4200#64 := (r2 .x19 (by decide)).trans f19'
  have f20 : t2.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) := by
    apply BitVec.eq_of_toNat_eq
    simp only [ht2, Result.toState, SymState.toState_getReg, kgCfBodySym.res, RegFile.get, E.eval, BinOp.eval, f5',
      show KG_COEF_A = BitVec.ofNat 64 0x4200 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have fB : PrfBuf t2 seed 0 := by
    have rd3 : ∀ (off : Word) (v : E), readMem { noAlias := true } ⟨some (.reg .x3), off⟩ kgCfBodySym.res.st.mem = some (v, []) →
        t2.getMem (0x1000#64 + off) = v.eval t1' := fun off v hr => by
      rw [← hgp1', ht2, Result.toState, SymState.toState_getMem]; exact readMem_sound hr t1' (by simp)
    exact ⟨rd3 8#64 (.c 0#64) rfl, (rd3 16#64 (.ld (.c 16#64)) rfl).trans ((m1' _).trans hseed1.1),
      (rd3 24#64 (.ld (.c 24#64)) rfl).trans ((m1' _).trans hseed1.2), rd3 32#64 (.c 0#64) rfl, rd3 40#64 (.c 0#64) rfl,
      rd3 48#64 (.c 0#64) rfl, rd3 56#64 (.c 0#64) rfl⟩
  have fL : t2.getMem (KG_COEF_A + 800#64) = KG_COEF_A + BitVec.ofNat 64 (32 * (ncoefs - 1)) := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x25), 800#64⟩) (ws := kgCfBodySym.res.st.mem) rfl t1' (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, hgp1', ha4''] <;> decide)
    rw [ht2, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, ha4'', f5'] at h ⊢; exact h
  have m2 : MemEqOutside [(0x1000, 0x1040), (0x4520, 0x4528)] t1' t2 := by
    refine SymState.memEqOutside t1' _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..); have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [kgCfBodySym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hgp1', ha4''] <;> rintro rfl <;> revert h1 h2 <;> decide
  unfold S2769.Scheme.coefsM
  rw [← hnc_def, ← hnco_def]
  have hR := ((kg_cf_prf seed g ncalls hnc_bd.2 ncalls 0 hnc_bd.1 (Nat.zero_add _) t2 p2 f6 fR f9 f12 fB).map
    (fun as => coefsOf ncoefs (joinAns as))).then_steps_var (M := 143350) (Q := fun t cs c =>
      Ret s t kgCfClob [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528), stk s 16] ∧
      CoefAt t KG_COEF_A cs ∧ cs.length = ncoefs ∧ Cost c 205950 ncalls) (by
    rintro t3 cs c ⟨as, ⟨p3, r3, hlen, hw, m3, rfl⟩, rfl⟩ -
    have hL : Lims t3 (4 * ncalls) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h; rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * ncalls)) := by
      have := joinAns_lt as; rwa [hlen] at this
    obtain ⟨t4, s4, p4, r4, n4, m4⟩ := kg_cf_digs_safe ncalls ncoefs hnc_bd hnco_bd.2 (ncoefs - 1) 0 (joinAns as) (by omega)
      t3 p3 ((r3 .x9 (by decide)).trans f9) ((r3 .x18 (by decide)).trans f18) ((r3 .x19 (by decide)).trans f19) ((r3 .x20 (by decide)).trans f20) hX hL
    have e2_4 : t4.getReg .x2 = BitVec.ofNat 64 F := (r4 .x2 (by decide)).trans ((r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans ((r1' .x2 (by decide)).trans e2)))
    obtain ⟨t5, s5, p5, r5, _, e2_5, m5⟩ := tail_rest1_spec (CodeAt.sub codeAt_KG_coefs 54 1 (by decide +kernel)) decode_jal_x0_m228 (by decide) t4 p4 F (by omega) (by omega) (by omega) e2_4
    have M41 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528)] t1 t4 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [m4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
          m2 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), m1']
    have hstep_bd : (110 * (4 * ncalls) + 13) * (ncoefs - 1 + 1) + 4 ≤ 143350 := by
      split_ifs at hnc_eq hnco_eq <;> rw [hnc_eq, hnco_eq] <;> decide
    have hcyc_bd : (158 * (4 * ncalls) + 13) * (ncoefs - 1 + 1) + 4 + ncalls * 4 ≤ 205950 := by
      split_ifs at hnc_eq hnco_eq <;> rw [hnc_eq, hnco_eq] <;> decide
    refine ⟨_, _, t5, hstep_bd, s4.trans s5, ⟨?_, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_⟩
    · rw [p5, M41 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), w1]
    · intro r hr
      by_cases h2 : r = .x2
      · subst h2; exact e2_5.trans hspF.symm
      · rw [r5 r (by revert hr h2; cases r <;> decide), r4 r (by revert hr; cases r <;> decide), r3 r (by revert hr; cases r <;> decide),
            r2 r (by revert hr; cases r <;> decide), r1' r (by revert hr; cases r <;> decide), r1 r (by revert h2; cases r <;> decide)]
    · intro a ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, hFn] at ha
      rw [m5, M41 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.1, ha.2.2.1⟩),
          m1 a (by simp only [List.forall_mem_singleton]; omega)]
    · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← coefsOf_getD ncoefs _ i hi, Nat.zero_add, ← bv_ofNat_add] at h
        simpa only [NodeAt, m5] using h
      · have hA800 : (KG_COEF_A + 800#64).toNat = 0x4520 := by decide
        rw [coefsOf_length, m5, m4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hA800]; omega),
            m3 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hA800]; omega), fL]
    · simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; constructor <;> omega)
  have hR2 := SafeSimRun.steps_then ((s1.trans sBr).trans s2) hR
  rw [map_eq_bind_pure_comp] at hR2
  have hst_tot : 2 + kbr + kgCfBodySym.res.steps + (5 * ncalls + 143350) ≤ 143500 := by
    have hkbs : kgCfBodySym.res.steps = 21 := rfl
    have hnc13 : ncalls ≤ 13 := hnc_bd.2
    clear * - hkbr hkbs hnc13; omega
  refine hR2.conseq hst_tot ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨hc1, hc2⟩ := h4
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1 hc2 ⊢
  have hkbc : kgCfBodySym.res.cycles = 21 := rfl
  clear * - hkbr hkbc hc1 hc2; constructor <;> omega

/-! ### 3. Inlined leaf body + `KG_ht_tree` (`l = 3, tree = 0`, PRF-12, tail-calling `KG_ms_search`) -/

def kgLfClob : List Reg := [.x8, .x9, .x21, .x24, .x26, .x27] ++ callerClob
private abbrev KTR (k : Nat) : Word := KG_PC_ht_tree + BitVec.ofNat 64 (4 * k)

shrincs_block kgTrProSym := symRun {} ((CODE_KG_ht_tree.drop 2).take 4) (KTR 2) 15
shrincs_block kgTrChkSym := symRun {} ((CODE_KG_ht_tree.drop 6).take 3) (KTR 6) 15
shrincs_block kgTrCfSym := symRun {} ((CODE_KG_ht_tree.drop 9).take 1) (KTR 9) 15
shrincs_block kgTrS10Sym := symRun {} ((CODE_KG_ht_tree.drop 11).take 1) (KTR 11) 10
shrincs_block kgLfInitSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 12).take 7) (KTR 12) 15
shrincs_block kgLfASym := symRun {} ((CODE_KG_ht_tree.drop 19).take 3) (KTR 19) 10
shrincs_block kgLfBSym := symRun {} ((CODE_KG_ht_tree.drop 23).take 6) (KTR 23) 20
shrincs_block kgLfCSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 30).take 9) (KTR 30) 20
shrincs_block kgLfDSym := symRun {} ((CODE_KG_ht_tree.drop 39).take 1) (KTR 39) 10
shrincs_block kgLfESym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 41).take 8) (KTR 41) 30
shrincs_block kgTrSlotLtSym := symRun {} ((CODE_KG_ht_tree.drop 51).take 3) (KTR 51) 10
shrincs_block kgTrSlotGeSym := symRun {} ((CODE_KG_ht_tree.drop 54).take 1) (KTR 54) 10
shrincs_block kgTrStSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 55).take 7) (KTR 55) 20
shrincs_block kgTrTailSym := symRun {} ((CODE_KG_ht_tree.drop 62).take 3) (KTR 62) 15

/-- When `ds = []`, `oneChainM` runs a single 42-step chain and duplicates its result. -/
private theorem oneChainM_nil (lf c : Nat) (cs : List Nat) (es : List Node) :
    S2769.Machine.TreeT.oneChainM 3 0 lf cs [] es c = (fun x => (x, x)) <$> S2769.Machine.TreeT.runM 3 0 lf c es 0 42 (S2769.startOf cs lf c) := by
  simp only [S2769.Machine.TreeT.oneChainM, List.getD_nil, htW, Nat.sub_zero, S2769.Machine.TreeT.runM]
  split_ifs
  · simp [htChainM, seqM]
  · simp [foldChainM, seqM]

/-- Closed-form slot formula for layer 3 (`htN 3 = 412`). -/
private theorem leafSlot3_eq : ∀ i < 412, S2769.Machine.TreeT.leafSlot 3 i = if i < 312 then i + 512 else i + 100 := by decide +kernel

/-- Invariant across the 22 chains of the inlined leaf inside `KG_ht_tree`. -/
private structure KgLeafInv (F lf : Nat) (s : MachineState) (c : Nat) (xs : List (Node × Node)) (t : MachineState) : Prop where
  pc : t.pc = if c < 22 then KTR 19 else KTR 39
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r21 : t.getReg .x21 = 12288#64 ||| (BitVec.ofNat 64 lf <<< 16)
  r23 : t.getReg .x23 = BitVec.ofNat 64 lf
  r25 : t.getReg .x25 = KG_COEF_A
  r26 : t.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + c + 1)
  r27 : t.getReg .x27 = BitVec.ofNat 64 c
  hi : t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (xs.map Prod.fst))
  keep : RegsPreserved kgLfClob s t
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 16, F)] s t
  len : xs.length = c
  ends : ∀ j < c, t.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (xs.getD j 0).1 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (xs.getD j 0).1
  zero15 : c ≤ 19 → t.getMem 0x1740#64 = 0#64 ∧ t.getMem 0x1748#64 = 0#64
  pairs : 19 < c → PairBlk t 3 0 ((xs.take 19).map Prod.fst)

private theorem seqM_congr {α : Type} (f g : Nat → OracleComp HashSpec α) :
    ∀ n k, (∀ i, k ≤ i → i < k + n → f i = g i) → seqM f n k = seqM g n k
  | 0, _, _ => rfl
  | n + 1, k, h => by simp only [seqM, h k le_rfl (by omega), seqM_congr f g n (k + 1) (fun i h1 h2 => h i (by omega) (by omega))]

set_option maxHeartbeats 400000 in
private theorem kg_leaf_step (F lf : Nat) (cs : List Nat) (s : MachineState) (hlf : lf < 412)
    (hF8 : F % 8 = 0) (hFlo : 0xfe0010 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES) (hcs : CoefAt s KG_COEF_A cs)
    (c : Nat) (xs : List (Node × Node)) (t : MachineState) (hc : c < 22) (I : KgLeafInv F lf s c xs t)
    (es : List Node) (hes : 19 ≤ c → es = (xs.take 19).map Prod.fst) {r a b : Nat} (hR : S2769.Machine.TreeT.Rt 3 c r a b) :
    SafeSimRun keygenImage t (S2769.Machine.TreeT.oneChainM 3 0 lf cs [] es c) (1440 + r + (if c = 19 then 120 else 0) + 42 * (a + 3)) (fun u y k =>
      KgLeafInv F lf s (c + 1) (xs ++ [y]) u ∧ Cost k (2050 + r + (if c = 19 then 120 else 0) + 42 * (b + 3)) 42) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hcsT : CoefAt t KG_COEF_A cs := by
    have hclen := hcs.len
    have hA : (KG_COEF_A : Word).toNat = 0x4200 := rfl
    have hk : ∀ k < 808, t.getMem (KG_COEF_A + BitVec.ofNat 64 k) = s.getMem (KG_COEF_A + BitVec.ofNat 64 k) := fun k hk => I.mem _ (by
      rw [add_nat (by omega), hA]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    exact ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
      obtain ⟨h0, h1, h2⟩ := hcs.mem j hj
      rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
      exact ⟨(hk _ (by omega)).trans h0, by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1], by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]⟩,
      (hk 800 (by omega)).trans hcs.last⟩
  -- A: 20..22
  have sA := symRun_safe_sound kgLfASym (CodeAt.sub codeAt_KG_ht_tree 19 3 (by decide +kernel)) t (by rw [I.pc, if_pos hc]) trivial
  set t1 := kgLfASym.res.toState t
  have rA : RegsPreserved [.x10, .x11, .x26] t t1 := SymState.regsPreserved rfl t _
  have mA : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have x10_1 : t1.getReg .x10 = BitVec.ofNat 64 ((lf % 12) * 22 + c + 1) := I.r26
  have x11_1 : t1.getReg .x11 = KG_COEF_A := I.r25
  have x26_1 : t1.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + (c + 1) + 1) := by
    simp only [t1, Result.toState, SymState.toState_getReg, kgLfASym.res, RegFile.get, E.eval, BinOp.eval, I.r26]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
  -- call poly_at at idx 23
  have hcallP : CallAt keygenImage (KTR 22) KG_PC_poly_at := ⟨0xe89ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 22 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t2, sC1, pC1, ra1, rC1, mC1⟩ := call_step_safe hcallP t1 rfl
  have sp2 : (t2.getReg .x2).toNat = F := by rw [rC1 .x2 (by decide), rA .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hcs2 : CoefAt t2 KG_COEF_A cs := ⟨hcsT.pos, hcsT.len, hcsT.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcsT.mem j hj; exact ⟨(mC1 _).trans ((mA _).trans h0), (mC1 _).trans ((mA _).trans h1), (mC1 _).trans ((mA _).trans h2)⟩,
    (mC1 _).trans ((mA _).trans hcsT.last)⟩
  obtain ⟨t3, kp, cycp, hkp, hcycp, sP, vP, pP, rP, mP⟩ := kg_polyAt_spec t2 pC1 ((lf % 12) * 22 + c + 1) cs (by omega) hcs2
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; omega⟩ ((rC1 .x10 (by decide)).trans x10_1) ((rC1 .x11 (by decide)).trans x11_1)
  have p3 : t3.pc = KTR 23 := by rw [pP, ra1]; decide
  have r3 : RegsPreserved (.x8 :: .x9 :: .x26 :: callerClob) t t3 :=
    (rA.trans rC1 (c := .x8 :: .x9 :: .x26 :: callerClob) (by decide) (by decide)).trans rP (fun _ h => h) (by decide)
  have x26_3 : t3.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + (c + 1) + 1) := (rP .x26 (by decide)).trans ((rC1 .x26 (by decide)).trans x26_1)
  have m3 : MemEqOutside [(F - 16, F)] t t3 := fun a ha => by
    rw [mP a (by simp only [List.forall_mem_singleton, stk, sp2] at ha ⊢; exact ha), mC1, mA]
  -- B: 24..29
  have sB := symRun_safe_sound kgLfBSym (CodeAt.sub codeAt_KG_ht_tree 23 6 (by decide +kernel)) t3 p3 trivial
  set t4 := kgLfBSym.res.toState t3
  have rB : RegsPreserved [.x13, .x14, .x15, .x16, .x17] t3 t4 := SymState.regsPreserved rfl t3 _
  have mB : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have r4 : RegsPreserved (.x8 :: .x9 :: .x26 :: callerClob) t t4 := r3.trans rB (fun _ h => h) (by decide)
  have hdr4 : t4.getReg .x13 = packHdr0 0 KIND_F_HT 3 lf c 0 0 := by
    have r21' : t3.getReg .x21 = 12288#64 ||| (BitVec.ofNat 64 lf <<< 16) := (r3 .x21 (by decide)).trans I.r21
    have r27' : t3.getReg .x27 = BitVec.ofNat 64 c := (r3 .x27 (by decide)).trans I.r27
    rw [← packHdr0_fHt 3 lf c (by decide) (by omega) (by omega)]
    simp only [t4, Result.toState, SymState.toState_getReg, kgLfBSym.res, RegFile.get, E.eval, BinOp.eval, r21', r27']
    rw [show (28#64 : Word).toNat % 64 = 28 from rfl, show (BitVec.ofNat 64 3 : Word) <<< 12 = 12288#64 from by decide, BitVec.or_comm]
  have arg4 : ChainArgs t4 3 0 lf c 0 42 (S2769.startOf cs lf c) := by
    have hst : S2769.startOf cs lf c = BitVec.ofNat 129 (polyAt ((lf % 12) * 22 + c + 1) cs) := by
      unfold S2769.startOf; simp only [L_MAX, Nat.mul_comm]
    rw [hst]
    exact ⟨⟨(rB .x10 (by decide)).trans vP.1, (rB .x11 (by decide)).trans vP.2.1, (rB .x12 (by decide)).trans vP.2.2⟩, hdr4, rfl, rfl, rfl, rfl⟩
  -- call run_fold at idx 30
  have hcallF : CallAt keygenImage (KTR 29) KG_PC_run_fold := ⟨0x090000ef#32, _, CodeAt.sub codeAt_KG_ht_tree 29 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t5, sC2, pC2, ra2, rC2, mC2⟩ := call_step_safe hcallF t4 rfl
  have r5 : RegsPreserved (.x8 :: .x9 :: .x26 :: callerClob) t t5 := r4.trans rC2 (fun _ h => h) (by decide)
  have x26_5 : t5.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + (c + 1) + 1) := (rC2 .x26 (by decide)).trans ((rB .x26 (by decide)).trans x26_3)
  have m5 : MemEqOutside [(F - 16, F)] t t5 := fun a ha => (mC2 a).trans ((mB a).trans (m3 a ha))
  have arg5 : ChainArgs t5 3 0 lf c 0 42 (S2769.startOf cs lf c) :=
    ⟨⟨(rC2 .x10 (by decide)).trans arg4.node.1, (rC2 .x11 (by decide)).trans arg4.node.2.1, (rC2 .x12 (by decide)).trans arg4.node.2.2⟩,
      (rC2 .x13 (by decide)).trans arg4.hdr, (rC2 .x14 (by decide)).trans arg4.tree, (rC2 .x15 (by decide)).trans arg4.st,
      (rC2 .x16 (by decide)).trans arg4.n, (rC2 .x17 (by decide)).trans arg4.z⟩
  have hgp5 : t5.getReg .x3 = 0x1000#64 := (r5 .x3 (by decide)).trans I.r3
  have sPre := (((sA.trans sC1).trans sP).trans sB).trans sC2
  have hrun : SafeSimRun keygenImage t5 (S2769.Machine.TreeT.runM 3 0 lf c es 0 42 (S2769.startOf cs lf c)) (r + (if c = 19 then 120 else 0) + 42 * (a + 3)) (fun u y k =>
      u.pc = KTR 30 ∧ NodeRegs u .x10 .x11 .x12 y ∧ RegsPreserved callerClob t5 u ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] t5 u ∧ (19 ≤ c → PairBlk u 3 0 es) ∧ Cost k (r + (if c = 19 then 120 else 0) + 42 * (b + 3)) 42) := by
    by_cases h15 : c < 19
    · simp only [S2769.Machine.TreeT.runM, foldA, htL, if_pos h15]
      obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
      · refine (runFoldLow_KG_safe t5 3 0 lf c 0 42 (S2769.startOf cs lf c) pC2 hgp5 (by decide) h15 (by decide) arg5).conseq (by omega) ?_
        rintro u y k ⟨hnd, ⟨hu1, hu2, hu3⟩, hkc⟩ _
        exact ⟨by rw [hu1, ra2]; decide, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide),
          fun a ha => hu3 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; exact ha.1),
          fun h => absurd h (by omega), cost_mono hkc (by omega) (by omega)⟩
      all_goals (simp only [foldA, htL] at z; omega)
    · have hFA : foldA 3 = 19 := by decide
      have hFM : foldM 3 = 10 := by decide
      simp only [S2769.Machine.TreeT.runM, hFA, if_neg h15]
      have hes' := hes (by omega)
      have helen : es.length = foldA 3 := by rw [hes', List.length_map, List.length_take, I.len, hFA]; omega
      have hFP : if c = foldA 3 then EndsIn t5 3 es else PairBlk t5 3 0 es := by
        split_ifs with heq
        · rw [hFA] at heq
          refine ⟨fun i hi => ?_, ((r5 .x24 (by decide)).trans I.hi).trans ?_⟩
          · have hi16 : i < 20 := by rw [hFM] at hi; exact hi
            have hm5 : ∀ o < 16, t5.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = t.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
              m5 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            by_cases hi15 : i < 19
            · have e1 := I.ends i (by omega)
              have e2 : es.getD i 0 = (xs.getD i 0).1 := by
                rw [hes', List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take_of_lt hi15]
                cases xs[i]? <;> rfl
              rw [e2]
              have z0 := hm5 0 (by omega); rw [Nat.add_zero] at z0
              have z8 := hm5 8 (by omega); rw [show 0x1610 + 16 * i + 8 = 0x1618 + 16 * i by omega] at z8
              exact ⟨z0.trans e1.1, z8.trans e1.2⟩
            · obtain rfl : i = 19 := by omega
              have e2 : es.getD 19 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [helen]; decide)]; rfl
              rw [e2]; obtain ⟨z0, z8⟩ := I.zero15 (by omega)
              have h0 := hm5 0 (by omega); have h8 := hm5 8 (by omega)
              exact ⟨h0.trans z0, h8.trans z8⟩
          · rw [hes', List.take_of_length_le (by rw [I.len]; omega)]
        · rw [hFA] at heq
          have hP := I.pairs (by omega)
          rw [← hes'] at hP
          exact S2769.Machine.TreeT.pairKeep (by decide) hP m5 (by simp only [List.forall_mem_singleton]; omega)
      have hC : r = 1 + foldC 3 c ∧ a = 23 ∧ b = 25 := by
        unfold S2769.Machine.TreeT.Rt at hR
        unfold foldC
        rw [hFA] at hR ⊢
        rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
        · omega
        · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hC
      refine (runFoldHigh_KG_safe t5 3 0 lf c 0 42 (S2769.startOf cs lf c) es pC2 hgp5 (by decide) (by rw [hFA]; omega) (by show c < 22; omega) (by show 0 + 42 ≤ htW 3 - 1; decide) helen arg5 hFP).conseq (by unfold foldCV foldC; rw [hFA]; split_ifs <;> omega) ?_
      rintro u y k ⟨hnd, hpb, ⟨hu1, hu2, hu3⟩, hkc⟩ _
      exact ⟨by rw [hu1, ra2]; decide, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide), hu3, fun _ => hpb, cost_mono hkc (by unfold foldCV foldC; rw [hFA]; split_ifs <;> omega) (by omega)⟩
  rw [oneChainM_nil]
  refine SafeSimRun.steps_then sPre ((hrun.map (fun x => (x, x))).then_steps_var (M := 9)
    (Q := fun u y k => KgLeafInv F lf s (c + 1) (xs ++ [y]) u ∧ Cost k (r + (if c = 19 then 120 else 0) + 42 * (b + 3) + 9) 42) ?_) |>.conseq (by simp only [kgLfASym.res, kgLfBSym.res]; omega) ?_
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
    have sC := symRun_safe_sound kgLfCSym (CodeAt.sub codeAt_KG_ht_tree 30 9 (by decide +kernel)) t6 p6 (by
      simp only [Result.obligsSafe, kgLfCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, r3_6, r27_6, haddr, haddr0, haddr8]
      constructor <;> (apply safeAccessValid_of_nat; (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (left; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)))
    set t7 := kgLfCSym.res.toState t6 with ht7
    have rC : RegsPreserved [.x5, .x6, .x24, .x27] t6 t7 := SymState.regsPreserved rfl t6 _
    have p7 : t7.pc = if c + 1 < 22 then KTR 19 else KTR 39 := by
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
    have mAll : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 16, F)] t t7 := fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mC a (by simp only [List.forall_mem_singleton]; omega),
          m6 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨ha.1, ha.2.2.1⟩),
          m5 a (by simp only [List.forall_mem_singleton]; exact ha.2.2.2)]
    refine ⟨9, 9, t7, le_rfl, sC, ⟨p7, (rAll .x2 (by decide)).trans I.r2, (rAll .x3 (by decide)).trans I.r3,
      (rC .x21 (by decide)).trans ((r6 .x21 (by decide)).trans ((r5 .x21 (by decide)).trans I.r21)),
      (rAll .x23 (by decide)).trans I.r23, (rAll .x25 (by decide)).trans I.r25,
      (rC .x26 (by decide)).trans ((r6 .x26 (by decide)).trans x26_5), r27_7, r24_7,
      I.keep.trans rAll (fun _ h => h) (fun _ h => h),
      fun a ha => (mAll a ha).trans (I.mem a ha),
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
      have hm' : ∀ a : Word, a.toNat = 0x1740 ∨ a.toNat = 0x1748 → t7.getMem a = t.getMem a := fun a ha => by
        rw [mC a (by simp only [List.forall_mem_singleton]; omega),
            m6 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
            m5 a (by simp only [List.forall_mem_singleton]; omega)]
      exact ⟨(hm' 0x1740#64 (by decide)).trans h0.1, (hm' 0x1748#64 (by decide)).trans h0.2⟩
    · have hlen := I.len
      have htk : ((xs ++ [(x, x)]).take 19).map Prod.fst = es := by
        rw [hes (by omega), List.take_append_of_le_length (by omega)]
      rw [htk]
      exact S2769.Machine.TreeT.pairKeep (by decide) (pb6 (by omega)) mC (by simp only [List.forall_mem_singleton]; omega)
    · exact cost_mono (cost_add hc6 (cost_steps _ _)) (by omega) (by omega)
  · rintro u y k ⟨k', ⟨h1, h2⟩, -, rfl⟩ _
    exact ⟨h1, cost_mono (cost_add (cost_steps _ _) h2) (by simp only [kgLfASym.res, kgLfBSym.res]; omega) (by omega)⟩

set_option maxHeartbeats 400000 in
shrincs_block kgDblPreSym := symRun { noAlias := true } (CODE_KG_dbl.take 15) KG_PC_dbl 25
shrincs_block kgDblSavSym := symRun {} ((CODE_KG_dbl.drop 16).take 1) (KG_PC_dbl + 64#64) 4
shrincs_block kgDblShfSym := symRun {} ((CODE_KG_dbl.drop 18).take 5) (KG_PC_dbl + 72#64) 8

private theorem kg_dbl_safe {s : MachineState} {lf : Nat} {ans : BitVec 256} (hlf : lf < 412)
    (hpc : s.pc = KG_PC_dbl) (hra : s.getReg .x1 &&& ~~~1#64 = KTR 51)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1730#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 lf) (hm8 : s.getMem 0x1738#64 = 0#64)
    (hwo : s.getMem 0x1040#64 = ans.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = ans.extractLsb' 64 64 ∧
      s.getMem 0x1050#64 = ans.extractLsb' 128 64 ∧ s.getMem 0x1058#64 = ans.extractLsb' 192 64) :
    SafeSimRun keygenImage s (ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM 3 0 lf ans) 50 (fun t nd c =>
      t.pc = KTR 51 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf 3 nd ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s t ∧
      MemEqOutside [(0x1040, 0x1060), (0x1730, 0x1770)] s t ∧ Cost c 50 1) := by
  have sPre := symRun_safe_sound kgDblPreSym (CodeAt.sub codeAt_KG_dbl 0 15 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, kgDblPreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h10, h12, ADDR_HOUT]; decide)
  set t1 := kgDblPreSym.res.toState s with ht1
  have rPre : RegsPreserved [.x6, .x7] s t1 := SymState.regsPreserved rfl s _
  have mPre : MemEqOutside [(0x1730, 0x1770)] s t1 := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    simp only [List.forall_mem_singleton] at ha
    simp only [kgDblPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h10] <;> rintro rfl <;> revert ha <;> decide
  have hf : fetch keygenImage t1 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_KG_dbl 15 0x00000073#32 rfl t1 rfl).trans decode_ecall
  have x5_1 : t1.getReg .x5 = 0#64 := (rPre .x5 (by decide)).trans h5
  have x10_1 : t1.getReg .x10 = 0x1730#64 := (rPre .x10 (by decide)).trans h10
  have x11_1 : t1.getReg .x11 = 64#64 := (rPre .x11 (by decide)).trans h11
  have x12_1 : t1.getReg .x12 = ADDR_HOUT := (rPre .x12 (by decide)).trans h12
  have hv : hashArgumentsValid t1 = true :=
    hashArgumentsValid_of t1 0x1730#64 ADDR_HOUT 1 x10_1 x11_1 x12_1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t1 = ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 3 0 lf ans := by
    unfold ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 wireRep
    apply hashInput_eq_mkQuery t1 0x1730#64 1 (by decide) _ x10_1 x11_1 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hm0 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 0#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]
      simp only [Addr.eval, E.eval, BinOp.eval, h10, h23, BitVec.add_zero] at hm0 ⊢
      rw [show (5936#64 : Word) + BitVec.ofNat 64 (8 * 0) = 5936#64 from rfl, hm0]
      have hhdr := HtVer.hdr_rep 3 lf (by decide) (by omega)
      rw [← hhdr]
      have hlo : (14592#64 : Word) = ((BitVec.ofNat 64 3 <<< 4) ||| 9#64) <<< 8 := by decide
      rw [hlo]; rfl
    · rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
      · exact hm8
      · intro kv hkv; simp only [kgDblPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h10] <;> decide
    · have hm2 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 16#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, h12, ADDR_HOUT, BitVec.add_zero] at hm2 ⊢; exact hm2.trans hwo.1
    · have hm3 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 24#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, h12, ADDR_HOUT] at hm3 ⊢; exact hm3.trans hwo.2.1
    · have hm4 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 32#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, h12, ADDR_HOUT] at hm4 ⊢; exact hm4.trans hwo.2.2.1
    · have hm5 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 40#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, h12, ADDR_HOUT] at hm5 ⊢; exact hm5.trans hwo.2.2.2
    · have hm6 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 48#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10] at hm6 ⊢; exact hm6
    · have hm7 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 56#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10] at hm7 ⊢; exact hm7
  have hfin : ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM 3 0 lf ans =
      (hQuery (ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2 3 0 lf ans)).map (leafNodeOf 3) := by
    unfold ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM
    rw [show DBL 3 = true from rfl, cond_true]; rfl
  rw [hfin]
  have hRun := ((SafeSimRun.steps_then sPre (SafeSimRun.of_hash hf x5_1 hv ⟨Or.inl (by rw [x10_1, x11_1]; decide), Or.inl (by rw [x12_1]; decide)⟩ hq)).map (leafNodeOf 3)).then_steps_var (M := 30) (Q := fun t nd c =>
      t.pc = KTR 51 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf 3 nd ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s t ∧
      MemEqOutside [(0x1040, 0x1060), (0x1730, 0x1770)] s t ∧ Cost c 50 1) (by
    rintro u nd c ⟨a2, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, rfl⟩ -
    have hwo2 := writeHash_getMem_words t1 a2; rw [x12_1] at hwo2
    have mWH : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 a2) := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      apply writeHash_getMem_ne <;> rw [x12_1] <;> rintro rfl <;> revert ha <;> decide
    have sSav := symRun_safe_sound kgDblSavSym (CodeAt.sub codeAt_KG_dbl 16 1 (by decide +kernel)) (writeHash t1 a2) (by rw [writeHash_pc, ht1, Result.toState_pc]; simp only [kgDblPreSym.res, E.eval]; decide) trivial
    set t2 := kgDblSavSym.res.toState (writeHash t1 a2)
    have rSav : RegsPreserved [.x28] (writeHash t1 a2) t2 := SymState.regsPreserved rfl _ _
    have mSav : ∀ a, t2.getMem a = (writeHash t1 a2).getMem a := SymState.memEq_of_nil rfl _ _
    have x28_2 : t2.getReg .x28 = s.getReg .x1 := by
      change (writeHash t1 a2).getReg .x1 = s.getReg .x1
      rw [writeHash_getReg, rPre .x1 (by decide)]
    have hcallH : CallAt keygenImage (KG_PC_dbl + 68#64) KG_PC_hout_nodem :=
      ⟨0x1c9000ef#32, _, CodeAt.sub codeAt_KG_dbl 17 1 (by decide +kernel), rfl, by decide⟩
    obtain ⟨t3, sCH, pCH, raH, rCH, mCH⟩ := call_step_safe hcallH t2 rfl
    obtain ⟨t4, sHN, pHN, v0, v1, v2, rHN, mHN⟩ := houtNodeM_spec_safe codeAt_KG_hout_nodem t3 pCH a2
      ((mCH _).trans ((mSav _).trans hwo2.1)) ((mCH _).trans ((mSav _).trans hwo2.2.1)) ((mCH _).trans ((mSav _).trans hwo2.2.2.1))
    have sShf := symRun_safe_sound kgDblShfSym (CodeAt.sub codeAt_KG_dbl 18 5 (by decide +kernel)) t4 (by rw [pHN, raH]; decide) trivial
    set t5 := kgDblShfSym.res.toState t4
    have rShf : RegsPreserved [.x6, .x11] t4 t5 := SymState.regsPreserved rfl t4 _
    have mShf : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
    have hfRet : fetch keygenImage t5 = some (.base (.JALR .x0 .x28 0#12)) := by
      rw [CodeAt.fetch_at codeAt_KG_dbl 23 0x000e0067#32 rfl t5 rfl]; rfl
    have hsRet : ordinaryStep t5 (.base (.JALR .x0 .x28 0#12)) = some (t5.setPC (t5.getReg .x28 &&& ~~~1#64)) := by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
    have sRet : SafeSteps keygenImage t5 1 1 (t5.setPC (t5.getReg .x28 &&& ~~~1#64)) :=
      SafeSteps.step hfRet hsRet trivial (SafeSteps.refl _)
    set t6 := t5.setPC (t5.getReg .x28 &&& ~~~1#64)
    have x28_5 : t5.getReg .x28 = s.getReg .x1 :=
      (rShf .x28 (by decide)).trans ((rHN .x28 (by decide)).trans ((rCH .x28 (by decide)).trans x28_2))
    have rRet : ∀ r, t6.getReg r = t5.getReg r := fun r => MachineState.getReg_setPC
    have mRet : ∀ a, t6.getMem a = t5.getMem a := fun a => MachineState.getMem_setPC
    have hlw := HtVer.leaf_words (l := 3) rfl a2
    refine ⟨_, _, t6, by simp only [kgDblSavSym.res, kgDblShfSym.res]; omega,
      (((sSav.trans sCH).trans sHN).trans sShf).trans sRet,
      by show t5.getReg .x28 &&& ~~~1#64 = KTR 51; rw [x28_5]; exact hra,
      ⟨?_, ?_, ?_⟩, inLeaf_leafNodeOf 3 a2, ?_, ?_, ?_⟩
    · rw [rRet, rShf .x10 (by decide), v0, hlw.1]
    · rw [rRet]; simp only [t5, Result.toState, SymState.toState_getReg, kgDblShfSym.res, RegFile.get, E.eval, BinOp.eval, v1, hlw.2.1]; rfl
    · rw [rRet, rShf .x12 (by decide), v2, hlw.2.2, merkle_hiBit_zero (inMerkle_merkleNodeOf a2)]
    · intro r hr
      rw [rRet, rShf r (by revert hr; cases r <;> decide), rHN r (by revert hr; cases r <;> decide), rCH r (by revert hr; cases r <;> decide), rSav r (by revert hr; cases r <;> decide), writeHash_getReg, rPre r (by revert hr; cases r <;> decide)]
    · intro a ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      rw [mRet, mShf, mHN, mCH, mSav, mWH a (by simp only [List.forall_mem_singleton]; exact ha.1), mPre a (by simp only [List.forall_mem_singleton]; exact ha.2)]
    · simp only [Cost, ExecCost.add, kgDblPreSym.res, kgDblSavSym.res, kgDblShfSym.res, ShrincsGolfCandidate.S2769.Scheme.Fold.wireLeaf2, wireRep, mkQuery_blocks, ORACLE_QUERY_RISCV_CYCLES]
      constructor <;> omega)
  exact hRun.conseq (by simp only [kgDblPreSym.res]; decide) (fun _ _ _ h _ => h)

private theorem kg_htLeaf_inlined (s : MachineState) (F lf : Nat) (cs : List Nat) (hlf : lf < 412)
    (hF8 : F % 8 = 0) (hFlo : 0xfe0010 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (hpc : s.pc = KTR 12) (hcs : CoefAt s KG_COEF_A cs) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hgp : s.getReg .x3 = 0x1000#64) (h23 : s.getReg .x23 = BitVec.ofNat 64 lf)
    (h25 : s.getReg .x25 = KG_COEF_A) (h26 : s.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + 1)) :
    SafeSimRun keygenImage s (htLeafM 3 0 lf cs []) 55600 (fun t r c =>
      t.pc = KTR 51 ∧ RegsPreserved kgLfClob s t ∧ t.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + 23) ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 16, F)] s t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf 3 r.1 ∧ Cost c 70900 (22 * 42 + 2)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sInit := symRun_safe_sound kgLfInitSym (CodeAt.sub codeAt_KG_ht_tree 12 7 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, kgLfInitSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide)
  set t4 := kgLfInitSym.res.toState s with ht4
  have rInit : RegsPreserved [.x5, .x21, .x24, .x27] s t4 := SymState.regsPreserved rfl s _
  have mInit : MemEqOutside [(0x1740, 0x1750)] s t4 := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    simp only [List.forall_mem_singleton] at ha
    simp only [kgLfInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, hgp] <;> rintro rfl <;> revert ha <;> decide
  have hz0 : t4.getMem 0x1740#64 = 0#64 := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x3), 1856#64⟩) (ws := kgLfInitSym.res.st.mem) rfl s (by simp)
    rw [ht4, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, hgp] at h; exact h
  have hz8 : t4.getMem 0x1748#64 = 0#64 := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x3), 1864#64⟩) (ws := kgLfInitSym.res.st.mem) rfl s (by simp)
    rw [ht4, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, hgp] at h; exact h
  have r21_init : t4.getReg .x21 = 12288#64 ||| (BitVec.ofNat 64 lf <<< 16) := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgLfInitSym.res, RegFile.get, E.eval, BinOp.eval, h23]; rfl
  have I0 : KgLeafInv F lf s 0 [] t4 := ⟨rfl, (rInit .x2 (by decide)).trans hsp, (rInit .x3 (by decide)).trans hgp, r21_init,
    (rInit .x23 (by decide)).trans h23, (rInit .x25 (by decide)).trans h25, (rInit .x26 (by decide)).trans h26,
    rfl, rfl, fun r hr => rInit r (by revert hr; cases r <;> decide),
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      exact mInit a (by simp only [List.forall_mem_singleton]; omega),
    rfl, fun _ h => absurd h (by omega), fun _ => ⟨hz0, hz8⟩, fun h => absurd h (by omega)⟩
  have step := kg_leaf_step F lf cs s hlf hF8 hFlo hFhi hcs
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM 3 0 lf c 0 42 (S2769.startOf cs lf c)
    let fin ← htChainM 3 0 lf c 42 0 mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM 3 0 lf c es 0 42 (S2769.startOf cs lf c)
    let fin ← foldChainM 3 0 lf c es 42 0 mid
    pure (fin, mid)
  have e1 : ∀ c < 19, f1 c = S2769.Machine.TreeT.oneChainM 3 0 lf cs [] [] c := fun c hc => by simp only [f1, S2769.Machine.TreeT.oneChainM, S2769.Machine.TreeT.runM, foldA, htL, htW, List.getD_nil, Nat.sub_zero, if_pos hc]
  have e2 : ∀ es c, 19 ≤ c → f2 es c = S2769.Machine.TreeT.oneChainM 3 0 lf cs [] es c := fun es c hc => by simp only [f2, S2769.Machine.TreeT.oneChainM, S2769.Machine.TreeT.runM, foldA, htL, htW, List.getD_nil, Nat.sub_zero, if_neg (Nat.not_lt.2 hc)]
  have loop1 := seqM_run_safe (image := keygenImage) (f := f1) (I := KgLeafInv F lf s) (n := 19) (m := 1440 + 33 + 42 * (19 + 3)) (K := 2050 + 33 + 42 * (21 + 3)) (B := 42)
    (fun i xs t hi I => by rw [e1 i hi]; simpa [show i ≠ 19 by omega] using step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) 19 0 [] t4 (by omega) I0
  have e : htLeafM 3 0 lf cs [] = seqM f1 19 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 19 >>= fun ys =>
      hQuery (wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans =>
      ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure (nd, (xs ++ ys).map Prod.snd) := by
    unfold htLeafM; simp only [foldA, htL, htW, List.getD_nil, Nat.sub_zero]; rfl
  rw [e]
  refine SafeSimRun.steps_run (m := 19 * (1440 + 33 + 42 * (19 + 3)) + ((1440 + 221 + 120 + 42 * (23 + 3) + 2 * (1440 + 45 + 42 * (23 + 3))) + 100)) sInit ?_ (by simp only [kgLfInitSym.res]; decide)
  refine SafeSimRun.bind_flat loop1 ?_
  rintro t5 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take 19 = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < 22 → KgLeafInv F lf s i xs t ∧ 19 ≤ i ∧ (xs.map Prod.fst).take 19 = ws.map Prod.fst → S2769.Machine.TreeT.Rt 3 i r a b →
      SafeSimRun keygenImage t (f2 (ws.map Prod.fst) i) (1440 + r + (if i = 19 then 120 else 0) + 42 * (a + 3)) (fun u y c =>
        (KgLeafInv F lf s (i + 1) (xs ++ [y]) u ∧ 19 ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take 19 = ws.map Prod.fst) ∧ Cost c (2050 + r + (if i = 19 then 120 else 0) + 42 * (b + 3)) 42) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm.trans (List.map_take ..).symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := seqM_run_first_safe (image := keygenImage) (f := f2 (ws.map Prod.fst)) (n := 22)
    (I := fun i xs t => 19 < i ∧ KgLeafInv F lf s i xs t ∧ 19 ≤ i ∧ (xs.map Prod.fst).take 19 = ws.map Prod.fst)
    (m := 1440 + 45 + 42 * (23 + 3)) (K := 2050 + 45 + 42 * (25 + 3)) (B := 42) (m0 := 1440 + 221 + 120 + 42 * (23 + 3)) (K0 := 2050 + 221 + 120 + 42 * (25 + 3))
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨by simp only [foldA, htL]; omega, rfl, rfl, rfl⟩))).conseq (by split_ifs <;> omega) (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, cost_mono hc (by split_ifs <;> omega) le_rfl⟩)) 2 19 ws t5 (by decide)
    ((step2 19 ws t5 (by decide) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine SafeSimRun.bind_flat loop2 ?_
  rintro t6 ys c2 ⟨⟨-, I2, -, -⟩, hc2⟩ _
  -- tail: 40..51 -> KTR 52
  have sD := symRun_safe_sound kgLfDSym (CodeAt.sub codeAt_KG_ht_tree 39 1 (by decide +kernel)) t6 (by rw [I2.pc]; decide) trivial
  set t7 := kgLfDSym.res.toState t6
  have rD : RegsPreserved [.x10] t6 t7 := SymState.regsPreserved rfl t6 _
  have mD : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
  have hcallB : CallAt keygenImage (KTR 40) KG_PC_fold_buf := ⟨0x815ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 40 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t8, sCB, pCB, raB, rCB, mCB⟩ := call_step_safe hcallB t7 rfl
  obtain ⟨t9, sFB, x10_9, x24_9, pFB, rFB, mFB⟩ := foldBuf_KG_safe t8 22 pCB (by decide) (by decide) (rCB .x10 (by decide))
  have r9 : RegsPreserved [.x1, .x5, .x6, .x10, .x24] t6 t9 :=
    (rD.trans rCB (c := [.x1, .x5, .x6, .x10, .x24]) (by decide) (by decide)).trans rFB (fun _ h => h) (by decide)
  have m9 : ∀ a, t9.getMem a = t6.getMem a := fun a => (mFB a).trans ((mCB a).trans (mD a))
  have hhm : hiMaskOf (ys.map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (by rw [List.length_map]; have := I2.len; rw [List.length_append, I1.len] at this; exact Nat.pow_le_pow_right (by decide) (by omega))
  have h24_9 : t9.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (ys.map Prod.fst)) := by
    rw [x24_9, rCB .x24 (by decide), rD .x24 (by decide), I2.hi, List.map_append, S2769.Machine.TreeT.hiMaskOf_append, List.length_map, I1.len]
    have hlt := hiMaskOf_lt_pow (ws.map Prod.fst)
    rw [List.length_map, I1.len] at hlt
    have hall := hiMaskOf_lt_pow ((ws ++ ys).map Prod.fst)
    rw [List.length_map, I2.len] at hall
    rw [List.map_append, S2769.Machine.TreeT.hiMaskOf_append, List.length_map, I1.len] at hall
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hall.trans (by decide)),
        Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 19),
        Nat.div_eq_of_lt hlt, Nat.zero_add]
  have x10_9' : t9.getReg .x10 = 0x1730#64 := x10_9
  have x3_9 : t9.getReg .x3 = 0x1000#64 := (r9 .x3 (by decide)).trans I2.r3
  have x21_9 : t9.getReg .x21 = 12288#64 ||| (BitVec.ofNat 64 lf <<< 16) := (r9 .x21 (by decide)).trans I2.r21
  have sE := symRun_safe_sound kgLfESym (CodeAt.sub codeAt_KG_ht_tree 41 8 (by decide +kernel)) t9 (by rw [pFB, raB]; decide) (by
    simp only [Result.obligsSafe, kgLfESym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x10_9']; decide)
  set t10 := kgLfESym.res.toState t9 with ht10
  have rE : RegsPreserved [.x5, .x6, .x7, .x11, .x12] t9 t10 := SymState.regsPreserved rfl t9 _
  have hf : fetch keygenImage t10 = some (.base .ECALL) := (CodeAt.fetch_at codeAt_KG_ht_tree 49 0x00000073#32 rfl t10 rfl).trans decode_ecall
  have x5_10 : t10.getReg .x5 = 0#64 := rfl
  have x10_10 : t10.getReg .x10 = 0x1730#64 := (rE .x10 (by decide)).trans x10_9'
  have x11_10 : t10.getReg .x11 = 64#64 := rfl
  have x12_10 : t10.getReg .x12 = ADDR_HOUT := by
    simp only [ht10, Result.toState, SymState.toState_getReg, kgLfESym.res, RegFile.get, E.eval, BinOp.eval, x3_9]; decide
  have hv : hashArgumentsValid t10 = true := hashArgumentsValid_of t10 0x1730#64 ADDR_HOUT 1 x10_10 x11_10 x12_10 (by decide) (by decide) (by decide) (by decide) (by decide)
  have mE : MemEqOutside [(0x1730, 0x1740)] t9 t10 := by
    refine SymState.memEqOutside t9 _ fun kv hkv a ha => ?_
    simp only [List.forall_mem_singleton] at ha
    simp only [kgLfESym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10_9'] <;> rintro rfl <;> revert ha <;> decide
  have g0 : t10.getMem 0x1730#64 = packHdr0 0 KIND_WOTS_LEAF 3 lf 0 0 (hiMaskOf (ys.map Prod.fst)) := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 0#64⟩) (ws := kgLfESym.res.st.mem) rfl t9 (by simp)
    rw [ht10, Result.toState, SymState.toState_getMem]
    simp only [Addr.eval, E.eval, BinOp.eval, x10_9', x21_9, h24_9, BitVec.add_zero] at h
    rw [h, ← packHdr0_wotsLeaf 3 lf (hiMaskOf (ys.map Prod.fst)) (by decide) (by omega) hhm]
    rw [show (40#64 : Word).toNat % 64 = 40 from rfl]
    change (((12288#64 ||| BitVec.ofNat 64 lf <<< 16) ||| 256#64) ||| BitVec.ofNat 64 (hiMaskOf (ys.map Prod.fst)) <<< 40) = _
    rw [BitVec.or_comm (12288#64 ||| BitVec.ofNat 64 lf <<< 16) 256#64, ← BitVec.or_assoc,
        show (256#64 ||| 12288#64 : Word) = 256#64 ||| (BitVec.ofNat 64 3 <<< 12) by decide]
  have g8 : t10.getMem 0x1738#64 = 0#64 := by
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 8#64⟩) (ws := kgLfESym.res.st.mem) rfl t9 (by simp)
    rw [ht10, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, x10_9'] at h; exact h
  have hq : hashInput t10 = wireFoldLeaf 3 0 lf (ys.map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery t10 0x1730#64 1 (by decide) _ x10_10 x11_10 (by decide) (by decide)
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1; exact g8
    simp only [hj0, hj1, if_false]
    rw [mE _ (by simp only [List.forall_mem_singleton]; rw [add_nat (by show (0x1730#64 : Word).toNat + 8 * j < 2 ^ 64; simp; omega)]; show (0x1730#64 : Word).toNat + 8 * j < 0x1730 ∨ 0x1740 ≤ (0x1730#64 : Word).toNat + 8 * j; simp; omega), m9]
    unfold nodesPayloadWord
    have hge : (ys.map Prod.fst)[(j - 2) / 2]? = some ((ws ++ ys).getD (19 + (j - 2) / 2) 0).1 := by
      have hyl : ys.length = 3 := by have := I2.len; rw [List.length_append, I1.len] at this; omega
      rw [List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [I1.len]; omega), I1.len, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]; dsimp only
    have e := I2.ends (19 + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show (0x1730#64 + BitVec.ofNat 64 (8 * j) : Word) = BitVec.ofNat 64 (0x1610 + 16 * (19 + (j - 2) / 2)) by
        rw [show (0x1730#64 : Word) = BitVec.ofNat 64 0x1730 from rfl, bv_ofNat_add]; congr 1; omega]; exact e.1
    · rw [show (0x1730#64 + BitVec.ofNat 64 (8 * j) : Word) = BitVec.ofNat 64 (0x1618 + 16 * (19 + (j - 2) / 2)) by
        rw [show (0x1730#64 : Word) = BitVec.ofNat 64 0x1730 from rfl, bv_ofNat_add]; congr 1; omega]; exact e.2
  have sTailPre := ((sD.trans sCB).trans sFB).trans sE
  have hHash1 := SafeSimRun.steps_then sTailPre (SafeSimRun.of_hash hf x5_10 hv ⟨Or.inl (by rw [x10_10, x11_10]; decide), Or.inl (by rw [x12_10]; decide)⟩ hq)
  refine (SafeSimRun.bind_flat hHash1 (m₂ := 51) fun u ans c3 hu _ => ?_).conseq (by simp only [kgLfDSym.res, kgLfESym.res]; decide) (fun _ _ _ h _ => h)
  rcases hu with ⟨c3', ⟨rfl, rfl⟩, -, rfl⟩
  have hwo := writeHash_getMem_words t10 ans; rw [x12_10] at hwo
  have mWH : MemEqOutside [(0x1040, 0x1060)] t10 (writeHash t10 ans) := fun a ha => by
    simp only [List.forall_mem_singleton] at ha
    apply writeHash_getMem_ne <;> rw [x12_10] <;> rintro rfl <;> revert ha <;> decide
  have hcallH : CallAt keygenImage (KTR 50) KG_PC_dbl := ⟨0xa78ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 50 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t11, sCH, pCH, raH, rCH, mCH⟩ := call_step_safe hcallH (writeHash t10 ans) (by rw [writeHash_pc]; exact show KTR 49 + 4#64 = KTR 50 by decide)
  have x5_11 : t11.getReg .x5 = 0#64 := (rCH .x5 (by decide)).trans ((writeHash_getReg t10 ans .x5).trans x5_10)
  have x10_11 : t11.getReg .x10 = 0x1730#64 := (rCH .x10 (by decide)).trans ((writeHash_getReg t10 ans .x10).trans x10_10)
  have x11_11 : t11.getReg .x11 = 64#64 := (rCH .x11 (by decide)).trans ((writeHash_getReg t10 ans .x11).trans x11_10)
  have x12_11 : t11.getReg .x12 = ADDR_HOUT := (rCH .x12 (by decide)).trans ((writeHash_getReg t10 ans .x12).trans x12_10)
  have x23_11 : t11.getReg .x23 = BitVec.ofNat 64 lf := (rCH .x23 (by decide)).trans ((writeHash_getReg t10 ans .x23).trans ((rE .x23 (by decide)).trans ((r9 .x23 (by decide)).trans I2.r23)))
  have hm8_11 : t11.getMem 0x1738#64 = 0#64 := (mCH _).trans ((mWH 0x1738#64 (by simp only [List.forall_mem_singleton]; decide)).trans g8)
  have hDbl := SafeSimRun.steps_then sCH (kg_dbl_safe hlf pCH (raH.trans (by decide)) x5_11 x10_11 x11_11 x12_11 x23_11 hm8_11
    ⟨(mCH _).trans hwo.1, (mCH _).trans hwo.2.1, (mCH _).trans hwo.2.2.1, (mCH _).trans hwo.2.2.2⟩)
  have hDblMap := hDbl.map (fun nd => (nd, (ws ++ ys).map Prod.snd))
  rw [map_eq_bind_pure_comp] at hDblMap
  refine hDblMap.conseq (by decide) ?_
  rintro t12 r c4 ⟨nd, ⟨c4', ⟨h12_pc, h12_nr, h12_lt, rDbl, mDbl, hc4⟩, _, rfl⟩, rfl⟩ _
  have r12 : RegsPreserved kgLfClob t6 t12 :=
    ((((r9.trans rE (by decide) (by decide)).trans (writeHash_regsPreserved [] t10 ans) (fun _ h => h) (by decide)).trans rCH (fun _ h => h) (by decide)).trans rDbl (fun _ h => h) (by decide))
  have m12 : MemEqOutside [(0x1040, 0x1060), (0x1730, 0x1770)] t6 t12 := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mDbl a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ha),
      mCH, mWH a (by simp only [List.forall_mem_singleton]; exact ha.1),
      mE a (by simp only [List.forall_mem_singleton]; omega), m9]
  have r26_12 : t12.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + 23) :=
    (rDbl .x26 (by decide)).trans ((rCH .x26 (by decide)).trans ((writeHash_getReg t10 ans .x26).trans ((rE .x26 (by decide)).trans ((r9 .x26 (by decide)).trans I2.r26))))
  refine ⟨h12_pc, I2.keep.trans r12 (fun _ h => h) (fun _ h => h), r26_12, ?_, h12_nr, h12_lt, ?_⟩
  · intro a ha
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    exact (m12 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨by omega, by omega⟩)).trans
      (I2.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ha))
  · have hc34 : Cost (((ExecCost.mk (kgLfDSym.res.steps + 1 + 7 + kgLfESym.res.steps) (kgLfDSym.res.cycles + 1 + 7 + kgLfESym.res.cycles) 0 0).add
        ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wireFoldLeaf 3 0 lf (ys.map Prod.fst)).blocks, (wireFoldLeaf 3 0 lf (ys.map Prod.fst)).blocks, 1⟩).add
        ((ExecCost.mk 1 1 0 0).add c4')) 150 2 := by
      have hbl1 : (wireFoldLeaf 3 0 lf (ys.map Prod.fst)).blocks = 1 := by
        unfold wireFoldLeaf wireCircuit; exact mkQuery_blocks 1 (by decide) _
      obtain ⟨hc4a, hc4b⟩ := hc4
      simp only [Cost, ExecCost.add, kgLfDSym.res, kgLfESym.res, hbl1, ORACLE_QUERY_RISCV_CYCLES] at hc4a hc4b ⊢
      constructor <;> omega
    exact cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add hc2 hc34))) (by simp only [kgLfInitSym.res]; decide) (by omega)

/-! ### 4. `KG_ht_tree` loop (35 PRF-12 groups) & tail-call to `KG_ms_search` -/

private structure KgTreeInv (F : Nat) (s : MachineState) (i : Nat) (xs : List (Node × List Node)) (t : MachineState) : Prop where
  r2 : t.getReg .x2 = BitVec.ofNat 64 F
  r3 : t.getReg .x3 = 0x1000#64
  r22 : t.getReg .x22 = ADDR_L3_HEAP
  r23 : t.getReg .x23 = BitVec.ofNat 64 i
  r25 : t.getReg .x25 = KG_COEF_A
  mem : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x4200, 0x4528), (0x50040, 0x58000), (F - 32, F + 16)] s t
  w16 : ∀ a, 0x50040 ≤ a → a < 0x58000 → a % 32 = 16 → t.getMem (BitVec.ofNat 64 a) = 0#64
  ra : t.getMem (BitVec.ofNat 64 F) = s.getReg .x1
  len : xs.length = i
  lt : ∀ x ∈ xs, InLeaf 3 x.1
  nodes : ∀ j < i, NodeAt t (BitVec.ofNat 64 (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 j)) (xs.getD j (0, [])).1

private theorem kg_leaf1_step (F : Nat) (s : MachineState) (co : List Nat) (hF8 : F % 8 = 0) (hFlo : 0xfe0010 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (i : Nat) (xs : List (Node × List Node)) (t : MachineState) (hi : i < 412) (I : KgTreeInv F s i xs t)
    (hpc : t.pc = KTR 12) (h26 : t.getReg .x26 = BitVec.ofNat 64 ((i % 12) * 22 + 1)) (hco : CoefAt t KG_COEF_A co) :
    SafeSimRun keygenImage t (htLeafM 3 0 i co []) 55620 (fun u a c =>
      u.pc = (if i + 1 < 412 then KTR 6 else KTR 62) ∧ u.getReg .x26 = BitVec.ofNat 64 ((i % 12) * 22 + 23) ∧
      KgTreeInv F s (i + 1) (xs ++ [a]) u ∧ CoefAt u KG_COEF_A co ∧ Cost c 70920 (22 * 42 + 2)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have runL := kg_htLeaf_inlined t F i co hi hF8 (by omega) hFhi hpc hco I.r2 I.r3 I.r23 I.r25 h26
  refine runL.then_steps_var (M := 16) (by
    rintro t2 a c ⟨p2, rL, r26_2, mL, vL, ltL, hcL⟩ -
    have r22_2 : t2.getReg .x22 = ADDR_L3_HEAP := (rL .x22 (by decide)).trans I.r22
    have r23_2 : t2.getReg .x23 = BitVec.ofNat 64 i := (rL .x23 (by decide)).trans I.r23
    have r25_2 : t2.getReg .x25 = KG_COEF_A := (rL .x25 (by decide)).trans I.r25
    -- Slot computation: 52..54 (+ 55 if 312 ≤ i) -> KTR 56 with x5 = leafSlot 3 i
    have sLt := symRun_safe_sound kgTrSlotLtSym (CodeAt.sub codeAt_KG_ht_tree 51 3 (by decide +kernel)) t2 p2 trivial
    set t3 := kgTrSlotLtSym.res.toState t2 with ht3
    have rLt : RegsPreserved [.x5, .x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mLt : ∀ b, t3.getMem b = t2.getMem b := SymState.memEq_of_nil rfl t2 _
    have hslot_formula := leafSlot3_eq i hi
    obtain ⟨t4, ks, hks, sSlot, p4, x5_4, rSlot, mSlot⟩ :
        ∃ t4 ks, ks ≤ 4 ∧ SafeSteps keygenImage t2 ks ks t4 ∧ t4.pc = KTR 55 ∧
          t4.getReg .x5 = BitVec.ofNat 64 (S2769.Machine.TreeT.leafSlot 3 i) ∧ RegsPreserved [.x5, .x6] t2 t4 ∧ ∀ b, t4.getMem b = t2.getMem b := by
      by_cases h312 : i < 312
      · refine ⟨t3, 3, by decide, sLt, ?_, ?_, rLt, mLt⟩
        · simp only [ht3, Result.toState, SymState.toState_pc, kgTrSlotLtSym.res, E.eval, BinOp.eval, CmpOp.eval, r23_2]
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (312#64 : Word).toNat = 312 from rfl, if_pos (decide_eq_true h312)]; decide
        · simp only [ht3, Result.toState, SymState.toState_getReg, kgTrSlotLtSym.res, RegFile.get, E.eval, BinOp.eval, r23_2]
          rw [hslot_formula, if_pos h312, show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_add]
      · have p3 : t3.pc = KTR 54 := by
          simp only [ht3, Result.toState, SymState.toState_pc, kgTrSlotLtSym.res, E.eval, BinOp.eval, CmpOp.eval, r23_2]
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (312#64 : Word).toNat = 312 from rfl, if_neg (by rw [decide_eq_true_eq]; exact h312)]; decide
        have sGe := symRun_safe_sound kgTrSlotGeSym (CodeAt.sub codeAt_KG_ht_tree 54 1 (by decide +kernel)) t3 p3 trivial
        set t4 := kgTrSlotGeSym.res.toState t3 with ht4
        have rGe : RegsPreserved [.x5] t3 t4 := SymState.regsPreserved rfl t3 _
        have mGe : ∀ b, t4.getMem b = t3.getMem b := SymState.memEq_of_nil rfl t3 _
        refine ⟨t4, 4, le_rfl, sLt.trans sGe, rfl, ?_, rLt.trans rGe (fun _ h => h) (by decide), fun b => (mGe b).trans (mLt b)⟩
        simp only [ht4, Result.toState, SymState.toState_getReg, kgTrSlotGeSym.res, RegFile.get, E.eval, BinOp.eval, rLt .x23 (by decide), r23_2]
        rw [hslot_formula, if_neg h312, show (100#64 : Word) = BitVec.ofNat 64 100 from rfl, bv_ofNat_add]
    have r22_4 : t4.getReg .x22 = ADDR_L3_HEAP := (rSlot .x22 (by decide)).trans r22_2
    have r23_4 : t4.getReg .x23 = BitVec.ofNat 64 i := (rSlot .x23 (by decide)).trans r23_2
    have x10_4 : t4.getReg .x10 = nodeLo0 a.1 := (rSlot .x10 (by decide)).trans vL.1
    have x11_4 : t4.getReg .x11 = nodeLo1 a.1 := (rSlot .x11 (by decide)).trans vL.2.1
    have hb := S2769.Machine.TreeT.leafSlot_bd (l := 3) (i := i) (by decide) (by simp only [htN]; exact hi)
    have hslot_lt : 2 ≤ S2769.Machine.TreeT.leafSlot 3 i ∧ S2769.Machine.TreeT.leafSlot 3 i < 1024 := ⟨hb.1, by simp only [htHeight] at hb; omega⟩
    have hslot_eq : ADDR_L3_HEAP + (BitVec.ofNat 64 (S2769.Machine.TreeT.leafSlot 3 i) <<< ((5#64 : Word).toNat % 64)) =
        BitVec.ofNat 64 (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i) := by
      rw [show (5#64 : Word).toNat % 64 = 5 from rfl,
          bv_shl_ofNat_eq (S2769.Machine.TreeT.leafSlot 3 i) 5 (by decide) (by omega), show 2 ^ 5 = 32 from rfl, Nat.mul_comm,
          show (ADDR_L3_HEAP : Word) = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add]
    have sSt := symRun_safe_sound kgTrStSym (CodeAt.sub codeAt_KG_ht_tree 55 7 (by decide +kernel)) t4 p4 (by
      simp only [Result.obligsSafe, kgTrStSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, r22_4, x5_4, hslot_eq]
      constructor <;> (apply safeAccessValid_of_nat; ((try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega); ((try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (left; unfold VM_LO; (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
    set t6 := kgTrStSym.res.toState t4 with ht6
    have rSt : RegsPreserved [.x5, .x23] t4 t6 := SymState.regsPreserved rfl t4 _
    have p6 : t6.pc = if i + 1 < 412 then KTR 6 else KTR 62 := by
      simp only [ht6, Result.toState, SymState.toState_pc, kgTrStSym.res, E.eval, BinOp.eval, CmpOp.eval, r23_4]
      rw [show BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) from bv_ofNat_add i 1, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (412#64 : Word).toNat = 412 from rfl]
      by_cases h412 : i + 1 < 412 <;> simp [h412] <;> decide
    have r23_6 : t6.getReg .x23 = BitVec.ofNat 64 (i + 1) := by
      simp only [ht6, Result.toState, SymState.toState_getReg, kgTrStSym.res, RegFile.get, E.eval, BinOp.eval, r23_4]; exact bv_ofNat_add i 1
    have mSt : MemEqOutside [(0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i, 0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i + 16)] t4 t6 := by
      refine SymState.memEqOutside t4 _ fun kv hkv b hb' => ?_
      simp only [List.forall_mem_singleton] at hb'
      simp only [kgTrStSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, r22_4, x5_4, hslot_eq] <;> rintro rfl <;>
        ((try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)] at hb'); rw [bv_ofNat_toNat_of_lt (by omega)] at hb'; omega)
    have M6 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i, 0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i + 16), (F - 16, F)] t t6 := fun b hb' => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
      rw [mSt b (by simp only [List.forall_mem_singleton]; exact hb'.2.2.2.1), mSlot,
          mL b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, hb'.2.2.2.2⟩)]
    have w16_6 : ∀ a, 0x50040 ≤ a → a < 0x58000 → a % 32 = 16 → t6.getMem (BitVec.ofNat 64 a) = 0#64 := fun a ha1 ha2 ham => by
      rw [M6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact I.w16 a ha1 ha2 ham
    have nd6 : NodeAt t6 (BitVec.ofNat 64 (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i)) a.1 := by
      have h0 : t6.getMem (BitVec.ofNat 64 (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i)) = nodeLo0 a.1 := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x22) (.bin .sll (.reg .x5) (.c 5#64))), 0#64⟩) (ws := kgTrStSym.res.st.mem) rfl t4 (by simp)
        rw [ht6, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, r22_4, x5_4, hslot_eq, BitVec.add_zero] at h; exact h.trans x10_4
      have h8 : t6.getMem (BitVec.ofNat 64 (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i) + 8#64) = nodeLo1 a.1 := by
        have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.bin .add (.reg .x22) (.bin .sll (.reg .x5) (.c 5#64))), 8#64⟩) (ws := kgTrStSym.res.st.mem) rfl t4 (by simp)
        rw [ht6, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, BinOp.eval, r22_4, x5_4, hslot_eq] at h; exact h.trans x11_4
      have h16 : t6.getMem (BitVec.ofNat 64 (0x50000 + 32 * S2769.Machine.TreeT.leafSlot 3 i) + 16#64) = BitVec.ofNat 64 (nodeHiBit a.1) := by
        rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, w16_6 _ (by omega) (by omega) (by omega),
            merkle_hiBit_zero ltL.inMerkle]
      exact ⟨h0, h8, h16⟩
    refine ⟨ks + 7, ks + 7, t6, by omega, sSlot.trans sSt, p6, (rSt .x26 (by decide)).trans ((rSlot .x26 (by decide)).trans r26_2), ⟨
      (rSt .x2 (by decide)).trans ((rSlot .x2 (by decide)).trans ((rL .x2 (by decide)).trans I.r2)),
      (rSt .x3 (by decide)).trans ((rSlot .x3 (by decide)).trans ((rL .x3 (by decide)).trans I.r3)),
      (rSt .x22 (by decide)).trans r22_4, r23_6, (rSt .x25 (by decide)).trans ((rSlot .x25 (by decide)).trans r25_2),
      fun b hb' => by
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
        exact (M6 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hb'.1, hb'.2.1, hb'.2.2.1, by omega, by omega⟩)).trans (I.mem b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact hb')),
      w16_6,
      (M6 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans I.ra,
      by simp [I.len], fun x hx => by rcases List.mem_append.mp hx with h | h; exact I.lt x h; rw [List.mem_singleton.mp h]; exact ltL,
      fun j hj => ?_⟩, ?_, cost_mono (cost_add hcL (cost_steps (ks + 7) (ks + 7))) (by omega) (by omega)⟩
    · rw [getD_snoc _ _ _ _ (by simp [I.len]; omega), I.len]
      split_ifs with h
      · have hhn : htN 3 = 412 := by decide
        have hht : htHeight 3 = 9 := by decide
        have hne := S2769.Machine.TreeT.leafSlot_inj (l := 3) (i := j) (j := i) (by decide) (by rw [hhn]; omega) (by rw [hhn]; exact hi) (by omega)
        have hbj := S2769.Machine.TreeT.leafSlot_bd (l := 3) (i := j) (by decide) (by rw [hhn]; omega)
        have hbj_lt : S2769.Machine.TreeT.leafSlot 3 j < 1024 := by rw [hht] at hbj; omega
        refine (I.nodes j h).of_memEqOutside M6 ?_ ?_ ?_ <;>
          (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      · obtain rfl : j = i := by omega
        exact nd6
    · have hcolen := hco.len
      have hA : (KG_COEF_A : Word).toNat = 0x4200 := rfl
      have hk : ∀ k < 808, t6.getMem (KG_COEF_A + BitVec.ofNat 64 k) = t.getMem (KG_COEF_A + BitVec.ofNat 64 k) := fun k hk =>
        M6 _ (by rw [add_nat (by omega)]; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      exact ⟨hco.pos, hco.len, hco.lt, fun j hj => by
        obtain ⟨h0, h1, h2⟩ := hco.mem j hj
        rw [BitVec.add_assoc, bv_ofNat_add] at h1 h2
        exact ⟨(hk _ (by omega)).trans h0, by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h1], by rw [BitVec.add_assoc, bv_ofNat_add, hk _ (by omega), h2]⟩,
        (hk 800 (by omega)).trans hco.last⟩) |>.conseq (by decide) (fun _ _ _ h _ => h)

private abbrev grpEnd (g : Nat) : Nat := min (12 * g) 412

private theorem kg_group_step (F : Nat) (s : MachineState) (seed : BitVec 128) (hF8 : F % 8 = 0) (hFlo : 0xfe0010 ≤ F) (hFhi : F + 16 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem s seed) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : g < 35) (hpc : t.pc = KTR 6) (I : KgTreeInv F s (12 * g) xs t) :
    SafeSimRun keygenImage t (S2769.Scheme.coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (12 * g + j) co []) (S2769.grpLeaves 3 g) 0) 812000 (fun u ys c =>
      u.pc = (if grpEnd (g + 1) < 412 then KTR 6 else KTR 62) ∧ KgTreeInv F s (grpEnd (g + 1)) (xs ++ ys) u ∧
      Cost c 1098550 (12 * (22 * 42 + 2 + dblN 3) + 13)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  set m : Nat := S2769.grpLeaves 3 g with hm_def
  have hm_eq : m = if g = 34 then 4 else 12 := by
    unfold m S2769.grpLeaves; have : htN 3 = 412 := rfl; rw [this]; split_ifs <;> omega
  have hm_bd : 0 < m ∧ m ≤ 12 := by split_ifs at hm_eq <;> omega
  have hend : 12 * g + m = grpEnd (g + 1) := by unfold grpEnd; split_ifs at hm_eq <;> omega
  -- Check (12*g) % 12 == 0 -> fall through to idx 9, call KG_coefs, then li s10, 1
  have sChk0 := symRun_safe_sound kgTrChkSym (CodeAt.sub codeAt_KG_ht_tree 6 3 (by decide +kernel)) t hpc trivial
  set t1 := kgTrChkSym.res.toState t
  have hrem0 : rv64_remu (BitVec.ofNat 64 (12 * g)) 12#64 = 0#64 := by
    have h := VfCommonHelpers.rv64_remu_ofNat (12 * g) 12 (by omega) (by decide) (by decide)
    rw [show (12 * g) % 12 = 0 by omega] at h; exact h
  have p1 : t1.pc = KTR 9 := by
    simp only [t1, Result.toState, SymState.toState_pc, kgTrChkSym.res, E.eval, BinOp.eval, CmpOp.eval, I.r23, hrem0]; decide
  have r1 : RegsPreserved [.x5, .x6] t t1 := SymState.regsPreserved rfl t _
  have x6_1 : t1.getReg .x6 = 12#64 := rfl
  have m1 : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have sCf := symRun_safe_sound kgTrCfSym (CodeAt.sub codeAt_KG_ht_tree 9 1 (by decide +kernel)) t1 p1 trivial
  set t2 := kgTrCfSym.res.toState t1
  have r2 : RegsPreserved [.x12] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have hcallC : CallAt keygenImage (KTR 10) KG_PC_coefs := ⟨0xefdff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 10 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t3, sCC, pCC, raC, rCC, mCC⟩ := call_step_safe hcallC t2 rfl
  have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (mCC a).trans ((m2 a).trans (m1 a))
  have sp3 : (t3.getReg .x2).toNat = F := by rw [rCC .x2 (by decide), r2 .x2 (by decide), r1 .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hseed3 : SkSeedInMem t3 seed := hseed.of_memEqOutside (fun a ha => (M3 a).trans (I.mem a ha))
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have x12_3 : t3.getReg .x12 = BitVec.ofNat 64 g := by
    rw [rCC .x12 (by decide)]
    simp only [t2, Result.toState, SymState.toState_getReg, kgTrCfSym.res, RegFile.get, E.eval, BinOp.eval, r1 .x23 (by decide), I.r23, x6_1]
    have h := VfCommonHelpers.rv64_divu_ofNat (12 * g) 12 (by omega) (by decide) (by decide)
    rw [show (12 * g) / 12 = g by omega] at h; exact h
  have x25_3 : t3.getReg .x25 = KG_COEF_A := (rCC .x25 (by decide)).trans ((r2 .x25 (by decide)).trans ((r1 .x25 (by decide)).trans I.r25))
  have runC := kg_coefs_spec t3 pCC seed g hg ⟨by rw [sp3]; exact hF8, by rw [sp3]; omega, by rw [sp3]; omega⟩
    ((rCC .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans I.r3))) hseed3 x12_3 x25_3
  refine SafeSimRun.steps_run (m := 143500 + (1 + m * 55623)) ((sChk0.trans sCf).trans sCC) (SafeSimRun.bind_flat (m₂ := 1 + m * 55623) runC ?_) (by simp only [kgTrChkSym.res, kgTrCfSym.res]; omega)
  rintro t4 co c1 ⟨⟨pC, rC, mC⟩, hco, -, hc1⟩ _
  have p4 : t4.pc = KTR 11 := by rw [pC, raC]; decide
  have sS10 := symRun_safe_sound kgTrS10Sym (CodeAt.sub codeAt_KG_ht_tree 11 1 (by decide +kernel)) t4 p4 trivial
  set t4' := kgTrS10Sym.res.toState t4
  have rS10 : RegsPreserved [.x26] t4 t4' := SymState.regsPreserved rfl t4 _
  have mS10 : ∀ a, t4'.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
  have M4 : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x4200, 0x4528), (F - 16, F)] t t4' := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [mS10, mC a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, stk, sp3]; exact ha), M3]
  have I4 : KgTreeInv F s (12 * g) xs t4' := ⟨
    (rS10 .x2 (by decide)).trans ((rC .x2 (by decide)).trans ((rCC .x2 (by decide)).trans ((r2 .x2 (by decide)).trans ((r1 .x2 (by decide)).trans I.r2)))),
    (rS10 .x3 (by decide)).trans ((rC .x3 (by decide)).trans ((rCC .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans I.r3)))),
    (rS10 .x22 (by decide)).trans ((rC .x22 (by decide)).trans ((rCC .x22 (by decide)).trans ((r2 .x22 (by decide)).trans ((r1 .x22 (by decide)).trans I.r22)))),
    (rS10 .x23 (by decide)).trans ((rC .x23 (by decide)).trans ((rCC .x23 (by decide)).trans ((r2 .x23 (by decide)).trans ((r1 .x23 (by decide)).trans I.r23)))),
    (rS10 .x25 (by decide)).trans ((rC .x25 (by decide)).trans ((rCC .x25 (by decide)).trans ((r2 .x25 (by decide)).trans ((r1 .x25 (by decide)).trans I.r25)))),
    fun a ha => by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
      exact (M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨by omega, ha.2.2.2.1, ha.2.2.2.2.1, by omega⟩)).trans (I.mem a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ha)),
    fun a ha1 ha2 ham => by
      rw [M4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact I.w16 a ha1 ha2 ham,
    (M4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans I.ra,
    I.len, I.lt, fun j hj => by
      have hbj := S2769.Machine.TreeT.leafSlot_bd (l := 3) (i := j) (by decide) (by simp only [htN]; omega)
      refine (I.nodes j hj).of_memEqOutside M4 ?_ ?_ ?_ <;>
        (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hco4' : CoefAt t4' KG_COEF_A co := ⟨hco.pos, hco.len, hco.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hco.mem j hj; exact ⟨(mS10 _).trans h0, (mS10 _).trans h1, (mS10 _).trans h2⟩, (mS10 _).trans hco.last⟩
  -- Run `m` leaves: j = 0 .. m - 1
  have loopM := seqM_run_safe (image := keygenImage) (f := fun j => htLeafM 3 0 (12 * g + j) co []) (n := m) (m := 55623) (K := 70926) (B := 22 * 42 + 2)
    (I := fun j ys u => (if j < m then u.pc = KTR 12 ∧ u.getReg .x26 = BitVec.ofNat 64 (j * 22 + 1) else u.pc = if 12 * g + j < 412 then KTR 6 else KTR 62) ∧
      KgTreeInv F s (12 * g + j) (xs ++ ys) u ∧ CoefAt u KG_COEF_A co)
    (fun j ys u hj ⟨hp, Iu, hco'⟩ => by
      rw [if_pos hj] at hp
      have hmod : (12 * g + j) % 12 = j := by omega
      have hlt412 : 12 * g + j < 412 := by unfold grpEnd at hend; omega
      refine (SafeSimRun.then_steps_var (M := 3) (kg_leaf1_step F s co hF8 hFlo hFhi (12 * g + j) (xs ++ ys) u hlt412 Iu hp.1 (by rw [hmod]; exact hp.2) hco') ?_).conseq (by decide) (fun _ _ _ h _ => h)
      rintro v a c ⟨pv, v26, Iv, hcoV, hcV⟩ _
      rw [List.append_assoc] at Iv
      rw [hmod] at v26
      by_cases hj' : j + 1 < m
      · have hlt412' : 12 * g + j + 1 < 412 := by unfold grpEnd at hend; omega
        have sChk := symRun_safe_sound kgTrChkSym (CodeAt.sub codeAt_KG_ht_tree 6 3 (by decide +kernel)) v (by rw [pv, if_pos hlt412']) trivial
        set w := kgTrChkSym.res.toState v
        have hrem_ne : rv64_remu (BitVec.ofNat 64 (12 * g + j + 1)) 12#64 ≠ 0#64 := by
          have h := VfCommonHelpers.rv64_remu_ofNat (12 * g + j + 1) 12 (by omega) (by decide) (by decide)
          rw [h, show (12 * g + j + 1) % 12 = j + 1 by omega]
          intro e; have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
        have pw : w.pc = KTR 12 := by
          simp only [w, Result.toState, SymState.toState_pc, kgTrChkSym.res, E.eval, BinOp.eval, CmpOp.eval, Iv.r23,
            bne_iff_ne, ne_eq, hrem_ne, not_false_eq_true, ↓reduceIte]; decide
        have rw' : RegsPreserved [.x5, .x6] v w := SymState.regsPreserved rfl v _
        have mw' : ∀ b, w.getMem b = v.getMem b := SymState.memEq_of_nil rfl v _
        refine ⟨3, 6, w, le_rfl, sChk, ⟨by rw [if_pos hj']; exact ⟨pw, (rw' .x26 (by decide)).trans (by rw [v26]; congr 1; omega)⟩,
          ⟨(rw' .x2 (by decide)).trans Iv.r2, (rw' .x3 (by decide)).trans Iv.r3,
          (rw' .x22 (by decide)).trans Iv.r22, (rw' .x23 (by decide)).trans Iv.r23, (rw' .x25 (by decide)).trans Iv.r25,
          fun b hb => (mw' b).trans (Iv.mem b hb), fun a ha1 ha2 ham => (mw' _).trans (Iv.w16 a ha1 ha2 ham), (mw' _).trans Iv.ra,
          Iv.len, Iv.lt, fun k hk => by obtain ⟨a0, a1, a2⟩ := Iv.nodes k hk; exact ⟨(mw' _).trans a0, (mw' _).trans a1, (mw' _).trans a2⟩⟩,
          ⟨hcoV.pos, hcoV.len, hcoV.lt, fun k hk => by obtain ⟨a0, a1, a2⟩ := hcoV.mem k hk; exact ⟨(mw' _).trans a0, (mw' _).trans a1, (mw' _).trans a2⟩, (mw' _).trans hcoV.last⟩⟩,
          cost_mono (cost_add hcV (cost_steps _ _)) (by omega) (by omega)⟩
      · exact ⟨0, 0, v, by decide, SafeSteps.refl _, ⟨by rw [if_neg hj']; exact pv, Iv, hcoV⟩,
          cost_mono (cost_add hcV (cost_steps _ _)) (by omega) (by omega)⟩)
    m 0 [] t4' (Nat.zero_add m) ⟨by rw [if_pos hm_bd.1]; exact ⟨rfl, rfl⟩, by simpa using I4, hco4'⟩
  refine SafeSimRun.steps_run (m := m * 55623) sS10 (loopM.conseq (by omega) ?_) (by simp only [kgTrS10Sym.res]; omega)
  rintro u ys c2 ⟨⟨hp, Iu, -⟩, hc2⟩ _
  rw [if_neg (by omega), hend] at hp
  rw [hend] at Iu
  have hbl_grp : S2769.grpCalls 3 g ≤ 13 := by unfold S2769.grpCalls; rw [← hm_def]; omega
  have hdbl3 : dblN 3 = 1 := rfl
  refine ⟨hp, Iu, cost_mono (cost_add (cost_steps _ _) (cost_add hc1 (cost_add (cost_steps _ _) hc2))) ?_ ?_⟩
  · simp only [kgTrChkSym.res, kgTrCfSym.res, kgTrS10Sym.res]; omega
  · rw [hdbl3]; omega

set_option maxHeartbeats 800000 in
/-- **The whole specialized `KG_ht_tree`**, including its tail call to `KG_ms_search`. -/
theorem kg_htTree_spec (s : MachineState) (seed : BitVec 128) (hpc : s.pc = KG_PC_ht_tree) (hgp : s.getReg .x3 = 0x1000#64)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 0xfffd80) (hseed : SkSeedInMem s seed) (htab : MsTabAt s 0xfffd80#64 3)
    (hzr : ∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) :
    SafeSimRun keygenImage s (htTreeS searchP seed 3 0 none []) (trCyc 3 + msCyc 3 + trBl 3) (fun t r c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x3 = 0x1000#64 ∧ Cost c (trCyc 3 + msCyc 3) (trBl 3) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) := by
  set F : Nat := 0xfffd70
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨t1, s1, p1, r1, e2, w1, m1⟩ := save1_spec (by have h := CodeAt.sub codeAt_KG_ht_tree 0 2 (by decide +kernel); rwa [show KG_PC_ht_tree + BitVec.ofNat 64 (4 * 0) = KG_PC_ht_tree from BitVec.add_zero _] at h) s hpc F (by omega) (by omega) (by omega) hsp
  have s2 := symRun_safe_sound kgTrProSym (CodeAt.sub codeAt_KG_ht_tree 2 4 (by decide +kernel)) t1 (p1.trans (by decide)) trivial
  set t2 := kgTrProSym.res.toState t1
  have r2 : RegsPreserved [.x22, .x23, .x25] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have I0 : KgTreeInv F s 0 [] t2 := ⟨(r2 .x2 (by decide)).trans e2, (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp), rfl, rfl, rfl,
    fun a ha => by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha; exact (m2 a).trans (m1 a (by simp only [List.forall_mem_singleton]; omega)),
    fun a ha1 ha2 ham => by
      rw [m2, m1 _ (by simp only [List.forall_mem_singleton]; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
      exact hzr a (by omega) (by omega) (by omega),
    (m2 _).trans w1, rfl, by simp, fun _ h => absurd h (by omega)⟩
  have hng3 : S2769.nGrps 3 = 35 := by decide
  have hn3 : htN 3 = 412 := by decide
  have hl3 : htL 3 = 22 := by decide
  have hw3 : htW 3 = 43 := by decide
  have hLeaves : htLeavesM seed 3 0 none [] = List.flatten <$> seqM (fun g => S2769.Scheme.coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (12 * g + j) co []) (S2769.grpLeaves 3 g) 0) 35 0 := by
    rw [map_eq_bind_pure_comp, htLeavesM, hng3]; rfl
  have loopG := seqM_run_safe (image := keygenImage) (f := fun g => S2769.Scheme.coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (12 * g + j) co []) (S2769.grpLeaves 3 g) 0)
    (I := fun g xss t => t.pc = (if grpEnd g < 412 then KTR 6 else KTR 62) ∧ KgTreeInv F s (grpEnd g) xss.flatten t) (n := 35) (m := 812000) (K := 1098550) (B := 12 * (22 * 42 + 2 + dblN 3) + 13)
    (fun g xss t hg ⟨pg, Ig⟩ => by
      have hge : grpEnd g = 12 * g := by unfold grpEnd; omega
      rw [hge] at pg Ig
      exact (kg_group_step F s seed (by omega) (by omega) (by omega) hseed g xss.flatten t hg (by rw [pg, if_pos (by omega)]) Ig).conseq le_rfl (by
        rintro u ys c ⟨pu, Iu, hc⟩ _; rw [List.flatten_append, List.flatten_singleton]; exact ⟨⟨pu, Iu⟩, hc⟩)) 35 0 [] t2 (by decide) ⟨rfl, I0⟩
  obtain ⟨H3, hH3⟩ : ∃ H3, H3 = (htShape 3).hard := ⟨_, rfl⟩
  unfold htTreeS
  rw [hLeaves]
  refine SafeSimRun.steps_run (m := 35 * 812000 + (3 + (msCyc 3 + H3))) (s1.trans s2) ?_ (by
    unfold trCyc trBl; rw [← hH3, hng3, hl3, hw3]; simp only [kgTrProSym.res]; omega)
  refine SafeSimRun.bind_flat (loopG.map List.flatten) ?_
  rintro t3 xs c2 ⟨xss, ⟨⟨p3, I3⟩, hc2⟩, hxs⟩ _
  rw [List.nil_append, ← hxs] at I3
  -- Tail: 63..65 -> tail-jumps to KG_PC_ms_search!
  have sTail := symRun_safe_sound kgTrTailSym (CodeAt.sub codeAt_KG_ht_tree 62 3 (by decide +kernel)) t3 (by rw [p3]; decide) (by
    simp only [Result.obligsSafe, kgTrTailSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, I3.r2]; decide +kernel)
  set t4 := kgTrTailSym.res.toState t3 with ht4
  have p4 : t4.pc = KG_PC_ms_search := rfl
  have r4 : RegsPreserved [.x1, .x2] t3 t4 := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil rfl t3 _
  have x1_4 : t4.getReg .x1 = s.getReg .x1 := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgTrTailSym.res, RegFile.get, E.eval, I3.r2]; exact I3.ra
  have x2_4 : t4.getReg .x2 = 0xfffd80#64 := by
    simp only [ht4, Result.toState, SymState.toState_getReg, kgTrTailSym.res, RegFile.get, E.eval, BinOp.eval, I3.r2]; decide
  have x22_4 : t4.getReg .x22 = ADDR_L3_HEAP := (r4 .x22 (by decide)).trans I3.r22
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have htab4 : MsTabAt t4 0xfffd80#64 3 := fun i hi => by
    rw [m4, I3.mem _ (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rw [add_nat (by simp only [BitVec.toNat_ofNat]; omega), show (0xfffd80#64 : Word).toNat = 0xfffd80 from rfl]
      simp only [F]; omega)]
    exact htab i hi
  have hnd4 : ∀ i, tip0 3 ≤ i → i < 2 * tip0 3 → NodeAt t4 (ADDR_L3_HEAP + BitVec.ofNat 64 (64 * i)) (msLv (htCtx 3 0 nds) (htHeight 3) i).1 ∧
      NodeAt t4 (ADDR_L3_HEAP + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx 3 0 nds) (htHeight 3) i).2 := fun i h1 h2 => by
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := S2769.Machine.TreeT.tipLeaf_slot (l := 3) (by decide) h1 h2
    have g1 := I3.nodes _ b1; have g2 := I3.nodes _ b3
    rw [← S2769.Machine.TreeT.fst_getD, hnds] at g1 g2
    rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
    rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
    exact ⟨⟨(m4 _).trans g1.1, (m4 _).trans g1.2.1, (m4 _).trans g1.2.2⟩, ⟨(m4 _).trans g2.1, (m4 _).trans g2.2.1, (m4 _).trans g2.2.2⟩⟩
  have hz4_1 : ∀ a, MS_STATE ≤ a → a < MS_STATE_END → a % 8 = 0 → t4.getMem (BitVec.ofNat 64 a) = 0#64 := fun a h1 h2 h8 => by
    have hS : MS_STATE = 0x110000 := rfl; have hSE : MS_STATE_END = 0x130000 := rfl
    rw [m4, I3.mem _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [F]; omega)]
    exact hzr a (by omega) (by omega) h8
  have hz4_2 : ∀ a, MS_TAB ≤ a → a < MS_TAB_END → a % 8 = 0 → t4.getMem (BitVec.ofNat 64 a) = 0#64 := fun a h1 h2 h8 => by
    have hT : MS_TAB = 0x5b8000 := rfl; have hTE : MS_TAB_END = 0xdd3000 := rfl
    rw [m4, I3.mem _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [F]; omega)]
    exact hzr a (by omega) (by omega) h8
  have hx2n : (t4.getReg .x2).toNat = 0xfffd80 := by rw [x2_4]; rfl
  have htabn : (0xfffd80#64 : Word).toNat = 0xfffd80 := rfl
  have hheapn : (ADDR_L3_HEAP : Word).toNat = 0x50000 := rfl
  have htip3 : tip0 3 = 206 := by decide
  have hmsS : MS_STATE = 0x110000 := rfl
  have hmsE : MS_TAB_END = 0xdd3000 := rfl
  have runMs := Sr.TopE.ms_spec_keygen_safe t4 (htCtx 3 0 nds) (htShape 3) (htHeight 3) 3 0xfffd80#64 ADDR_L3_HEAP p4
    (.ht 3 0 nds (by decide) (by decide)) rfl htab4
    (by have := htabn; omega) x2_4 (by have := htabn; have := hmb; omega)
    (by have := hheapn; omega) (by have := hheapn; omega) (by have := hheapn; have := htip3; have := hmsS; omega) hnd4
    ⟨by have := hx2n; omega, by have := hx2n; omega, by have := hx2n; have := hmb; omega⟩ x22_4 hz4_1 hz4_2
  rw [hnds]
  have hMap : (do let t ← searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3); pure (TreeOut.mk nds (xs.map Prod.snd) t)) =
      (fun top => (⟨nds, xs.map Prod.snd, top⟩ : TreeOut)) <$> searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3) := by
    simp only [map_eq_bind_pure_comp, Function.comp_def]
  rw [hMap]
  refine SafeSimRun.steps_run (m := msCyc 3 + H3) sTail ((runMs.map (fun top => (⟨nds, xs.map Prod.snd, top⟩ : TreeOut))).conseq (by rw [hH3]) ?_) (by simp only [kgTrTailSym.res]; omega)
  rintro t5 r c5 ⟨top, ⟨⟨p5, r5, -⟩, hc5, q5⟩, rfl⟩ _
  refine ⟨by rw [p5, x1_4], (r5 .x3 (by decide)).trans ((r4 .x3 (by decide)).trans I3.r3), ?_, q5⟩
  have htrBl : trBl 3 = 35 * (12 * (22 * 42 + 2 + dblN 3) + 13) + (htShape 3).hard := by
    unfold trBl; rw [hng3, hl3, hw3]
  have htrCyc : trCyc 3 = 35 * 1098550 + 1000 := by unfold trCyc; rw [hng3]
  refine cost_mono (cost_add (cost_steps _ _) (cost_add hc2 (cost_add (cost_steps _ _) hc5))) ?_ ?_
  · have h1 : kgTrProSym.res.cycles = 4 := rfl; have h2 : kgTrTailSym.res.cycles = 3 := rfl
    clear * - htrCyc h1 h2; rw [htrCyc]; omega
  · clear * - htrBl; rw [htrBl, Nat.zero_add, Nat.zero_add]

end ShrincsGolfCandidate.S2769.Machine.KgTree
end -- KgTree

section E1KeygenTop
/-! # The VM-safe native keygen top-level proof (`KeygenTopP.all_run_safe`) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace KeygenTopP

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

theorem blk_safe {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 86)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg ((CODE_kg_start.drop k).take len) (PK k) fuel SymState.init = true := by decide) :
    SafeSteps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_safe_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho hcs

shrincs_block k2 := symRun {} ((CODE_kg_start.drop 2).take 7) (PK 2) 20
shrincs_block k9 := symRun {} ((CODE_kg_start.drop 9).take 5) (PK 9) 20
shrincs_block k14 := symRun {} ((CODE_kg_start.drop 14).take 5) (PK 14) 20
shrincs_block k81 := symRun { noAlias := true } ((CODE_kg_start.drop 81).take 4) (PK 81) 20

private theorem call_step_safe {image : Image} {p tgt : Word} (hc : CallAt image p tgt) (s : MachineState) (hpc : s.pc = p) :
    ∃ t, SafeSteps image s 1 1 t ∧ t.pc = tgt ∧ t.getReg .x1 &&& ~~~1#64 = p + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hw, hd, ht⟩ := hc
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hw 0 w rfl s (hpc.trans (BitVec.add_zero p).symm), hd]
  refine ⟨_, SafeSteps.of_jal_ra hf, by change s.pc + signExtend21 off = tgt; rw [hpc]; exact ht,
    by rw [jal_getReg_x1, hpc]; exact bv_ret_align hw 1, fun r hr => jal_getReg_ne s _ _ (by simpa using hr), jal_getMem s _ _⟩

theorem top_high {t : Tr} {p : VT × VT} (h : FitPair t p) :
    nodeHiBit p.1.val = 0 ∧ nodeHiBit p.2.val = 0 := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by
    cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨merkle_hiBit_zero (vl _ _ h.1), merkle_hiBit_zero (vl _ _ h.2)⟩

/-- Load the two root children into `a2..a7` (or zero them after a failed search), preserving `gp`. -/
theorem top_run_safe (t : MachineState) (hpc : t.pc = PK 2) (hgp : t.getReg .x3 = 0x1000#64) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    let p := (top.map nodesOf).getD (0, 0)
    ∃ u n, n ≤ 12 ∧ SafeSteps keygenImage t n n u ∧ u.pc = PK 14 ∧ u.getReg .x3 = 0x1000#64 ∧
      u.getReg .x12 = nodeLo0 p.1 ∧ u.getReg .x13 = nodeLo1 p.1 ∧ u.getReg .x14 = BitVec.ofNat 64 (nodeHiBit p.1) ∧
      u.getReg .x15 = nodeLo0 p.2 ∧ u.getReg .x16 = nodeLo1 p.2 ∧ u.getReg .x17 = BitVec.ofNat 64 (nodeHiBit p.2) ∧
      nodeHiBit p.1 = 0 ∧ nodeHiBit p.2 = 0 := by
  have s1 := blk_safe k2 (by decide) t hpc trivial
  set u1 := k2.res.toState t
  have r1 : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] t u1 := SymState.regsPreserved rfl t _
  have m1 : ∀ a, u1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  cases top with
  | none =>
    have p1 : u1.pc = PK 14 := by
      change (if (t.getReg .x10 == 0#64) = true then _ else _) = _
      rw [h]; rfl
    exact ⟨u1, 7, by decide, s1, p1, (r1 .x3 (by decide)).trans hgp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some p =>
    have p1 : u1.pc = PK 9 := by
      change (if (t.getReg .x10 == 0#64) = true then _ else _) = _
      rw [h.1]; rfl
    have hh := top_high h.2.fit
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx; cases x with | low _ _ => exact hx.1 | up _ _ _ => exact hx.1
    have n0 := v _ _ h.2.left
    have n1 := v _ _ h.2.right
    have s2 := blk_safe k9 (by decide) u1 p1 (by
      simp only [Result.obligsSafe, k9.res, Oblig.allSafe])
    set u2 := k9.res.toState u1
    have r2 : RegsPreserved [.x5, .x12, .x13, .x15, .x16] u1 u2 := SymState.regsPreserved rfl u1 _
    refine ⟨u2, 12, le_rfl, s1.trans s2, rfl, (r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans hgp),
      ?_, ?_, ?_, ?_, ?_, ?_, hh.1, hh.2⟩
    · exact (m1 _).trans n0.1
    · exact (m1 _).trans n0.2.1
    · dsimp only [Option.map_some, Option.getD_some, nodesOf]; rw [r2 .x14 (by decide), hh.1]; rfl
    · exact (m1 _).trans n1.1
    · exact (m1 _).trans n1.2.1
    · dsimp only [Option.map_some, Option.getD_some, nodesOf]; rw [r2 .x17 (by decide), hh.2]; rfl

theorem finish_safe (s : MachineState) (pk : PublicKey) (hp : s.pc = PK 81)
    (hx13 : s.getReg .x13 = pk.extractLsb' 0 64) (hx14 : s.getReg .x14 = pk.extractLsb' 64 64) :
    ∃ t, SafeSteps keygenImage s 4 4 t ∧ fetch keygenImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk := by
  have st := blk_safe k81 (by decide) s hp (by
    simp only [Result.obligsSafe, k81.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  refine ⟨k81.res.toState s, st,
    (CodeAt.fetch_at codeAt_KG_kg_start 85 0x00000073#32 rfl _ rfl).trans decode_ecall,
    rfl, rfl, read_pk _ _ ?_ ?_⟩
  · simp only [Result.toState, SymState.toState_getMem, k81.res, memEval, Addr.eval, E.eval]
    exact hx13
  · simp only [Result.toState, SymState.toState_getMem, k81.res, memEval, Addr.eval, E.eval]
    exact hx14

/-- Steps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2100

/-- **The whole native keygen program (VM-safe)**: `kg_rodec` → `KG_ht_tree` → root merge → `CODE_pk_chain` → halt. -/
theorem all_run_safe (sk : SecretKey) :
    SafeSimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 3)) := by
  obtain ⟨u, hs0, h1, h2, hgp, h3, h4, h5⟩ := keygen_start sk
  have hcallT : CallAt keygenImage (PK 1) KG_PC_ht_tree :=
    ⟨0x655000ef#32, _, CodeAt.sub codeAt_KG_kg_start 1 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨u1, sCT, pCT, raT, rCT, mCT⟩ := call_step_safe hcallT u h1
  have hT := KgTree.kg_htTree_spec u1 (skSeedOf sk) pCT ((rCT .x3 (by decide)).trans hgp)
    ((rCT .x2 (by decide)).trans h2) ⟨(mCT _).trans h3.1, (mCT _).trans h3.2⟩
    (fun i hi => (mCT _).trans (h4 i hi)) (fun a h1 h2 h8 => (mCT _).trans (h5 a h1 h2 h8))
  unfold keygenIdealS pkChainM
  refine SafeSimRun.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 160) (hs0.trans sCT) ?_ (by unfold KG_STEPS; omega)
  refine SafeSimRun.bind_flat hT ?_
  rintro t ⟨nds, mids, top⟩ c ⟨t1, t3_gp, hc, htop⟩ _
  have pt2 : t.pc = PK 2 := by rw [t1, raT]; decide
  obtain ⟨t', n, hn, st, p', gp', a2, a3, a4, a5, a6, a7, hh1, hh2⟩ := top_run_safe t pt2 t3_gp top htop
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at a2 a3 a4 a5 a6 a7 hh1 hh2 ⊢
  have hs14 := blk_safe k14 (by decide) t' p' trivial
  set v := k14.res.toState t'
  have rv : RegsPreserved [.x10, .x11] t' v := SymState.regsPreserved rfl t' _
  have hcallM : CallAt keygenImage (PK 19) KG_PC_hash_merge_m :=
    ⟨0x38d000ef#32, _, CodeAt.sub codeAt_KG_kg_start 19 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨v1, sCM, pCM, raM, rCM, _⟩ := call_step_safe hcallM v rfl
  have rv1 : RegsPreserved [.x1, .x10, .x11] t' v1 := rv.trans rCM (by decide) (by decide)
  have hM := hashMergePacket_safe codeAt_KG_hash_merge_m v1 pCM KIND_H_HT 3 0 0 8 0 p.1 p.2
    (by rw [rCM .x10 (by decide)]; exact show (((((1#64 : Word) <<< 22) + 25#64) <<< 9) : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide)
    (by rw [rCM .x11 (by decide)]; rfl)
    ((rv1 .x12 (by decide)).trans a2) ((rv1 .x13 (by decide)).trans a3) ((rv1 .x14 (by decide)).trans a4)
    ((rv1 .x15 (by decide)).trans a5) ((rv1 .x16 (by decide)).trans a6) ((rv1 .x17 (by decide)).trans a7)
  refine SafeSimRun.steps_run (m := 120) ((st.trans hs14).trans sCM)
    (SafeSimRun.bind_flat hM (m₂ := 100) (ideal₂ := fun a0 => do
      let a1 ← hQuery (wireHRep 3 0 0 8 0 a0)
      let a2 ← hQuery (wireHRep 3 0 0 8 1 a1)
      pure (pkRootOf p a2)) ?_) (by simp only [k14.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, w4, w5, rw_clob, _, wx5, wx10, wx11, wx12, wpkt, rfl⟩ _
  have pw : w.pc = PC_kg_root := by rw [w1, raM]; decide
  have wx13 : w.getReg .x13 = nodeLo1 p.1 := (rw_clob .x13 (by decide)).trans ((rv1 .x13 (by decide)).trans a3)
  have wx15 : w.getReg .x15 = nodeLo0 p.2 := (rw_clob .x15 (by decide)).trans ((rv1 .x15 (by decide)).trans a5)
  have wx16 : w.getReg .x16 = nodeLo1 p.2 := (rw_clob .x16 (by decide)).trans ((rv1 .x16 (by decide)).trans a6)
  have wm0 : w.getMem 0x1000#64 = packHdr0 0 KIND_H_HT 3 0 8 0 0 := by
    have h := wpkt 0 (by decide)
    rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide] at h
    rw [h]; dsimp only [packet]; rw [if_pos rfl]
    have hhm : hiMaskOf [p.1, p.2] = 0 := by
      change 0 + nodeHiBit p.1 * 2 ^ 0 + nodeHiBit p.2 * 2 ^ 1 = 0; rw [hh1, hh2]; rfl
    rw [hhm]
  have wm8 : w.getMem 0x1008#64 = 0#64 := by
    have h := wpkt 1 (by decide)
    rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide] at h
    exact h
  have wm16 : w.getMem 0x1010#64 = nodeLo0 p.1 := by
    have h := wpkt 2 (by decide)
    rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide] at h
    exact h
  have wm48 : w.getMem 0x1030#64 = 0#64 := by
    have h := wpkt 6 (by decide)
    rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide] at h
    exact h
  have wm56 : w.getMem 0x1038#64 = 0#64 := by
    have h := wpkt 7 (by decide)
    rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide] at h
    exact h
  have ho : HoutAt w ans := fun i hi => by interval_cases i; exacts [w2, w3, w4, w5]
  have hr := Pk.run_kg_safe codeAt_kg_root w p ans pw wx5 wx10 wx11 wx12 wx13 wx15 wx16 wm0 wm8 wm16 wm48 wm56 hh1 hh2 ho
  refine (SafeSimRun.then_steps_var (M := 4) hr ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro y pk c2 ⟨py, y13, y14, fy, cy⟩ _
  have py81 : y.pc = PK 81 := py.trans (by decide)
  obtain ⟨z, stz, hz⟩ := finish_safe y pk py81 y13 y14
  refine ⟨4, 4, z, le_rfl, stz, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, k14.res] at hc cy ⊢
  omega

end KeygenTopP
end ShrincsGolfCandidate.S2769.Machine
end E1KeygenTop

section -- VmSpec
/-!
# Compressed-code RV64IM VM v2.5 (biased long-LZ, prev_rd, 4-shift, compact Huffman & fallthrough) (`VmSpec.lean`)

Total keygen image size: `2863` B (`656` B code + `2207` B data).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe

def vmKgCode : List (BitVec 32) := [
  0x00fd0437#32, 0x00fd24b7#32, 0x31848493#32, 0x0c910913#32, 0x14947863#32, 0x00010513#32, 0x110000ef#32, 0x04c6cc83#32, 0x08a68c03#32, 0x040c5663#32,
  0x00fc7513#32, 0x0e4000ef#32, 0x00359593#32, 0x030c7393#32, 0x01f39393#32, 0x040c7313#32, 0x01931333#32, 0x0063e3b3#32, 0x00030463#32, 0x00100c93#32,
  0x40b402b3#32, 0xff82b303#32, 0x00730333#32, 0x00643023#32, 0x00840413#32, 0xfffc8c93#32, 0xfe0c94e3#32, 0xfa5ff06f#32, 0x01940023#32, 0x020c7293#32,
  0x00028663#32, 0x0a8000ef#32, 0x00a400a3#32, 0x03ec1293#32, 0x0002c663#32, 0x00028663#32, 0x094000ef#32, 0x00a40123#32, 0x040c7293#32, 0x00028663#32,
  0x084000ef#32, 0x00a401a3#32, 0x01cc7c13#32, 0x020c0a63#32, 0x03010513#32, 0x074000ef#32, 0x00055c63#32, 0x08050513#32, 0x40a00833#32, 0x04c000ef#32,
  0x01059533#32, 0x41055533#32, 0x2030c337#32, 0x018352b3#32, 0x00551533#32, 0x00a42223#32, 0x00840413#32, 0xf2dff06f#32, 0x000a1863#32, 0x00094983#32,
  0x00190913#32, 0x00800a13#32, 0x0019f293#32, 0x0019d993#32, 0xfffa0a13#32, 0x00159593#32, 0x0055e5b3#32, 0x000e0067#32, 0x00000593#32, 0xfd5ffe6f#32,
  0xfff50513#32, 0xfe051ce3#32, 0x00008067#32, 0x00910513#32, 0x00000593#32, 0x00050693#32, 0xfb9ffe6f#32, 0x00054303#32, 0x006686b3#32, 0x406585b3#32,
  0x00150513#32, 0xfed5e6e3#32, 0x00b686b3#32, 0x00768503#32, 0x00750293#32, 0x00029463#32, 0xff944503#32, 0x00008067#32, 0x00fce437#32, 0x00fd84b7#32,
  0x0124b823#32, 0x00013023#32, 0x00810113#32, 0xff216ce3#32, 0x00001937#32, 0x1c890a13#32, 0x00191293#32, 0x005402b3#32, 0x0002c303#32, 0x0012ce03#32,
  0x0022ce83#32, 0x0032cf03#32, 0x0042af83#32, 0x01d48eb3#32, 0x000eb503#32, 0x00137293#32, 0x000f8593#32, 0x00029663#32, 0x01e48f33#32, 0x000f3583#32,
  0x00490913#32, 0x01f503b3#32, 0x006a02b3#32, 0x00028067#32, 0x00090513#32, 0x790a0913#32, 0x01f90933#32, 0xfa0e06e3#32, 0x01c48e33#32, 0x00ae3023#32,
  0xfa1ff06f#32, 0x00b50533#32, 0xfedff06f#32, 0x40b50533#32, 0xfe5ff06f#32, 0x00b51533#32, 0xfddff06f#32, 0x00b55533#32, 0xfd5ff06f#32, 0x00b56533#32,
  0xfcdff06f#32, 0x00b57533#32, 0xfc5ff06f#32, 0x00b54533#32, 0xfbdff06f#32, 0x00b53533#32, 0xfb5ff06f#32, 0x02b50533#32, 0xfadff06f#32, 0x02b53533#32,
  0xfa5ff06f#32, 0x02b55533#32, 0xf9dff06f#32, 0x02b57533#32, 0xf95ff06f#32, 0x0003b503#32, 0xf8dff06f#32, 0x0003e503#32, 0xf85ff06f#32, 0x00b3b023#32,
  0x00b3a023#32, 0xf25ff06f#32, 0xf6b578e3#32, 0xf6b506e3#32, 0xf19ff06f#32, 0xf6b512e3#32, 0xf6b560e3#32, 0xf0dff06f#32, 0xffe3f913#32, 0xf05ff06f#32,
  0x0284b283#32, 0x0604b603#32, 0x00000073#32, 0xef5ff06f#32
]

def vmKgData : List Byte := [
  0#8, 0#8, 0#8, 4#8, 11#8, 16#8, 14#8, 7#8, 10#8, 0#8, 1#8, 0#8, 3#8, 12#8, 8#8, 8#8, 249#8, 40#8, 48#8, 80#8, 8#8, 56#8, 64#8, 88#8,
  96#8, 104#8, 112#8, 120#8, 136#8, 224#8, 240#8, 248#8, 16#8, 72#8, 128#8, 168#8, 192#8, 200#8, 216#8, 232#8, 0#8, 24#8, 144#8, 152#8, 160#8, 176#8, 184#8, 208#8,
  0#8, 1#8, 2#8, 3#8, 7#8, 4#8, 4#8, 138#8, 1#8, 134#8, 2#8, 3#8, 129#8, 4#8, 5#8, 7#8, 8#8, 16#8, 32#8, 48#8, 9#8, 11#8, 57#8, 64#8,
  40#8, 100#8, 140#8, 148#8, 1#8, 28#8, 45#8, 124#8, 0#8, 0#8, 29#8, 29#8, 29#8, 29#8, 29#8, 29#8, 45#8, 124#8, 140#8, 1#8, 2#8, 3#8, 5#8, 21#8,
  29#8, 36#8, 53#8, 60#8, 84#8, 140#8, 152#8, 156#8, 164#8, 168#8, 176#8, 1#8, 1#8, 2#8, 2#8, 4#8, 5#8, 28#8, 29#8, 44#8, 53#8, 92#8, 116#8, 140#8,
  164#8, 6#8, 8#8, 68#8, 69#8, 92#8, 100#8, 156#8, 52#8, 60#8, 61#8, 61#8, 61#8, 77#8, 108#8, 132#8, 144#8, 184#8, 135#8, 98#8, 37#8, 53#8, 28#8, 60#8,
  32#8, 33#8, 36#8, 38#8, 44#8, 54#8, 38#8, 33#8, 85#8, 137#8, 135#8, 135#8, 209#8, 209#8, 37#8, 97#8, 38#8, 98#8, 97#8, 65#8, 93#8, 29#8, 29#8, 93#8,
  1#8, 146#8, 168#8, 138#8, 146#8, 137#8, 199#8, 97#8, 61#8, 97#8, 37#8, 98#8, 97#8, 5#8, 93#8, 210#8, 136#8, 97#8, 37#8, 97#8, 97#8, 93#8, 98#8, 97#8,
  36#8, 38#8, 53#8, 37#8, 97#8, 33#8, 65#8, 65#8, 0#8, 2#8, 90#8, 164#8, 67#8, 1#8, 149#8, 84#8, 86#8, 69#8, 85#8, 181#8, 169#8, 54#8, 89#8, 119#8,
  2#8, 10#8, 156#8, 152#8, 37#8, 174#8, 98#8, 166#8, 100#8, 76#8, 1#8, 107#8, 22#8, 155#8, 129#8, 75#8, 69#8, 233#8, 160#8, 192#8, 236#8, 157#8, 139#8, 69#8,
  139#8, 229#8, 182#8, 90#8, 190#8, 231#8, 188#8, 223#8, 183#8, 109#8, 199#8, 82#8, 49#8, 111#8, 1#8, 97#8, 225#8, 254#8, 97#8, 143#8, 106#8, 166#8, 41#8, 112#8,
  163#8, 18#8, 154#8, 53#8, 83#8, 99#8, 48#8, 141#8, 62#8, 37#8, 35#8, 246#8, 238#8, 221#8, 251#8, 223#8, 34#8, 96#8, 108#8, 173#8, 51#8, 158#8, 99#8, 78#8,
  165#8, 23#8, 74#8, 192#8, 234#8, 149#8, 13#8, 75#8, 235#8, 43#8, 13#8, 139#8, 246#8, 138#8, 98#8, 229#8, 198#8, 254#8, 169#8, 121#8, 191#8, 229#8, 253#8, 211#8,
  151#8, 253#8, 86#8, 118#8, 172#8, 190#8, 64#8, 32#8, 31#8, 204#8, 244#8, 74#8, 205#8, 161#8, 152#8, 121#8, 83#8, 138#8, 69#8, 51#8, 145#8, 167#8, 211#8, 35#8,
  183#8, 138#8, 17#8, 41#8, 3#8, 25#8, 203#8, 154#8, 51#8, 190#8, 210#8, 219#8, 110#8, 65#8, 42#8, 188#8, 46#8, 102#8, 1#8, 50#8, 227#8, 77#8, 80#8, 104#8,
  14#8, 158#8, 241#8, 44#8, 200#8, 24#8, 64#8, 51#8, 30#8, 89#8, 87#8, 179#8, 130#8, 37#8, 127#8, 232#8, 19#8, 152#8, 228#8, 127#8, 171#8, 83#8, 94#8, 69#8,
  54#8, 62#8, 236#8, 108#8, 0#8, 190#8, 238#8, 78#8, 58#8, 72#8, 190#8, 106#8, 4#8, 142#8, 0#8, 176#8, 135#8, 120#8, 181#8, 92#8, 29#8, 186#8, 246#8, 213#8,
  21#8, 0#8, 109#8, 139#8, 95#8, 220#8, 13#8, 184#8, 180#8, 152#8, 89#8, 189#8, 154#8, 126#8, 127#8, 213#8, 43#8, 126#8, 172#8, 244#8, 130#8, 251#8, 34#8, 130#8,
  9#8, 170#8, 143#8, 239#8, 22#8, 36#8, 64#8, 18#8, 250#8, 233#8, 248#8, 18#8, 79#8, 198#8, 240#8, 49#8, 207#8, 186#8, 198#8, 120#8, 2#8, 34#8, 236#8, 143#8,
  156#8, 49#8, 198#8, 114#8, 232#8, 29#8, 20#8, 130#8, 16#8, 241#8, 235#8, 20#8, 196#8, 37#8, 29#8, 200#8, 26#8, 213#8, 87#8, 96#8, 74#8, 7#8, 234#8, 130#8,
  228#8, 199#8, 115#8, 7#8, 54#8, 233#8, 56#8, 71#8, 194#8, 45#8, 181#8, 157#8, 85#8, 58#8, 176#8, 4#8, 134#8, 32#8, 128#8, 244#8, 142#8, 230#8, 77#8, 8#8,
  115#8, 197#8, 51#8, 16#8, 225#8, 18#8, 144#8, 128#8, 143#8, 124#8, 227#8, 137#8, 116#8, 117#8, 110#8, 64#8, 106#8, 131#8, 72#8, 62#8, 90#8, 2#8, 94#8, 5#8,
  65#8, 228#8, 216#8, 2#8, 43#8, 29#8, 123#8, 2#8, 238#8, 52#8, 223#8, 176#8, 39#8, 169#8, 35#8, 196#8, 7#8, 18#8, 201#8, 177#8, 80#8, 42#8, 13#8, 179#8,
  84#8, 30#8, 115#8, 141#8, 225#8, 51#8, 73#8, 130#8, 49#8, 228#8, 77#8, 186#8, 157#8, 150#8, 147#8, 132#8, 36#8, 221#8, 54#8, 128#8, 146#8, 48#8, 114#8, 254#8,
  18#8, 112#8, 108#8, 76#8, 130#8, 173#8, 182#8, 12#8, 144#8, 29#8, 249#8, 36#8, 132#8, 64#8, 32#8, 40#8, 172#8, 200#8, 143#8, 236#8, 153#8, 251#8, 5#8, 197#8,
  166#8, 227#8, 148#8, 19#8, 100#8, 80#8, 255#8, 65#8, 240#8, 34#8, 251#8, 215#8, 194#8, 233#8, 71#8, 48#8, 126#8, 129#8, 99#8, 89#8, 99#8, 60#8, 177#8, 5#8,
  221#8, 25#8, 43#8, 208#8, 61#8, 42#8, 145#8, 47#8, 123#8, 196#8, 93#8, 251#8, 209#8, 62#8, 10#8, 22#8, 175#8, 38#8, 58#8, 78#8, 38#8, 164#8, 125#8, 95#8,
  140#8, 180#8, 162#8, 116#8, 32#8, 65#8, 57#8, 32#8, 71#8, 20#8, 20#8, 48#8, 0#8, 8#8, 172#8, 97#8, 9#8, 50#8, 0#8, 131#8, 12#8, 130#8, 208#8, 139#8,
  224#8, 20#8, 49#8, 130#8, 36#8, 162#8, 15#8, 45#8, 94#8, 181#8, 32#8, 126#8, 161#8, 169#8, 229#8, 36#8, 61#8, 133#8, 156#8, 129#8, 68#8, 178#8, 155#8, 136#8,
  225#8, 6#8, 58#8, 145#8, 63#8, 19#8, 7#8, 147#8, 220#8, 86#8, 93#8, 248#8, 81#8, 217#8, 107#8, 80#8, 231#8, 180#8, 0#8, 45#8, 50#8, 227#8, 205#8, 48#8,
  24#8, 186#8, 88#8, 169#8, 130#8, 102#8, 32#8, 146#8, 153#8, 34#8, 9#8, 186#8, 128#8, 110#8, 129#8, 80#8, 136#8, 23#8, 129#8, 221#8, 178#8, 39#8, 128#8, 215#8,
  20#8, 73#8, 231#8, 184#8, 182#8, 171#8, 170#8, 40#8, 29#8, 251#8, 233#8, 249#8, 3#8, 236#8, 200#8, 71#8, 60#8, 215#8, 59#8, 14#8, 123#8, 131#8, 25#8, 200#8,
  159#8, 34#8, 160#8, 22#8, 20#8, 100#8, 68#8, 8#8, 236#8, 150#8, 157#8, 22#8, 204#8, 177#8, 95#8, 204#8, 77#8, 216#8, 134#8, 238#8, 215#8, 31#8, 155#8, 64#8,
  175#8, 163#8, 175#8, 164#8, 172#8, 14#8, 75#8, 11#8, 139#8, 36#8, 166#8, 83#8, 36#8, 65#8, 33#8, 2#8, 240#8, 88#8, 99#8, 180#8, 156#8, 180#8, 96#8, 238#8,
  104#8, 154#8, 165#8, 73#8, 199#8, 177#8, 156#8, 150#8, 5#8, 181#8, 90#8, 207#8, 10#8, 31#8, 242#8, 255#8, 68#8, 97#8, 64#8, 225#8, 35#8, 232#8, 67#8, 21#8,
  48#8, 1#8, 231#8, 235#8, 143#8, 177#8, 194#8, 194#8, 151#8, 69#8, 203#8, 17#8, 116#8, 40#8, 93#8, 133#8, 46#8, 56#8, 199#8, 240#8, 17#8, 207#8, 53#8, 223#8,
  37#8, 232#8, 54#8, 97#8, 93#8, 251#8, 69#8, 2#8, 91#8, 64#8, 20#8, 72#8, 103#8, 34#8, 242#8, 144#8, 226#8, 69#8, 163#8, 226#8, 215#8, 148#8, 195#8, 117#8,
  29#8, 46#8, 34#8, 3#8, 165#8, 127#8, 34#8, 113#8, 140#8, 220#8, 209#8, 162#8, 143#8, 34#8, 49#8, 33#8, 22#8, 72#8, 36#8, 51#8, 68#8, 203#8, 201#8, 178#8,
  73#8, 199#8, 67#8, 130#8, 89#8, 128#8, 109#8, 131#8, 38#8, 97#8, 97#8, 27#8, 106#8, 139#8, 252#8, 234#8, 195#8, 136#8, 158#8, 1#8, 86#8, 220#8, 158#8, 22#8,
  187#8, 3#8, 59#8, 101#8, 211#8, 101#8, 163#8, 112#8, 192#8, 18#8, 214#8, 249#8, 202#8, 72#8, 190#8, 90#8, 213#8, 145#8, 154#8, 133#8, 171#8, 245#8, 170#8, 233#8,
  205#8, 157#8, 39#8, 39#8, 113#8, 46#8, 200#8, 40#8, 186#8, 197#8, 47#8, 150#8, 86#8, 71#8, 98#8, 205#8, 169#8, 80#8, 168#8, 213#8, 252#8, 126#8, 59#8, 56#8,
  155#8, 160#8, 203#8, 161#8, 84#8, 14#8, 96#8, 89#8, 117#8, 35#8, 68#8, 93#8, 79#8, 89#8, 88#8, 29#8, 247#8, 245#8, 162#8, 59#8, 232#8, 70#8, 103#8, 93#8,
  39#8, 222#8, 28#8, 211#8, 104#8, 4#8, 18#8, 185#8, 73#8, 163#8, 48#8, 18#8, 72#8, 228#8, 70#8, 250#8, 234#8, 210#8, 226#8, 204#8, 199#8, 100#8, 37#8, 85#8,
  98#8, 141#8, 37#8, 213#8, 200#8, 194#8, 98#8, 89#8, 141#8, 161#8, 161#8, 227#8, 43#8, 187#8, 149#8, 117#8, 103#8, 22#8, 243#8, 57#8, 46#8, 243#8, 141#8, 188#8,
  99#8, 162#8, 84#8, 226#8, 170#8, 173#8, 84#8, 98#8, 91#8, 141#8, 205#8, 191#8, 14#8, 248#8, 237#8, 49#8, 18#8, 2#8, 75#8, 112#8, 67#8, 227#8, 195#8, 39#8,
  112#8, 190#8, 199#8, 23#8, 164#8, 231#8, 66#8, 3#8, 24#8, 64#8, 23#8, 144#8, 124#8, 192#8, 69#8, 114#8, 10#8, 57#8, 119#8, 4#8, 12#8, 88#8, 165#8, 98#8,
  79#8, 13#8, 7#8, 171#8, 59#8, 136#8, 138#8, 131#8, 124#8, 159#8, 41#8, 186#8, 16#8, 64#8, 42#8, 50#8, 172#8, 137#8, 110#8, 118#8, 244#8, 58#8, 147#8, 223#8,
  253#8, 109#8, 131#8, 178#8, 186#8, 107#8, 247#8, 219#8, 82#8, 73#8, 16#8, 210#8, 115#8, 242#8, 197#8, 172#8, 112#8, 151#8, 232#8, 176#8, 36#8, 68#8, 240#8, 187#8,
  101#8, 119#8, 220#8, 128#8, 203#8, 99#8, 153#8, 97#8, 48#8, 57#8, 65#8, 12#8, 210#8, 43#8, 81#8, 96#8, 168#8, 110#8, 34#8, 73#8, 83#8, 30#8, 101#8, 18#8,
  139#8, 153#8, 99#8, 242#8, 8#8, 209#8, 64#8, 34#8, 153#8, 33#8, 168#8, 179#8, 91#8, 78#8, 32#8, 145#8, 249#8, 118#8, 75#8, 25#8, 58#8, 78#8, 208#8, 41#8,
  104#8, 238#8, 120#8, 23#8, 110#8, 14#8, 176#8, 85#8, 115#8, 134#8, 98#8, 46#8, 254#8, 52#8, 134#8, 210#8, 153#8, 19#8, 32#8, 170#8, 197#8, 78#8, 106#8, 105#8,
  144#8, 236#8, 115#8, 122#8, 209#8, 130#8, 250#8, 49#8, 101#8, 142#8, 36#8, 32#8, 83#8, 114#8, 170#8, 148#8, 133#8, 36#8, 93#8, 211#8, 105#8, 163#8, 44#8, 36#8,
  29#8, 65#8, 199#8, 210#8, 169#8, 71#8, 209#8, 178#8, 157#8, 114#8, 220#8, 78#8, 222#8, 170#8, 174#8, 224#8, 102#8, 241#8, 214#8, 56#8, 252#8, 168#8, 245#8, 30#8,
  253#8, 54#8, 98#8, 187#8, 227#8, 28#8, 75#8, 163#8, 61#8, 219#8, 52#8, 182#8, 127#8, 161#8, 37#8, 232#8, 189#8, 74#8, 0#8, 237#8, 208#8, 135#8, 247#8, 242#8,
  93#8, 11#8, 217#8, 221#8, 34#8, 201#8, 1#8, 40#8, 180#8, 69#8, 29#8, 37#8, 20#8, 9#8, 115#8, 170#8, 97#8, 50#8, 79#8, 53#8, 83#8, 129#8, 51#8, 90#8,
  178#8, 24#8, 111#8, 43#8, 121#8, 83#8, 148#8, 59#8, 234#8, 120#8, 10#8, 62#8, 247#8, 61#8, 5#8, 111#8, 166#8, 105#8, 115#8, 199#8, 76#8, 55#8, 193#8, 50#8,
  2#8, 64#8, 105#8, 16#8, 2#8, 184#8, 86#8, 199#8, 118#8, 68#8, 201#8, 82#8, 119#8, 193#8, 206#8, 164#8, 86#8, 3#8, 145#8, 142#8, 186#8, 186#8, 173#8, 122#8,
  86#8, 115#8, 167#8, 102#8, 22#8, 44#8, 71#8, 107#8, 141#8, 179#8, 8#8, 48#8, 12#8, 17#8, 88#8, 45#8, 39#8, 29#8, 228#8, 78#8, 205#8, 173#8, 105#8, 78#8,
  76#8, 139#8, 153#8, 59#8, 148#8, 50#8, 101#8, 115#8, 93#8, 91#8, 150#8, 233#8, 183#8, 4#8, 101#8, 42#8, 179#8, 24#8, 72#8, 61#8, 68#8, 207#8, 6#8, 238#8,
  100#8, 35#8, 13#8, 253#8, 116#8, 124#8, 97#8, 69#8, 22#8, 165#8, 3#8, 85#8, 210#8, 33#8, 153#8, 189#8, 200#8, 185#8, 7#8, 0#8, 175#8, 0#8, 198#8, 67#8,
  184#8, 19#8, 121#8, 102#8, 52#8, 74#8, 172#8, 18#8, 119#8, 240#8, 33#8, 206#8, 150#8, 25#8, 20#8, 56#8, 186#8, 136#8, 74#8, 171#8, 115#8, 42#8, 242#8, 77#8,
  29#8, 37#8, 240#8, 233#8, 176#8, 65#8, 73#8, 26#8, 85#8, 169#8, 36#8, 173#8, 173#8, 242#8, 208#8, 179#8, 65#8, 137#8, 54#8, 53#8, 241#8, 117#8, 73#8, 158#8,
  249#8, 223#8, 226#8, 234#8, 140#8, 192#8, 92#8, 90#8, 224#8, 38#8, 147#8, 204#8, 164#8, 5#8, 110#8, 118#8, 79#8, 185#8, 137#8, 9#8, 174#8, 255#8, 182#8, 195#8,
  148#8, 99#8, 162#8, 204#8, 144#8, 9#8, 151#8, 187#8, 151#8, 203#8, 127#8, 7#8, 0#8, 246#8, 188#8, 103#8, 191#8, 176#8, 11#8, 181#8, 50#8, 244#8, 214#8, 5#8,
  30#8, 126#8, 136#8, 229#8, 79#8, 181#8, 252#8, 225#8, 99#8, 254#8, 236#8, 49#8, 127#8, 220#8, 41#8, 163#8, 148#8, 126#8, 80#8, 80#8, 65#8, 124#8, 63#8, 240#8,
  168#8, 181#8, 159#8, 84#8, 236#8, 55#8, 50#8, 144#8, 137#8, 108#8, 129#8, 113#8, 189#8, 245#8, 233#8, 58#8, 102#8, 64#8, 248#8, 159#8, 214#8, 185#8, 247#8, 62#8,
  108#8, 147#8, 153#8, 227#8, 70#8, 67#8, 161#8, 159#8, 204#8, 160#8, 163#8, 101#8, 32#8, 243#8, 58#8, 121#8, 176#8, 147#8, 67#8, 250#8, 217#8, 71#8, 211#8, 26#8,
  245#8, 61#8, 235#8, 27#8, 140#8, 166#8, 119#8, 154#8, 249#8, 152#8, 239#8, 48#8, 104#8, 244#8, 167#8, 83#8, 174#8, 169#8, 143#8, 126#8, 200#8, 108#8, 76#8, 102#8,
  63#8, 117#8, 52#8, 81#8, 71#8, 147#8, 210#8, 92#8, 157#8, 93#8, 60#8, 12#8, 56#8, 14#8, 241#8, 171#8, 215#8, 168#8, 179#8, 41#8, 83#8, 81#8, 165#8, 88#8,
  66#8, 169#8, 36#8, 29#8, 140#8, 217#8, 224#8, 96#8, 100#8, 245#8, 149#8, 205#8, 246#8, 75#8, 20#8, 4#8, 253#8, 62#8, 221#8, 171#8, 157#8, 229#8, 132#8, 129#8,
  122#8, 125#8, 97#8, 129#8, 81#8, 32#8, 122#8, 38#8, 226#8, 44#8, 231#8, 123#8, 94#8, 95#8, 159#8, 116#8, 202#8, 183#8, 254#8, 200#8, 118#8, 154#8, 228#8, 211#8,
  234#8, 148#8, 159#8, 232#8, 241#8, 156#8, 236#8, 31#8, 145#8, 158#8, 196#8, 222#8, 199#8, 115#8, 111#8, 216#8, 163#8, 211#8, 75#8, 219#8, 19#8, 46#8, 74#8, 140#8,
  87#8, 192#8, 206#8, 240#8, 84#8, 184#8, 65#8, 219#8, 166#8, 189#8, 176#8, 250#8, 46#8, 244#8, 38#8, 43#8, 176#8, 119#8, 7#8, 157#8, 247#8, 181#8, 254#8, 45#8,
  128#8, 233#8, 223#8, 222#8, 236#8, 238#8, 103#8, 228#8, 229#8, 123#8, 120#8, 91#8, 165#8, 98#8, 223#8, 123#8, 225#8, 227#8, 78#8, 32#8, 88#8, 110#8, 115#8, 95#8,
  80#8, 80#8, 63#8, 119#8, 54#8, 207#8, 107#8, 212#8, 204#8, 93#8, 126#8, 204#8, 228#8, 159#8, 244#8, 83#8, 233#8, 16#8, 210#8, 252#8, 165#8, 142#8, 244#8, 124#8,
  192#8, 197#8, 6#8, 117#8, 185#8, 61#8, 73#8, 126#8, 171#8, 219#8, 209#8, 246#8, 183#8, 127#8, 233#8, 120#8, 74#8, 7#8, 31#8, 148#8, 47#8, 59#8, 29#8, 251#8,
  238#8, 42#8, 179#8, 1#8, 149#8, 106#8, 210#8, 97#8, 32#8, 201#8, 213#8, 78#8, 250#8, 36#8, 97#8, 48#8, 84#8, 185#8, 72#8, 186#8, 186#8, 3#8, 123#8, 201#8,
  136#8, 181#8, 229#8, 194#8, 141#8, 49#8, 107#8, 210#8, 177#8, 237#8, 47#8, 221#8, 55#8, 249#8, 227#8, 179#8, 91#8, 253#8, 97#8, 83#8, 9#8, 164#8, 234#8, 244#8,
  124#8, 33#8, 46#8, 29#8, 33#8, 156#8, 229#8, 7#8, 1#8, 70#8, 145#8, 99#8, 249#8, 161#8, 90#8, 126#8, 223#8, 64#8, 71#8, 190#8, 59#8, 123#8, 236#8, 79#8,
  70#8, 48#8, 103#8, 249#8, 193#8, 19#8, 249#8, 93#8, 16#8, 205#8, 85#8, 178#8, 157#8, 171#8, 102#8, 51#8, 239#8, 160#8, 218#8, 99#8, 105#8, 17#8, 128#8, 230#8,
  41#8, 222#8, 178#8, 235#8, 114#8, 62#8, 61#8, 48#8, 160#8, 199#8, 81#8, 223#8, 122#8, 189#8, 207#8, 145#8, 1#8, 160#8, 28#8, 60#8, 201#8, 151#8, 168#8, 91#8,
  223#8, 60#8, 59#8, 12#8, 37#8, 79#8, 247#8, 93#8, 222#8, 235#8, 217#8, 155#8, 239#8, 118#8, 132#8, 247#8, 221#8, 222#8, 117#8, 198#8, 211#8, 180#8, 1#8, 37#8,
  53#8, 17#8, 34#8, 22#8, 32#8, 106#8, 160#8, 202#8, 137#8, 163#8, 53#8, 122#8, 221#8, 173#8, 97#8, 42#8, 72#8, 220#8, 140#8, 91#8, 157#8, 174#8, 165#8, 7#8,
  6#8, 209#8, 96#8, 165#8, 210#8, 28#8, 159#8, 14#8, 237#8, 200#8, 82#8, 113#8, 225#8, 105#8, 77#8, 104#8, 213#8, 227#8, 125#8, 222#8, 188#8, 11#8, 28#8, 156#8,
  54#8, 139#8, 233#8, 89#8, 116#8, 144#8, 10#8, 140#8, 76#8, 234#8, 92#8, 99#8, 106#8, 50#8, 5#8, 226#8, 129#8, 156#8, 147#8, 230#8, 205#8, 143#8, 182#8, 174#8,
  227#8, 173#8, 211#8, 88#8, 157#8, 238#8, 166#8, 239#8, 168#8, 71#8, 34#8, 95#8, 129#8, 176#8, 203#8, 20#8, 109#8, 83#8, 32#8, 156#8, 124#8, 180#8, 189#8, 206#8,
  193#8, 102#8, 178#8, 30#8, 21#8, 24#8, 198#8, 158#8, 74#8, 47#8, 220#8, 161#8, 0#8, 42#8, 220#8, 163#8, 101#8, 208#8, 152#8, 79#8, 119#8, 115#8, 29#8, 115#8,
  96#8, 246#8, 118#8, 171#8, 171#8, 58#8, 247#8, 71#8, 0#8, 128#8, 121#8, 141#8, 184#8, 46#8, 126#8, 209#8, 187#8, 173#8, 246#8, 147#8, 167#8, 147#8, 174#8, 167#8,
  5#8, 88#8, 219#8, 117#8, 117#8, 218#8, 84#8, 75#8, 94#8, 227#8, 166#8, 37#8, 121#8, 116#8, 81#8, 141#8, 141#8, 76#8, 6#8, 15#8, 78#8, 173#8, 197#8, 252#8,
  94#8, 24#8, 88#8, 106#8, 242#8, 36#8, 90#8, 188#8, 48#8, 104#8, 164#8, 179#8, 57#8, 249#8, 62#8, 206#8, 181#8, 51#8, 71#8, 48#8, 97#8, 231#8, 34#8, 119#8,
  108#8, 200#8, 108#8, 193#8, 154#8, 156#8, 157#8, 247#8, 211#8, 70#8, 61#8, 9#8, 188#8, 147#8, 252#8, 198#8, 35#8, 201#8, 39#8, 95#8, 201#8, 215#8, 250#8, 240#8,
  103#8, 131#8, 95#8, 184#8, 65#8, 252#8, 182#8, 26#8, 246#8, 129#8, 139#8, 186#8, 234#8, 67#8, 73#8, 34#8, 199#8, 16#8, 103#8, 14#8, 7#8, 14#8, 195#8
]

def emuKeygenImage : Image := ⟨vmKgCode, vmKgData⟩

theorem emuKeygen_byteSize : emuKeygenImage.byteSize = 2863 := by decide +kernel
theorem emuKeygen_codeLen : vmKgCode.length = 164 := by decide +kernel
theorem emuKeygen_dataLen : vmKgData.length = 2207 := by decide +kernel
theorem emuKeygen_dataBase : dataBase emuKeygenImage = 0xfff760 := by decide +kernel
/-- The final halfword has a zero high byte, which the loader supplies. -/
theorem vmKgData_tail (s : MachineState) :
    s.writeBytesAsWords 0xfffff0#64 (vmKgData.drop 2192) =
      s.writeBytesAsWords 0xfffff0#64 kgData := by
  have h : vmKgData.drop 2192 = kgData.take 15 := by decide +kernel
  rw [h]
  simp only [kgData, List.take, List.drop, MachineState.writeBytesAsWords]
  rfl

abbrev PV (i : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * i)

abbrev PC_BOOT_LOOP : Word := PV 4
abbrev PC_LZ_CP : Word := PV 20
abbrev PC_BOOT_LIT : Word := PV 28
abbrev PC_L_RS1_CHK : Word := PV 35
abbrev PC_L_RS1_ST : Word := PV 37
abbrev PC_L_RS2 : Word := PV 38
abbrev PC_L_IMM : Word := PV 42
abbrev PC_L_SCALE : Word := PV 52
abbrev PC_L_NEXT : Word := PV 56
abbrev PC_READ_BIT : Word := PV 58
abbrev PC_RBIT_OK : Word := PV 62
abbrev PC_READ_BITS : Word := PV 68
abbrev PC_RB_LP : Word := PV 69
abbrev PC_HUFF_REG : Word := PV 73
abbrev PC_HUFF_DEC : Word := PV 74
abbrev PC_HD_LP : Word := PV 76
abbrev PC_HD_HIT : Word := PV 82
abbrev PC_HD_RET : Word := PV 87
abbrev PC_BOOT_DONE : Word := PV 88
abbrev PC_ZERO_BLOB : Word := PV 91
abbrev PC_VM_FETCH : Word := PV 96
abbrev PC_VM_DISP : Word := PV 110
abbrev PC_HANDLERS_BASE : Word := PV 114
abbrev PC_H_JAL : Word := PV 114
abbrev PC_VM_BR_TAKEN : Word := PV 116
abbrev PC_VM_WB : Word := PV 117
abbrev PC_H_ADD : Word := PV 121
abbrev PC_H_SUB : Word := PV 123
abbrev PC_H_SLL : Word := PV 125
abbrev PC_H_SRL : Word := PV 127
abbrev PC_H_OR : Word := PV 129
abbrev PC_H_AND : Word := PV 131
abbrev PC_H_XOR : Word := PV 133
abbrev PC_H_SLTU : Word := PV 135
abbrev PC_H_MUL : Word := PV 137
abbrev PC_H_MULHU : Word := PV 139
abbrev PC_H_DIVU : Word := PV 141
abbrev PC_H_REMU : Word := PV 143
abbrev PC_H_LD : Word := PV 145
abbrev PC_H_LWU : Word := PV 147
abbrev PC_H_SD : Word := PV 149
abbrev PC_H_SW : Word := PV 150
abbrev PC_H_BGEU : Word := PV 152
abbrev PC_H_BEQ : Word := PV 153
abbrev PC_H_BNE : Word := PV 155
abbrev PC_H_BLTU : Word := PV 156
abbrev PC_H_JALR : Word := PV 158
abbrev PC_H_ECALL : Word := PV 160
abbrev PC_H_HASH_POST : Word := PV 163

abbrev MAX_HLEN : Nat := 9
abbrev VM_DATA_BASE : Nat := 0xfff760
abbrev OFF_T_TAG : Nat := 0
abbrev OFF_T_REG : Nat := 9
abbrev OFF_T_IMM : Nat := 48
abbrev OFF_TAG_INFO : Nat := 76
abbrev OFF_BS : Nat := 201
abbrev N_UOPS : Nat := 1123
abbrev KG_BLOB_PAD : Nat := 2192
abbrev KG_BLOB_DWORDS : Nat := 274

def kgUops64 : List (BitVec 64) := [
  0x000002d000000000#64, 0x0000050000000800#64, 0x000000000000601d#64, 0x000000000000681d#64, 0x000000000000701d#64, 0x000000000000781d#64, 0x000000000000801d#64, 0x000000000000881d#64,
  0x000000140050009c#64, 0x000500000000281d#64, 0x000000400028607c#64, 0x000000480028687c#64, 0x000000600028787c#64, 0x000000680028807c#64, 0x000000010000501d#64, 0x000000160050502d#64,
  0x000000190050501d#64, 0x000000090050502d#64, 0x000000000000581d#64, 0x0000028000000800#64, 0x000000050000a81d#64, 0x000000100050707c#64, 0x0000001300707035#64, 0x0000001300787835#64,
  0x00000000a8686874#64, 0x00000000a8808074#64, 0x000000007870701c#64, 0x000000008068681c#64, 0x000000010068682d#64, 0x000000006870701c#64, 0x00000000a870a074#64, 0x000000000050307c#64,
  0x000000010000881d#64, 0x0000000b0088882d#64, 0x000000008830301c#64, 0x000000160088882d#64, 0x000000020000781d#64, 0x000000003050008c#64, 0x000000000060387c#64, 0x000000103850008c#64,
  0x000000080060387c#64, 0x000000183850008c#64, 0x000000100060387c#64, 0x000000203850008c#64, 0x000000180060387c#64, 0x000000283850008c#64, 0x00000000585000b8#64, 0x000000008830301c#64,
  0xffffffff0078781d#64, 0xffffffcc007800a4#64, 0x000000000060687c#64, 0x000000080060707c#64, 0x000000100060807c#64, 0x000000180060887c#64, 0x000000008068681c#64, 0x0000000080683054#64,
  0x000000008870701c#64, 0x0000000088707854#64, 0x000000003070701c#64, 0x0000000030703054#64, 0x000000003078781c#64, 0x00000000a878785c#64, 0x00000000a8683064#64, 0x00000000a868685c#64,
  0x00000000a8703864#64, 0x00000000a870705c#64, 0x000000003878781c#64, 0x000000003070701c#64, 0x0000000030703054#64, 0x000000003078781c#64, 0x00000000a078781c#64, 0x000000007868681c#64,
  0x0000000078683054#64, 0x000000003070701c#64, 0x0000000030703054#64, 0x000000003068681c#64, 0x0000000070683044#64, 0x000000010030301d#64, 0x00000008003000a4#64, 0x000000000000681d#64,
  0x000000000000701d#64, 0x000000206800008c#64, 0x000000287000008c#64, 0x000000010000281d#64, 0x000000000000501d#64, 0x00000000585000b8#64, 0x000000180048287c#64, 0xffffffe8002800a4#64,
  0x000000585098008c#64, 0xfffff95000000000#64, 0x000000680010487c#64, 0x000000180048287c#64, 0xffffffd8002800a4#64, 0xfffffa1400000000#64, 0x000000680010487c#64, 0x000000180048287c#64,
  0xffffffcc002800a4#64, 0xfffff98c00000000#64, 0x000000180048287c#64, 0xffffffc4002800a4#64, 0x000000680048307c#64, 0xfffffd2400000000#64, 0x000000390000303d#64, 0x000000080030302d#64,
  0x0000001000b8382d#64, 0x000000003830303c#64, 0x000000003050008c#64, 0x000000000060387c#64, 0x000000103850008c#64, 0x000000080060387c#64, 0x000000183850008c#64, 0x000000100060387c#64,
  0x000000203850008c#64, 0x000000180060387c#64, 0x000000283850008c#64, 0x000000300050008c#64, 0x000000380050008c#64, 0x00000000585000b8#64, 0x000000000008e01d#64, 0x0000024c00000800#64,
  0x0000003800583035#64, 0x000000370030302d#64, 0x000000090058582d#64, 0x0000000900585835#64, 0x000000003058583c#64, 0x0000000000e000b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64,
  0x00000000000800b0#64, 0x00000000000800b0#64, 0x000000000010501d#64, 0xffffff700010101d#64, 0x000000000810008c#64, 0x000000685010008c#64, 0x000000000050481d#64, 0x0000000000b0981d#64,
  0x000000000000901d#64, 0x000000000050a07c#64, 0x000000080050a87c#64, 0x000000100050b87c#64, 0x001100000000b01d#64, 0x000000010000401d#64, 0x0000002000b0c01d#64, 0xfffff90000000000#64,
  0x000000050040282d#64, 0x0000000028b0c01c#64, 0x0000000000c0c87c#64, 0x0000003ca0400098#64, 0x000000100048307c#64, 0x0000011030c80098#64, 0x0000001800c0387c#64, 0x00000018003800a4#64,
  0x0000000800c0287c#64, 0x0000000100282845#64, 0x000000010040402d#64, 0x000000002840401c#64, 0x000000400048481d#64, 0xfffff8e800000000#64, 0x0000013400000800#64, 0x000000010000301d#64,
  0x000000203040009c#64, 0x0000015c00000800#64, 0xfffff93c00000000#64, 0x000000d8a8c80098#64, 0xfffffe7000000800#64, 0xfffffed000000800#64, 0xffffffff00c8501d#64, 0x000001a400000800#64,
  0xfffff90000000000#64, 0xfffff80000000000#64, 0x000000785898008c#64, 0x000000020000401d#64, 0x000000020000d81d#64, 0x00000008d84000a4#64, 0x0000000100d8d82d#64, 0x000000400048481d#64,
  0x000000050040282d#64, 0x00000000b028281c#64, 0x000000000028c87c#64, 0xfffffffc00000800#64, 0x00000094008800a4#64, 0x000000010040401d#64, 0x0000000100a0282d#64, 0xffffffd4284000a8#64,
  0xfffff82000000000#64, 0x000000020000401d#64, 0x000000020000d81d#64, 0x00000008d84000a4#64, 0x0000000100d8d82d#64, 0x000000400048481d#64, 0xfffffde400000800#64, 0x000000050040282d#64,
  0x000000002898f81c#64, 0x0000001800f8387c#64, 0x000000010038e02d#64, 0x0000000038e0e01c#64, 0x0000000300e0e02d#64, 0x0000000068e0e01c#64, 0x0000000000e0707c#64, 0x0000000800e0787c#64,
  0x0000001000e0807c#64, 0x0000000070f8008c#64, 0x0000000878f8008c#64, 0x0000001000f8008c#64, 0x00000020a0400098#64, 0x000000060040282d#64, 0x000000009828281c#64, 0x000000300080302d#64,
  0x0000003000303035#64, 0x000000183028008c#64, 0x000000200080302d#64, 0x0000003000303035#64, 0x000000383028008c#64, 0x000000010040401d#64, 0x0000000100a0282d#64, 0xffffff8c284000a8#64,
  0x000000010000501d#64, 0xfffffda800000000#64, 0xfffff81000000000#64, 0x000000010000401d#64, 0x0000000ca0400098#64, 0x000000010040402d#64, 0x000000400048481d#64, 0xfffffa1800000000#64,
  0x000000050040282d#64, 0x0000000028b0c01c#64, 0x0000000000c0c87c#64, 0x0000000ca8c80098#64, 0xfffffe7000000800#64, 0xfffffed000000800#64, 0xfffffa3400000000#64, 0x00000008c8c0008c#64,
  0x001300000000281d#64, 0x000000000000d01d#64, 0x00000000d028008c#64, 0x000000080028281d#64, 0x0000000100d0d01d#64, 0xfffffff0c8d000a8#64, 0xfffffc7c00000000#64, 0x000000050040282d#64,
  0x0000000028b0c01c#64, 0x0000000000c0c87c#64, 0x000000100048287c#64, 0x0000006828c80098#64, 0x0000001800c0387c#64, 0x00000050003800a4#64, 0x0000000800c0287c#64, 0x000000060040302d#64,
  0x00000000b030301c#64, 0x000000080030387c#64, 0x000000280030e07c#64, 0x0000000038e0e81c#64, 0x00000044e8280098#64, 0x0000000100285035#64, 0x0000000100283045#64, 0x000000040030009c#64,
  0x0000000000e0381d#64, 0x0000000c385000a8#64, 0x000000010028281d#64, 0x0000000828c0008c#64, 0xfffffa7000000000#64, 0x000000010040402d#64, 0x000000003040401c#64, 0x000000400048481d#64,
  0x000001a400000800#64, 0xfffffa7000000000#64, 0x0000013400000800#64, 0x0000015c00000800#64, 0xfffffed000000800#64, 0xfffffa7000000000#64, 0x00000008c8c0008c#64, 0x000000060040282d#64,
  0x00000000b028281c#64, 0x000000000028287c#64, 0x001180000000301d#64, 0x000000030028282d#64, 0x000000003028281c#64, 0x000000000030008c#64, 0x000000080030301d#64, 0xfffffff4283000a8#64,
  0xfffffde400000800#64, 0x0000000000c8281d#64, 0x0000000100c8302d#64, 0x00000000c830301c#64, 0x000000030030302d#64, 0x000000006830301c#64, 0x001180000000f81d#64, 0x001720000000f01d#64,
  0x0000000300c8382d#64, 0x0000000038f0f01c#64, 0x0000002c0028009c#64, 0xffffffe80030301d#64, 0xfffffff800f0f01d#64, 0x000000100030387c#64, 0x000000300038e02d#64, 0x0000002d00e0e035#64,
  0x00000000f8e0e01c#64, 0x0000000000e0e87c#64, 0x00000000e8f0008c#64, 0x0000000028e0008c#64, 0xffffffff0028281d#64, 0xfffffb3000000000#64, 0x000000000000d01d#64, 0x000000680048307c#64,
  0x000000010040282d#64, 0x000000003028282c#64, 0x000000780048307c#64, 0x000000003028281c#64, 0x000000000028d87c#64, 0x0000002000d8d82d#64, 0x0000002000d8d835#64, 0x000000f400d8009c#64,
  0x000000010000701d#64, 0xffffff8c00000800#64, 0xffffffff00d8501d#64, 0x000000000000581d#64, 0xfffffdf800000800#64, 0x0000000000b8f81d#64, 0x000000010040282d#64, 0x00000004a0280098#64,
  0x000000580048f87c#64, 0x000000000050f07c#64, 0x00000000f8f0f044#64, 0x0000000300f0f02d#64, 0x000000010028283d#64, 0x000000680048307c#64, 0x000000003028282c#64, 0x000000780048307c#64,
  0x000000003028281c#64, 0x00000000f028281c#64, 0x000000000028287c#64, 0x000000200028282d#64, 0x0000002000282835#64, 0x000000702810008c#64, 0x000000700010387c#64, 0x0000006c0038009c#64,
  0x000000100048287c#64, 0x0000006428d0009c#64, 0xffffffff00d8501d#64, 0xffffffff0038581d#64, 0x000000100058302d#64, 0x000000005030303c#64, 0x000000803010008c#64, 0x000000030058282d#64,
  0x001240000000301d#64, 0x000000003028281c#64, 0x000000000028287c#64, 0xfffffdf800000800#64, 0x000000100058307c#64, 0x0000003000303035#64, 0x000000703010008c#64, 0xffffffff0028301d#64,
  0x00000010002800a4#64, 0xfffffe3400000800#64, 0x000000800010607c#64, 0xfffffed000000800#64, 0xffffffff00c8301d#64, 0x001300000000281d#64, 0x0000000300d0382d#64, 0x000000003828281c#64,
  0x000000003028008c#64, 0x0000000100d0d01d#64, 0xfffffbe000000000#64, 0x000000000000701d#64, 0xffffff8c00000800#64, 0x000000100048287c#64, 0x0000001828d0009c#64, 0xffffffff00d8501d#64,
  0x000000000000581d#64, 0xfffffdf800000800#64, 0x000000100050d87c#64, 0x0000003000d8d835#64, 0xfffffb8400000000#64, 0xfffffffc00000800#64, 0xfffffde400000800#64, 0x0000000000b8f81d#64,
  0x00000004a0400098#64, 0x000000180048f87c#64, 0x0000000100402845#64, 0x0000000028f8f85c#64, 0x000000280048307c#64, 0x000000003040282c#64, 0x000000380048307c#64, 0x000000003028281c#64,
  0x0000000300f8302d#64, 0x000000002830301c#64, 0x000000000028008c#64, 0x000000080028281d#64, 0xfffffff428300098#64, 0x000000300000701d#64, 0x000000380048787c#64, 0x001300000000581d#64,
  0x0000000300d0602d#64, 0x000000005860601c#64, 0x0000002c60580098#64, 0x000000000058507c#64, 0x000000080058581d#64, 0x000000010050282d#64, 0x000000005028281c#64, 0x000000030028282d#64,
  0x000000006828281c#64, 0x000000100028287c#64, 0x0000003000282835#64, 0xffffffd8002800a4#64, 0xffffff0800000800#64, 0xfffffcd000000000#64, 0x0000000100402845#64, 0x000000010040401d#64,
  0xfffffd0c0028009c#64, 0xffffffff0040401d#64, 0x0000000100404035#64, 0xffffffc00048481d#64, 0x000000010000281d#64, 0xfffffd44284000a4#64, 0xfffff83000000000#64, 0x000000010040282d#64,
  0x000000003028282c#64, 0x000000780048307c#64, 0x000000003028281c#64, 0x000000000028d87c#64, 0x0000002000d8d82d#64, 0x0000002000d8d835#64, 0x000000000000501d#64, 0x0000006000d8009c#64,
  0xffffffff00d8501d#64, 0x000000000000581d#64, 0xfffffdf800000800#64, 0x000000000050f07c#64, 0x000000580048f87c#64, 0x00000000f8f0f044#64, 0x0000000300f0f02d#64, 0x000000030000281d#64,
  0x000000680048307c#64, 0x000000003028282c#64, 0x000000780048307c#64, 0x000000003028281c#64, 0x00000000f028281c#64, 0x000000000028287c#64, 0x000000200028282d#64, 0x0000002000282835#64,
  0xffffffff0028581d#64, 0x000000785898008c#64, 0xffffffff00d8301d#64, 0x000000583098008c#64, 0x000000100050d87c#64, 0x0000003000d8d835#64, 0xffffff9c0028009c#64, 0xfffff98800000000#64,
  0x000000000010087c#64, 0x000000900010101d#64, 0x00000000000800b0#64, 0x000000040050282d#64, 0x000010000000301d#64, 0x000000003028281c#64, 0xfffffffd0050301d#64, 0x0000000030c0c034#64,
  0x000005d00028501d#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x000000080048287c#64,
  0x000000004028285c#64, 0x000000000048307c#64, 0x000000003028681c#64, 0x00000000000800b0#64, 0x000000480048e07c#64, 0x000000010040e82d#64, 0x00000000e0e8e85c#64, 0x000000400048307c#64,
  0x0000000030e8e81c#64, 0x000000010050302d#64, 0x000000003050501c#64, 0x000000030050502d#64, 0x00000000e850501c#64, 0x000000010058302d#64, 0x000000003058581c#64, 0x000000030058582d#64,
  0x00000000e858581c#64, 0x00000000e058581c#64, 0x00000000000800b0#64, 0x000000780810008c#64, 0x000000000050607c#64, 0x000000080050687c#64, 0x000000000000701d#64, 0x000000000058787c#64,
  0x000000080058807c#64, 0x000000000000881d#64, 0x000000100040502d#64, 0x000000300048287c#64, 0x000000002850501c#64, 0x000000000090581d#64, 0x0000028000000800#64, 0x0000024c00000800#64,
  0x000000780010087c#64, 0x00000000000800b0#64, 0x000000780810008c#64, 0x000000060040302d#64, 0x000000009830301c#64, 0x000000000030607c#64, 0x000000080030687c#64, 0x000000100030707c#64,
  0x000000200030787c#64, 0x000000280030807c#64, 0x000000300030887c#64, 0x000000300048507c#64, 0x0000001400b800a4#64, 0x000000000090581d#64, 0x0000001100c8302d#64, 0x000000004030301c#64,
  0x000000100030302d#64, 0xfffffec000000000#64, 0x00000000a0403824#64, 0x000000300038382d#64, 0x000000003890583c#64, 0x0000001000c8302d#64, 0x000000003050501c#64, 0x0000028000000800#64,
  0x000000780010087c#64, 0x0000024c00000000#64, 0x000000080048287c#64, 0x000000004028285c#64, 0x000000000048307c#64, 0x000000003028681c#64, 0x0000000100c8282d#64, 0x00000000c828281c#64,
  0x000000030028282d#64, 0x000000006828281c#64, 0x000000005028008c#64, 0x000000085828008c#64, 0x000000106028008c#64, 0x0000000100c8c81d#64, 0x00000000c8c0008c#64, 0x00000000000800b0#64,
  0x000000010050282d#64, 0x000000005028281c#64, 0x000000030028282d#64, 0x000000006828281c#64, 0x000000000028f07c#64, 0x00000000f8f0f044#64, 0x0000000300f0f02d#64, 0x000000280048307c#64,
  0x000000003040302c#64, 0x000000007830301c#64, 0x00000000f030301c#64, 0x000000010050501d#64, 0x000000200050e82d#64, 0x000000000030387c#64, 0x0000000c003800a4#64, 0x0000000050e8383c#64,
  0x000000003830008c#64, 0x00000000000800b0#64, 0x000000200038e035#64, 0xffffffff00e0e01d#64, 0x0000000100e0282d#64, 0x00000000e028281c#64, 0x000000030028282d#64, 0x000000006828281c#64,
  0x000000007050502c#64, 0x000000100028e07c#64, 0x0000000050e0e03c#64, 0x00000010e028008c#64, 0x000000200038382d#64, 0x0000002000383835#64, 0x00000000e838383c#64, 0x000000003830008c#64,
  0x00000000000800b0#64, 0x000000780810008c#64, 0xfffffde400000800#64, 0x000000780010087c#64, 0x001180000000281d#64, 0x0000000300d8302d#64, 0x000000003028281c#64, 0xfffffff80028287c#64,
  0x001240000000f81d#64, 0x0000000070007024#64, 0x000000440028009c#64, 0xffffffff0028301d#64, 0x000000010030382d#64, 0x000000003038381c#64, 0x000000030038382d#64, 0x000000006838381c#64,
  0x000000100038387c#64, 0x000000200038e02d#64, 0x0000003000e0e035#64, 0x0000000300e0e02d#64, 0x00000000f8e0e01c#64, 0x000000007028e844#64, 0x00000000e8e0008c#64, 0x001720000000281d#64,
  0x000000030030302d#64, 0x000000003028281c#64, 0x000000000028287c#64, 0xffffffb000000000#64, 0x00000000000800b0#64, 0x000000780810008c#64, 0xfffffde400000800#64, 0x000000780010087c#64,
  0x000000000000881d#64, 0x001460000000501d#64, 0x0058c0000000581d#64, 0x0000000300c8602d#64, 0x000001140060009c#64, 0x000000000050281d#64, 0x000000006050301c#64, 0x000000006828008c#64,
  0x000000180068681d#64, 0x000000080028281d#64, 0xfffffff0302800a8#64, 0x000000080000701d#64, 0x0000009860700098#64, 0x000000000000281d#64, 0x000000007028781c#64, 0x00000004607800a8#64,
  0x000000000060781d#64, 0x000000007078801c#64, 0x00000004608000a8#64, 0x000000000060801d#64, 0x000000005028301c#64, 0x000000002858e01c#64, 0x000000000080281d#64, 0x000000008058681c#64,
  0x000000007850381c#64, 0x000000000038781d#64, 0x000000005080801c#64, 0x000000000030e87c#64, 0x000000000038f07c#64, 0x0000002c78300098#64, 0x0000001c80380098#64, 0x0000000000e8887c#64,
  0x0000000000f0f87c#64, 0x00000010f88800a8#64, 0x00000018f88800a4#64, 0x0000000800e8887c#64, 0x0000000800f0f87c#64, 0x0000000c88f800a8#64, 0x00000000e8e0008c#64, 0x000000080030301d#64,
  0x000000b400000000#64, 0x00000000f0e0008c#64, 0x000000080038381d#64, 0x0000000800e0e01d#64, 0xffffffb868e000a8#64, 0xffffff80602800a8#64, 0x000000000050281d#64, 0x000000000058501d#64,
  0x000000000028581d#64, 0x000000010070702d#64, 0x0000003800000000#64, 0x000000000000881d#64, 0x000000005060601c#64, 0xfffffff80060601d#64, 0x000000010000f81d#64, 0x0000003000f8f82d#64,
  0x0000004460500098#64, 0x000000000050e87c#64, 0x000000080050f07c#64, 0x000000080050501d#64, 0x0000000000e8287c#64, 0x0000000000f0307c#64, 0xffffffe4302800a4#64, 0x0000000800e8287c#64,
  0x0000000800f0307c#64, 0xffffffd8302800a4#64, 0x000000010000881d#64, 0x0000001000e8287c#64, 0x00000000f828283c#64, 0x0000001028e8008c#64, 0x0000001000f0287c#64, 0x00000000f828283c#64,
  0x0000001028f0008c#64, 0x000000e800000000#64, 0x00000000000800b0#64, 0x0000001000c0507c#64, 0x0000001800c0587c#64, 0xffffffff0058581d#64, 0x0000000800c0287c#64, 0x0000000100282845#64,
  0x0000000c002800a4#64, 0x000000000050301d#64, 0x000000000058501d#64, 0x000000000030581d#64, 0x00000000000800b0#64, 0x000000880810008c#64, 0x000000100058302d#64, 0x000000005030303c#64,
  0x000000803010008c#64, 0xfffffdf800000800#64, 0x0000000800c0287c#64, 0x0000000100282845#64, 0x000000000058301d#64, 0x00000004002800a4#64, 0x000000000050301d#64, 0x000000100030307c#64,
  0x000000100030302d#64, 0x0000003000303035#64, 0x0000001830c0008c#64, 0xfffffe3400000800#64, 0x000000800010607c#64, 0x000000880010087c#64, 0x00000000000800b0#64, 0x000000880810008c#64,
  0x000000705010008c#64, 0xfffffde400000800#64, 0x0000000000b8f81d#64, 0x00000004a0400098#64, 0x000000180048f87c#64, 0x000000200000701d#64, 0x000000200048787c#64, 0xffffff0800000800#64,
  0x000000010040284d#64, 0x000000280048307c#64, 0x000000003028282c#64, 0x000000007828281c#64, 0x00000000f028281c#64, 0x000000000028287c#64, 0x000000200028282d#64, 0x0000002000282835#64,
  0x000000700010387c#64, 0x0000000100404035#64, 0xffffffc00048481d#64, 0x000000050040302d#64, 0x0000000030b0c01c#64, 0x0000000800c0307c#64, 0x000000010030301d#64, 0x0000000830c0008c#64,
  0x0000001038c0008c#64, 0x0000001828c0008c#64, 0x0000000000c0c87c#64, 0x000000880010087c#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64,
  0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64, 0x00000000000800b0#64,
  0x00000000000800b0#64, 0x000000870000381d#64, 0x000010000000281d#64, 0x000000400028281d#64, 0x000000000028507c#64, 0x000000080028587c#64, 0x000000100028307c#64, 0x0000000038303074#64,
  0x000000080058582d#64, 0x0000000800585835#64, 0x000000380030302d#64, 0x000000003058583c#64, 0x000000000000601d#64, 0x00000000000800b0#64, 0x000010000000301d#64, 0x000000010088382d#64,
  0x000000007038383c#64, 0x000000280038382d#64, 0x000000005038383c#64, 0x000000003830008c#64, 0x000000085830008c#64, 0x000000106030008c#64, 0x000000186830008c#64, 0x000000207830008c#64,
  0x000000288030008c#64, 0x000000300030008c#64, 0x000000380030008c#64, 0x000000000000281d#64, 0x000000000030501d#64, 0x000000400000581d#64, 0x000010000000601d#64, 0x000000400060601d#64,
  0x00000000585000b8#64, 0x00000000000800b0#64, 0x000000ce0000281d#64, 0xfffffd902810008c#64, 0x0000000c0000601d#64, 0xfffffd986010008c#64, 0x000010000000181d#64, 0x001900000000f81d#64,
  0xffdb80000000e01d#64, 0x000000300000701d#64, 0x000000010000581d#64, 0x000000010000f01d#64, 0x000000090000401d#64, 0x000100000000e81d#64, 0x700030000000681d#64, 0x000002000068681d#64,
  0xfffffdd00010381d#64, 0x000000070070882d#64, 0x0000000000e0801d#64, 0x0000078400000000#64, 0x000000006850285c#64, 0x0000000068503064#64, 0x000000006858385c#64, 0x000000006858e064#64,
  0x000000006860e85c#64, 0x000000007028281c#64, 0x000000007028f054#64, 0x00000000f030301c#64, 0x000000003830301c#64, 0x000000003830f054#64, 0x000000007830301c#64, 0x000000007830f854#64,
  0x00000000e8e0e01c#64, 0x00000000f0e0e01c#64, 0x00000000f8e0e01c#64, 0x0000000080e0e01c#64, 0x0000000700e0e02d#64, 0x000000390030e835#64, 0x00000000e8e0e03c#64, 0x000000870000f01d#64,
  0x00000000f0e0886c#64, 0x00000000f0e0e074#64, 0x000000010088881d#64, 0x000000070000f81d#64, 0x0000000088f8f85c#64, 0x00000000f828281c#64, 0x00000000f828f854#64, 0x000000070030302d#64,
  0x0000000700303035#64, 0x00000000f830301c#64, 0x000000390030f835#64, 0x00000000f8e0e01c#64, 0x000000070030302d#64, 0x0000000700303035#64, 0x00000000f0e0f854#64, 0x00000000f8888824#64,
  0xffffffff00f8e81d#64, 0x00000000f0e8e844#64, 0x00000000e8e0e024#64, 0x00000000f800f824#64, 0x0000000700f8f845#64, 0x0000003900e0f02d#64, 0x00000000f030303c#64, 0x0000000700e06035#64,
  0x00000000f828f054#64, 0x00000000f8285024#64, 0x00000000f030f854#64, 0x00000000f0305824#64, 0x00000000f8606024#64, 0x00000000000800b0#64, 0xfffffff00010101d#64, 0x000000000810008c#64,
  0x000003200058407c#64, 0x000000000058481d#64, 0x000000000050681d#64, 0x000000000000501d#64, 0x000000000000581d#64, 0x000000000000601d#64, 0x000000000040707c#64, 0x000000080040787c#64,
  0x000000100040807c#64, 0x0000031800000800#64, 0xffffffe00040401d#64, 0xffffffe848400098#64, 0x000000000010087c#64, 0x000000100010101d#64, 0x00000000000800b0#64, 0xfffffff00010101d#64,
  0x000000000810008c#64, 0x0000000000c8981d#64, 0x000040000000901d#64, 0x0000030000c8281d#64, 0x000001a00090481d#64, 0x000000220000301d#64, 0x00000008306000a4#64, 0x0000010000c8281d#64,
  0x000000a00090481d#64, 0x0000032028c8008c#64, 0x000000200028a01d#64, 0x000030000000301d#64, 0x000000100060382d#64, 0x000000003830303c#64, 0x000000010030303d#64, 0x000000080018008c#64,
  0x000000100000387c#64, 0x000000103818008c#64, 0x000000180000387c#64, 0x000000183818008c#64, 0x000000200018008c#64, 0x000000280018008c#64, 0x000000300018008c#64, 0x000000380018008c#64,
  0x000000000090601d#64, 0x000000000018501d#64, 0x000000400000581d#64, 0x000000000000281d#64, 0x000000010000381d#64, 0x0000001c0038382d#64, 0x000000003018008c#64, 0x00000000585000b8#64,
  0x000000003830301c#64, 0x000000200060601d#64, 0xffffffec486000a8#64, 0x000000000000501d#64, 0x000000000000581d#64, 0x000000000000601d#64, 0x000000010000681d#64, 0x000000200068682d#64,
  0x000000000000781d#64, 0x000000000000801d#64, 0xfffffffc0048a81d#64, 0x0000000000a87084#64, 0x0000031800000800#64, 0x0000000088a80090#64, 0xfffffffc00a8a81d#64, 0xffffffec90a80098#64,
  0x000000005098008c#64, 0x000000085898008c#64, 0x000000106098008c#64, 0x000000200098981d#64, 0xffffffb8a09800a8#64, 0x0000041800000000#64, 0xfffffff00010101d#64, 0x000000000810008c#64,
  0x000500000000b01d#64, 0x000000000000b81d#64, 0x000040000000c81d#64, 0x0000020000c8c81d#64, 0x0000000c0000301d#64, 0x0000000030b82874#64, 0x0000000c002800a4#64, 0x0000000030b8606c#64,
  0x0000042400000800#64, 0x000000010000d01d#64, 0x000000000000c01d#64, 0x000007400018008c#64, 0x000007480018008c#64, 0x000000000000d81d#64, 0x000030000000a81d#64, 0x0000001000b8282d#64,
  0x0000000028a8a83c#64, 0x0000000000d0501d#64, 0x0000000100d0d01d#64, 0x0000000000c8581d#64, 0x000003e000000800#64, 0x0000001c00d8682d#64, 0x00000000a868683c#64, 0x000000000000701d#64,
  0x000000000000781d#64, 0x0000002a0000801d#64, 0x000000000000881d#64, 0x0000060400000800#64, 0x0000000400d8282d#64, 0x000000002818301c#64, 0x000006105030008c#64, 0x000006185830008c#64,
  0x00000000d860282c#64, 0x0000000028c0c03c#64, 0x0000000100d8d81d#64, 0x000000160000281d#64, 0xffffffb028d800a8#64, 0x000000160000501d#64, 0xfffffdb400000800#64, 0x0000010000a8303d#64,
  0x0000002800c0382d#64, 0x000000003830303c#64, 0x000000003050008c#64, 0x000000080050008c#64, 0x000000000000281d#64, 0x000000400000581d#64, 0x000000400018601d#64, 0x00000000585000b8#64,
  0xfffff84000000800#64, 0x0000020000b8281d#64, 0x000001380000301d#64, 0x0000000430b800a8#64, 0x0000006400b8281d#64, 0x000000050028282d#64, 0x00000000b028281c#64, 0x000000005028008c#64,
  0x000000085828008c#64, 0x0000000100b8b81d#64, 0x0000019c0000281d#64, 0xffffff2028b800a8#64, 0x000000000010087c#64, 0x000000100010101d#64, 0xfffff8b000000000#64, 0x0000001c00682835#64,
  0x0000000c00683035#64, 0x0000000100303045#64, 0x000000120030381d#64, 0x000000b0382800a8#64, 0x0000004c382800a4#64, 0x000010000000e01d#64, 0x000030000000381d#64, 0x000006000038381d#64,
  0x0000000000c0f01d#64, 0x000000090030e81d#64, 0x0000000300f0f845#64, 0x0000002900f8f82d#64, 0x00000000f838008c#64, 0x000000107038008c#64, 0x0000002000e0881d#64, 0x0000061000e0f87c#64,
  0x00000028f838008c#64, 0x0000000800e0e01d#64, 0x000000080038381d#64, 0xffffffec88e000a4#64, 0x0000000200f0f035#64, 0x000000280038381d#64, 0xffffffff00e8e81d#64, 0xffffffc800e800a4#64,
  0x000000a40080009c#64, 0x000000010028882d#64, 0x000000002888881c#64, 0x000000220088881d#64, 0x0000000078888824#64, 0x000007140000f800#64, 0x000000090030f81d#64, 0x00000000f8885074#64,
  0x000000480000781d#64, 0x000000007850505c#64, 0x00000000f878785c#64, 0x000030000000881d#64, 0x000006080088881d#64, 0x000000008850501c#64, 0xfffffff80050307c#64, 0x0000002800f0f82d#64,
  0x0000000030f8f83c#64, 0x0000000068f8f83c#64, 0x0000074000003000#64, 0x00000004885000a4#64, 0x000000007850501c#64, 0xffffffb80050501d#64, 0xffffffdc008000a4#64, 0x0000070400000000#64,
  0x000000440080009c#64, 0x000000087018008c#64, 0x000000200018008c#64, 0x000000280018008c#64, 0x000000300018008c#64, 0x000000380018008c#64, 0x000007140000f800#64, 0x000000000018501d#64,
  0x00000008007800a4#64, 0x000000040088009c#64, 0x0000008f0000701d#64, 0x0000002800f0f82d#64, 0x0000000068f8f83c#64, 0x0000074000003000#64, 0xfffffff0008000a4#64, 0x0000000000e0501d#64,
  0x0000000000e8581d#64, 0x0000000000f0601d#64, 0x00000000000800b0#64, 0x000000000050e01d#64, 0x000000000058e81d#64, 0x000000000060f01d#64, 0x000000210078382d#64, 0x000000003868683c#64,
  0x000000000000281d#64, 0x000000400000581d#64, 0x000000400018601d#64, 0x000000870000701d#64, 0x0000001b0058382d#64, 0x0000000000f800b0#64, 0x00000000f850008c#64, 0x00000010e050008c#64,
  0x00000018e850008c#64, 0x00000000585000b8#64, 0x000000000060e07c#64, 0x000000080060e87c#64, 0x000000100060f87c#64, 0x0000000070f8f874#64, 0x000000870000701d#64, 0x0000000700e8e82d#64,
  0x0000000700e8e835#64, 0x0000003900f8f02d#64, 0x00000000f0e8e83c#64, 0x0000000700f8f035#64, 0x000000003868681c#64, 0xffffffff0080801d#64, 0x00000000003000b0#64, 0x100000000000081d#64,
  0x00000008004800a4#64, 0x000000000010487c#64, 0x000000080010101d#64, 0x0000001f00485045#64, 0x000000285038008c#64, 0x000000300048302d#64, 0x0000003500303035#64, 0x0000001000484835#64,
  0x000000008830303c#64, 0x000000000000881d#64, 0x000000103038008c#64, 0x000000007030305c#64, 0x000000083038008c#64, 0x000000005830302c#64, 0x0000000030f82824#64, 0x000000002838008c#64,
  0x0000000030f8f81c#64, 0xfffffffd0050281d#64, 0x0000000028f0282c#64, 0xffffffff0028281d#64, 0x000000182838008c#64, 0x000000005850501c#64, 0x0000000050f0502c#64, 0x0000000050e02824#64,
  0x000000202838008c#64, 0x00000038e038008c#64, 0xfffffce000e0781d#64, 0x000000010050502d#64, 0x0000000050e0e01c#64, 0x0000000058e8282c#64, 0x0000000028682824#64, 0x000000302838008c#64,
  0x0000000008686824#64, 0x000000400038381d#64, 0x000000010058581d#64, 0xffffff70405800a4#64, 0xfffffe208038008c#64, 0xffffffd06038008c#64, 0xfffffff87838008c#64, 0x000000300038008c#64,
  0x000000380038008c#64, 0xfffffd800010101d#64, 0xfffff6ac00000000#64
]

/-! ### Functional VM v2.5 boot unpacker specification -/

structure BitSt where
  pos : Nat
  bytes : List Byte
  buf : Nat
  rem : Nat
  deriving DecidableEq, Repr

def readBit (st : BitSt) : Option (Nat × BitSt) :=
  if st.rem = 0 then
    match st.bytes with
    | [] => none
    | b :: bs =>
      let v := b.toNat
      some (v % 2, ⟨st.pos + 1, bs, v / 2, 7⟩)
  else
    some (st.buf % 2, ⟨st.pos, st.bytes, st.buf / 2, st.rem - 1⟩)

def readBitsAux : Nat → Nat → BitSt → Option (Nat × BitSt)
  | 0, acc, st => some (acc, st)
  | k + 1, acc, st => do
    let (b, st') ← readBit st
    readBitsAux k (acc * 2 + b) st'

def readBits (k : Nat) (st : BitSt) : Option (Nat × BitSt) := readBitsAux k 0 st

def huffDecAux (ordOnly : Bool) (syms : List Byte) :
    List Byte → Nat → Nat → BitSt → Option (Nat × BitSt)
  | [], _, _, _ => none
  | c :: cs, code, idx, st => do
    let (b, st') ← readBit st
    let code' := code * 2 + b
    let cnt := c.toNat
    if code' < cnt then
      let ord := idx + code'
      if ordOnly then some (ord, st')
      else do
        let sym ← syms[ord]?
        some (sym.toNat, st')
    else
      huffDecAux ordOnly syms cs (code' - cnt) (idx + cnt) st'

def huffLevels (ordOnly : Bool) : Nat := if ordOnly then 9 else 7

def huffDecMode (ordOnly : Bool) (tbl : List Byte) (st : BitSt) : Option (Nat × BitSt) :=
  huffDecAux ordOnly (tbl.drop 7) (tbl.take (huffLevels ordOnly)) 0 0 st

def huffDec (tbl : List Byte) (st : BitSt) : Option (Nat × BitSt) :=
  huffDecMode false tbl st

def sextNat (v bits : Nat) : Word :=
  let sh : Nat := (64 - bits) % 64
  (BitVec.ofNat 64 v <<< sh).sshiftRight sh

def packUop (op rd8 rs1_8 rs2_8 : Nat) (imm : Word) : Word :=
  let b0 := BitVec.ofNat 64 (op % 256)
  let b1 := BitVec.ofNat 64 (rd8 % 256) <<< 8
  let b2 := BitVec.ofNat 64 (rs1_8 % 256) <<< 16
  let b3 := BitVec.ofNat 64 (rs2_8 % 256) <<< 24
  let hi := (imm.truncate 32).zeroExtend 64 <<< 32
  b0 ||| b1 ||| b2 ||| b3 ||| hi

def vmImmediate (tImm : List Byte) (st : BitSt) : Option (Word × BitSt) := do
  let (sym, st') ← huffDec tImm st
  if 128 ≤ sym then
    let w := sym - 128
    if w = 0 ∨ 21 ≤ w then none
    else do
      let (raw, st'') ← readBits w st'
      some (sextNat raw w, st'')
  else
    some ((BitVec.ofNat 8 sym).signExtend 64, st')

def lzBias (op fl : Nat) : Word :=
  let f := (BitVec.ofNat 8 fl).signExtend 64
  ((f &&& 48#64) <<< ((31#64 : Word).toNat % 64)) |||
  ((f &&& 64#64) <<< ((BitVec.ofNat 64 op ).toNat % 64))

def lzCopyAux (bias : Word) (dist : Nat) : Nat → List Word → Option (List Word)
  | 0, acc => some acc
  | k + 1, acc => do
    let w ← acc[dist - 1]?
    lzCopyAux bias dist k ((w + bias) :: acc)

def immShiftAmt (fl : Nat) : Nat :=
  (0x2030c000 >>> (fl &&& 28)) % 64

def huffDecReg (tReg : List Byte) (acc : List Word) (st : BitSt) : Option (Nat × BitSt) := do
  let (sym, st') ← huffDec tReg st
  if sym = 249 then
    match acc with
    | [] => none
    | prev :: _ => some ((prev.extractLsb' 8 8).toNat, st')
  else some (sym, st')

def vmDecodeAux (tTag tReg tImm tagInfo : List Byte) :
    Nat → Nat → BitSt → List Word → Option (List Word × BitSt)
  | _, 0, st, acc => some (acc.reverse, st)
  | 0, _ + 1, _, _ => none
  | fuel + 1, rem + 1, st, acc => do
    let (tag, st1) ← huffDecMode true tTag st
    let opB ← tagInfo[2 * tag]?
    let flB ← tagInfo[2 * tag + 1]?
    let op := opB.toNat
    let fl := flB.toNat
    if fl &&& 128 != 0 then
      let db := fl &&& 15
      let ln := if fl &&& 64 == 0 then op else 1
      if db == 0 ∨ ln == 0 ∨ ln > rem + 1 ∨ (fl &&& 64 != 0 && decide (58 ≤ op)) then none
      else do
        let (d0, st2) ← readBits db st1
        let dist := d0 + 1
        let acc' ← lzCopyAux (lzBias op fl) dist ln acc
        vmDecodeAux tTag tReg tImm tagInfo fuel (rem + 1 - ln) st2 acc'
    else
      let (rd8, st2) ← if fl &&& 32 != 0 then huffDecReg tReg acc st1 else some (0, st1)
      let (rs1_8, st3) ←
        if fl &&& 32 != 0 && fl &&& 2 != 0 then some (rd8, st2)
        else if fl &&& 1 != 0 then huffDecReg tReg acc st2
        else some (0, st2)
      let (rs2_8, st4) ← if fl &&& 64 != 0 then huffDecReg tReg acc st3 else some (0, st3)
      let (immW, st8) ←
        if fl &&& 28 == 0 then some (0#64, st4)
        else do
          let (w0, st7) ← vmImmediate tImm st4
          some (w0 <<< immShiftAmt fl, st7)
      let u := packUop op rd8 rs1_8 rs2_8 immW
      vmDecodeAux tTag tReg tImm tagInfo fuel rem st8 (u :: acc)

def vmTTag : List Byte := (vmKgData.drop OFF_T_TAG).take MAX_HLEN
def vmTReg : List Byte := (vmKgData.drop OFF_T_REG).take (OFF_T_IMM - OFF_T_REG)
def vmTImm : List Byte := (vmKgData.drop OFF_T_IMM).take (OFF_TAG_INFO - OFF_T_IMM)
def vmTagInfo : List Byte := (List.range 62).flatMap fun i =>
  [vmKgData.getD (OFF_TAG_INFO + i) 0#8, vmKgData.getD (OFF_TAG_INFO + 62 + i) 0#8]

theorem tagColumnLength : vmTagInfo.length = 124 := by decide +kernel

theorem tagColumns : ∀ i : Fin 62,
    vmTagInfo[2*i.val]? = vmKgData[OFF_TAG_INFO+i.val]? ∧
    vmTagInfo[2*i.val+1]? = vmKgData[OFF_TAG_INFO+62+i.val]? := by decide +kernel

def vmDecodeKgRes : Option (List Word × BitSt) :=
  vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo N_UOPS N_UOPS
    ⟨OFF_BS, vmKgData.drop OFF_BS, 0, 0⟩ []

theorem vmDecodeKg_eq :
    (vmDecodeKgRes.map fun p => (p.1, p.2.pos)) = some (kgUops64, KG_BLOB_PAD) := by
  decide +kernel

/-! ### Micro-op decoding & kernel-checked equivalence to `keygenCode` -/

def uopOp (u : BitVec 64) : Nat := (u.extractLsb' 0 8).toNat
def uopBase (u : BitVec 64) : Nat := uopOp u - uopOp u % 2
def uopUseImm (u : BitVec 64) : Bool := decide (uopOp u % 2 = 1)
def uopRd8 (u : BitVec 64) : Nat := (u.extractLsb' 8 8).toNat
def uopRs1_8 (u : BitVec 64) : Nat := (u.extractLsb' 16 8).toNat
def uopRs2_8 (u : BitVec 64) : Nat := (u.extractLsb' 24 8).toNat
def uopImm (u : BitVec 64) : Word := (u.extractLsb' 32 32).signExtend 64

def uopBinOp : Nat → Option BinOp
  | 28 => some .add | 36 => some .sub | 44 => some .sll | 52 => some .srl
  | 60 => some .or | 68 => some .and | 76 => some .xor | 84 => some .sltu
  | 92 => some .mul | 100 => some .mulhu | 108 => some .divu | 116 => some .remu
  | _ => none

def uopLoadKind : Nat → Option LoadKind
  | 124 => some .d | 132 => some .wu | _ => none

def uopStoreKind : Nat → Option StoreKind
  | 140 => some .d | 144 => some .w | _ => none

def uopCmpOp : Nat → Option CmpOp
  | 152 => some .geu | 156 => some .eq | 164 => some .ne | 168 => some .ltu | _ => none

def uopCommutative : BinOp → Bool
  | .add | .or | .and | .xor | .mul | .mulhu => true
  | _ => false

/-- JAL targets use the handler base as a common origin. -/
def guestPC (idx : Nat) : Word := BitVec.ofNat 64 (4096 + 4 * idx)
abbrev jumpOrigin : Word := 0x1958#64

def uopMatchesMicro (idx : Nat) (u : BitVec 64) (m : Micro) : Bool :=
  let base := uopBase u
  let useImm := uopUseImm u
  let rd8 := uopRd8 u
  let rs1_8 := uopRs1_8 u
  let rs2_8 := uopRs2_8 u
  let imm := uopImm u
  match m with
  | .alu rd op (.reg a) (.reg b) =>
    uopBinOp base == some op && !useImm && rd8 == 8 * rd.toNat &&
      ((rs1_8 == 8 * a.toNat && rs2_8 == 8 * b.toNat) ||
        (uopCommutative op && rs1_8 == 8 * b.toNat && rs2_8 == 8 * a.toNat))
  | .alu rd op (.reg a) (.imm v) =>
    uopBinOp base == some op && useImm && rd8 == 8 * rd.toNat &&
      rs1_8 == 8 * a.toNat && rs2_8 == 0 && imm == v
  | .alu rd .add (.imm v) (.imm v0) =>
    v0 == 0#64 && base == 28 && useImm && rd8 == 8 * rd.toNat &&
      rs1_8 == 0 && rs2_8 == 0 && imm == v
  | .load k rd rs off =>
    uopLoadKind base == some k && !useImm && rd8 == 8 * rd.toNat &&
      rs1_8 == 8 * rs.toNat && rs2_8 == 0 && imm == off
  | .store k rs1 rs2 off =>
    uopStoreKind base == some k && !useImm && rd8 == 0 &&
      rs1_8 == 8 * rs1.toNat && rs2_8 == 8 * rs2.toNat && imm == off
  | .branch op rs1 rs2 off =>
    uopCmpOp base == some op && !useImm && rd8 == 0 &&
      rs1_8 == 8 * rs1.toNat && rs2_8 == 8 * rs2.toNat && imm + 4#64 == off
  | .jal rd off =>
    base == 0 && !useImm && rd8 == 8 * rd.toNat &&
      rs1_8 == 0 && rs2_8 == 0 && jumpOrigin + imm == guestPC idx + off
  | .jalr rd rs off =>
    rd == .x0 && base == 176 && !useImm && rd8 == 8 * rd.toNat &&
      rs1_8 == 8 * rs.toNat && rs2_8 == 0 && imm == off
  | _ => false

def uopOk (idx : Nat) (u : BitVec 64) (w : BitVec 32) : Bool :=
  match decodeInstruction w with
  | some (.base .ECALL) =>
    uopOp u == 184 && uopRd8 u == 0 && uopRs1_8 u == 80 && uopRs2_8 u == 88 && uopImm u == 0#64
  | some i =>
    match classify i with
    | some m => uopMatchesMicro idx u m
    | none => false
  | none => false

theorem kgUops_len : kgUops64.length = keygenCode.length := by decide +kernel

theorem kgUops_ok : (List.zip (List.range keygenCode.length) (List.zip kgUops64 keygenCode)).all (fun p => uopOk p.1 p.2.1 p.2.2) = true := by
  decide +kernel

theorem kgUops_ok_get (idx : Nat) (h : idx < keygenCode.length) :
    uopOk idx (kgUops64[idx]'(by rw [kgUops_len]; exact h)) (keygenCode[idx]'h) = true := by
  have hall := List.all_eq_true.mp kgUops_ok
  have hmem : (idx, kgUops64[idx]'(by rw [kgUops_len]; exact h), keygenCode[idx]'h) ∈
      List.zip (List.range keygenCode.length) (List.zip kgUops64 keygenCode) := by
    rw [List.mem_iff_getElem]
    refine ⟨idx, by simp [kgUops_len, h], by simp⟩
  exact hall _ hmem

end ShrincsGolfCandidate.S2769.Machine.Vm

end -- VmSpec

section -- VmExec
/-!
# RV64IM Bytecode VM v2.4 Execution Verification (`VmExec.lean`)

Verifies `emuKeygenImage`'s 200w VM v2.4 interpreter loop (`PV 106 .. PV 198`):
- 7-bit direct handler word offsets (no JTAB table or `x19` register);
- `emu_ordinary_step`: any cold guest instruction in `keygenImage` is simulated
  in `≤ 30` host steps and `≤ 30` host cycles;
- `emu_ecall_pre`, `emu_hash_post`, `emu_hash_input_eq`: cold guest `ECALL` (`HASH`/`HALT`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### VM memory layout & `HostMatches kgUops64` invariant -/

private theorem uopCommutative_sound {op : BinOp} (h : uopCommutative op = true)
    (a b : Word) : op.eval a b = op.eval b a := by
  cases op <;> simp [uopCommutative] at h
  · exact BitVec.add_comm a b
  · exact BitVec.and_comm a b
  · exact BitVec.or_comm a b
  · exact BitVec.xor_comm a b
  · exact BitVec.mul_comm a b
  · apply BitVec.eq_of_toNat_eq
    change (rv64_mulhu a b).toNat = (rv64_mulhu b a).toNat
    simp only [ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.rv64_mulhu_toNat,
      Nat.mul_comm a.toNat b.toNat]

abbrev VM_UOPS : Word := 0xfd0000#64
abbrev VM_REGS : Word := 0xfd8000#64

/-- Guest / VM-host correspondence invariant at `PC_VM_FETCH`. -/
structure HostMatches (uops : List (BitVec 64))
    (h g : MachineState) : Prop where
  pcH   : h.pc = PC_VM_FETCH
  s0H   : h.getReg .x8 = 0xfce000#64
  s1H   : h.getReg .x9 = VM_REGS
  s2H   : h.getReg .x18 = g.pc
  s4H   : h.getReg .x20 = PC_HANDLERS_BASE
  uopsH : ∀ (idx : Nat) (hi : idx < uops.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = uops[idx]'hi
  regsH : ∀ r : Reg, h.getMem (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) = g.getReg r
  memH  : ∀ a : Word, SafeWord a → h.getMem a = g.getMem a

private theorem safeWord_alignToDword {a : Word} (h : SafeWord a) : SafeWord (alignToDword a) := by
  have hal := alignToDword_toNat a
  rcases h with hlt | hge
  · left; omega
  · right; unfold VM_HI at *; omega

private theorem alignToDword_idemp (a : Word) : alignToDword (alignToDword a) = alignToDword a := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat, alignToDword_toNat]; omega

private theorem setMem_getMem_ne (s : MachineState) {a b : Word} (v : Word) (hne : b ≠ a) :
    (s.setMem a v).getMem b = s.getMem b := by
  simp [MachineState.setMem, MachineState.getMem, hne]

private theorem setMem_getMem_self (s : MachineState) (a v : Word) : (s.setMem a v).getMem a = v := by
  simp [MachineState.setMem, MachineState.getMem]

private theorem reg_toNat_lt (r : Reg) : r.toNat < 32 := by
  cases r <;> decide

private theorem getReg_x0_eq_zero (s : MachineState) : s.getReg .x0 = 0#64 := rfl

theorem HostMatches.getByte_eq {uops h g} (hm : HostMatches uops h g)
    {a : Word} (ha : SafeWord a) : h.getByte a = g.getByte a := by
  unfold MachineState.getByte
  rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem HostMatches.read_eq {uops h g} (hm : HostMatches uops h g)
    (lk : LoadKind) {a : Word} (ha : SafeWord a) : lk.read h a = lk.read g a := by
  cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword,
    MachineState.getByte]
  · exact hm.memH a ha
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]
  · rw [hm.memH (alignToDword a) (safeWord_alignToDword ha)]

theorem HostMatches.readBuffer_eq {uops h g} (hm : HostMatches uops h g)
    {base len : Nat} (hs : base + len ≤ VM_LO ∨ (VM_HI ≤ base ∧ base + len < 2 ^ 64)) :
    readBuffer h base len = readBuffer g base len := by
  unfold readBuffer
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < len := Finset.mem_range.mp hi
  have hlt : base + i < 2 ^ 64 := by
    rcases hs with h1 | ⟨_, h2⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  have hsa : SafeWord (BitVec.ofNat 64 (base + i)) := by
    unfold SafeWord
    rw [bv_ofNat_toNat_of_lt hlt]
    rcases hs with h1 | ⟨h1, _⟩ <;> (simp only [VM_LO, VM_HI] at *; omega)
  rw [hm.getByte_eq hsa]

/-! ### Code slice & `shrincs_block` witnesses -/

theorem codeAt_vmKg : CodeAt emuKeygenImage 0x1000#64 vmKgCode :=
  ⟨by decide, by decide, by decide, List.prefix_rfl⟩

theorem vmBlk {cfg : Config} {k len fuel : Nat} {r : Result}
    (hrun : symRun cfg ((vmKgCode.drop k).take len) (PV k) fuel = some r)
    (h : k + len ≤ 164)
    (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) :
    Steps emuKeygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_vmKg k len h) s hpc ho

theorem vm_fetch_word (k : Nat) (w : BitVec 32) (hw : vmKgCode[k]? = some w)
    (s : MachineState) (hpc : s.pc = PV k) :
    fetch emuKeygenImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_vmKg k w hw s hpc

private theorem Steps.of_micro {image : Image} {s t : MachineState} {i : Instruction} {m : Micro}
    (hf : fetch image s = some i) (hc : classify i = some m) (he : m.exec s = some t) :
    Steps image s 1 (instructionCycles i) t :=
  Steps.step hf ((classify_sound hc s).trans he) (Steps.refl t)

shrincs_block b_fetch_head := symRun {} ((vmKgCode.drop 96).take 12) (PV 96) 20
shrincs_block b_fetch_rs2  := symRun {} ((vmKgCode.drop 108).take 2)  (PV 108) 10
shrincs_block b_vm_disp    := symRun {} ((vmKgCode.drop 110).take 4)  (PV 110) 10
shrincs_block b_h_jal      := symRun {} ((vmKgCode.drop 114).take 3)  (PV 114) 10
shrincs_block b_br_taken   := symRun {} ((vmKgCode.drop 116).take 2)  (PV 116) 10
shrincs_block b_wb_chk     := symRun {} ((vmKgCode.drop 117).take 1)  (PV 117) 10
shrincs_block b_wb_st      := symRun {} ((vmKgCode.drop 118).take 3)  (PV 118) 10
shrincs_block b_h_jalr     := symRun {} ((vmKgCode.drop 158).take 2)  (PV 158) 10
shrincs_block b_h_ecall_ld := symRun {} ((vmKgCode.drop 160).take 2)  (PV 160) 10
shrincs_block b_h_ecall_j  := symRun {} ((vmKgCode.drop 163).take 1)  (PV 163) 10

private theorem setReg_x10_setPC_getReg_eq (s : MachineState) (v p : Word) :
    ((s.setReg .x10 v).setPC p).getReg .x10 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem setReg_x10_setPC_getReg_ne (s : MachineState) (v p : Word) {r : Reg} (hr : r ≠ .x10) :
    ((s.setReg .x10 v).setPC p).getReg r = s.getReg r := by
  cases r <;> first | exact absurd rfl hr | rfl

private theorem setReg_setPC_getMem (s : MachineState) (r : Reg) (v p a : Word) :
    ((s.setReg r v).setPC p).getMem a = s.getMem a := by
  cases r <;> rfl

/-! ### Pointer arithmetic & disjointness lemmas -/

private theorem extractByte_eq_extractLsb (u : BitVec 64) (bo : Nat) :
    extractByte u bo = u.extractLsb' (8 * bo) 8 := by
  unfold extractByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem extractWord32_eq_extractLsb (u : BitVec 64) (wo : Nat) :
    extractWord32 u wo = u.extractLsb' (32 * wo) 32 := by
  unfold extractWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  congr 1; omega

private theorem uop_ptr_eq (gpc : Word) (hge : 0x1000 ≤ gpc.toNat) (hal : gpc.toNat % 4 = 0)
    (_hlt : (gpc.toNat - 0x1000) / 4 < 1123) :
    0xfce000#64 + (gpc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * ((gpc.toNat - 0x1000) / 4)) := by
  have hsh : ((1#64 : Word).toNat % 64) = 1 := by decide
  rw [hsh]
  apply BitVec.eq_of_toNat_eq
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_valid (idx : Nat) (hi : idx < 1123) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 := by
  have hto : (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat = 0xfd0000 + 8 * idx := by
    simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega⟩
  · exact accessValid_of_nat _ 1 (by simp only [MEMORY_BYTES]; omega) (by omega)
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 1 _ (by omega)
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
  · apply accessValid_of_nat _ 4
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto, MEMORY_BYTES]; omega
    · simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hto]; omega

theorem reg_ptr_valid (r : Reg) :
    accessValid (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) 8 = true := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  apply accessValid_of_nat _ 8
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega)
    (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

theorem reg_ptr_align (r : Reg) :
    alignToDword (VM_REGS + BitVec.ofNat 64 (8 * r.toNat)) =
      VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem uop_ptr_align (idx : Nat) (_hi : idx < 1123) :
    alignToDword (VM_UOPS + BitVec.ofNat 64 (8 * idx)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  apply BitVec.eq_of_toNat_eq
  rw [alignToDword_toNat]
  simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem uop_align_ne_reg (idx : Nat) (hi : idx < 1123) (r : Reg) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [VM_UOPS, VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  omega

theorem reg_align_ne_safe (a : Word) (ha : SafeWord a) (r : Reg) :
    a ≠ VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  have hr : r.toNat < 32 := reg_toNat_lt r
  intro h; rw [h] at ha
  rcases ha with hlo | hhi
  · simp only [VM_REGS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at hlo; omega
  · simp only [VM_REGS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at hhi; omega

theorem safe_align_ne_uop (a : Word) (ha : SafeWord a) (idx : Nat) (hi : idx < 1123) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ alignToDword a := by
  intro h
  have hs := safeWord_alignToDword ha; rw [← h] at hs
  rcases hs with h1 | h1
  · simp only [VM_UOPS, VM_LO, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega
  · simp only [VM_UOPS, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat] at h1; omega

theorem reg_align_ne_reg {r r' : Reg} (hne : r' ≠ r) :
    VM_REGS + BitVec.ofNat 64 (8 * r'.toNat) ≠ VM_REGS + BitVec.ofNat 64 (8 * r.toNat) := by
  intro h
  have ht := congrArg BitVec.toNat h
  have hr1 : r'.toNat < 32 := reg_toNat_lt r'
  have hr2 : r.toNat < 32 := reg_toNat_lt r
  simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht
  apply hne
  have heq : r'.toNat = r.toNat := by omega
  cases r <;> cases r' <;> simp_all [Reg.toNat]

private theorem byte_and_1_ne_zero (n : Nat) (hn : n < 256) :
    ((BitVec.ofNat 64 n &&& 1#64) != 0#64) = decide (n % 2 = 1) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem pc_add_op_and_not1 (n : Nat) (hn : n < 256) :
    ((PC_HANDLERS_BASE + BitVec.ofNat 64 n) &&& 0xfffffffffffffffe#64) =
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 (n - n % 2)) &&& ~~~1#64) := by
  have : n < 256 := hn
  interval_cases n <;> decide

private theorem zext_extractByte_eq (u : BitVec 64) (bo : Nat) :
    (extractByte u bo).zeroExtend 64 = BitVec.ofNat 64 (u.extractLsb' (8 * bo) 8).toNat := by
  rw [extractByte_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-! ### Fetch-Decode-Dispatch (`PV 106 .. PV 124` -> handler) -/

theorem step_fetch_disp {h g : MachineState} {idx : Nat} {u : Word} {rd rs1 rs2 : Reg}
    (hm : HostMatches kgUops64 h g)
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < keygenCode.length)
    (hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx))
    (hrd : uopRd8 u = 8 * rd.toNat)
    (hrs1 : uopRs1_8 u = 8 * rs1.toNat)
    (hrs2 : uopRs2_8 u = 8 * rs2.toNat) :
    ∃ hd k, k ≤ 18 ∧ Steps emuKeygenImage h k k hd ∧
      hd.pc = ((PC_HANDLERS_BASE + BitVec.ofNat 64 (uopBase u)) &&& ~~~1#64) ∧
      hd.getReg .x8  = 0xfce000#64 ∧
      hd.getReg .x9  = VM_REGS ∧
      hd.getReg .x18 = g.pc + 4#64 ∧
      hd.getReg .x20 = PC_HANDLERS_BASE ∧
      hd.getReg .x7  = g.getReg rs1 + uopImm u ∧
      hd.getReg .x10 = g.getReg rs1 ∧
      hd.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      hd.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      hd.getReg .x31 = uopImm u ∧
      (∀ a, hd.getMem a = h.getMem a) := by
  have hptr : 0xfce000#64 + (g.pc <<< ((1#64 : Word).toNat % 64)) =
      VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
    rw [← hpc_idx.2.2]
    exact uop_ptr_eq g.pc hpc_idx.1 hpc_idx.2.1 (by have hlen : keygenCode.length = 1123 := (by decide +kernel); omega)
  have huop_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u := by
    rw [hu_at]; exact hm.uopsH idx (by rw [kgUops_len]; exact hidx)
  have hv_uop := uop_ptr_valid idx (by have hlen : keygenCode.length = 1123 := (by decide +kernel); omega)
  have hv_rs1 := reg_ptr_valid rs1
  have hv_rs2 := reg_ptr_valid rs2
  have h_b0 : (extractByte u 0).zeroExtend 64 = BitVec.ofNat 64 (uopOp u) :=
    zext_extractByte_eq u 0
  have h_b1 : (extractByte u 1).zeroExtend 64 = BitVec.ofNat 64 (8 * rd.toNat) := by
    rw [zext_extractByte_eq u 1]; exact congrArg (BitVec.ofNat 64) hrd
  have h_b2 : (extractByte u 2).zeroExtend 64 = BitVec.ofNat 64 (8 * rs1.toNat) := by
    rw [zext_extractByte_eq u 2]; exact congrArg (BitVec.ofNat 64) hrs1
  have h_b3 : (extractByte u 3).zeroExtend 64 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    rw [zext_extractByte_eq u 3]; exact congrArg (BitVec.ofNat 64) hrs2
  have h_w1 : (extractWord32 u 1).signExtend 64 = uopImm u := by
    rw [extractWord32_eq_extractLsb u 1]; rfl
  have hobl1 : b_fetch_head.res.obligs h := by
    simp only [Result.obligs, b_fetch_head.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, UnOp.eval, LoadKind.fromWord, hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem,
      h_b2, BitVec.add_zero]
    exact ⟨hv_rs1, hv_uop.2.2.2.2.1, hv_uop.2.2.2.1, hv_uop.2.2.1, hv_uop.2.1, hv_uop.2.2.2.2.2, hv_uop.1⟩
  have st1 := vmBlk b_fetch_head (by decide) h hm.pcH hobl1
  set h1 := b_fetch_head.res.toState h
  have h1_s0 : h1.getReg .x8  = 0xfce000#64 := hm.s0H
  have h1_s1 : h1.getReg .x9  = VM_REGS := hm.s1H
  have h1_s2 : h1.getReg .x18 = g.pc := hm.s2H
  have h1_s4 : h1.getReg .x20 = PC_HANDLERS_BASE := hm.s4H
  have h1_mem : ∀ a, h1.getMem a = h.getMem a := fun _ => rfl
  have h1_t1 : h1.getReg .x6 = BitVec.ofNat 64 (uopOp u) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 0).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
  have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b1]
  have h1_t5 : h1.getReg .x30 = BitVec.ofNat 64 (8 * rs2.toNat) := by
    change (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 3).zeroExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_b3]
  have h1_t6 : h1.getReg .x31 = uopImm u := by
    change (extractWord32 (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 1).signExtend 64 = _
    rw [hm.s0H, hm.s2H, hptr, huop_mem, h_w1]
  have h1_a0 : h1.getReg .x10 = g.getReg rs1 := by
    change h.getMem (h.getReg .x9 + (extractByte (h.getMem (h.getReg .x8 + (h.getReg .x18 <<< ((1#64 : Word).toNat % 64)))) 2).zeroExtend 64) = _
    rw [hm.s0H, hm.s1H, hm.s2H, hptr, huop_mem, h_b2, hm.regsH rs1]
  have h1_a1 : h1.getReg .x11 = uopImm u := h1_t6
  have h1_pc_eq : h1.pc = if uopUseImm u then PV 110 else PV 108 := by
    simp only [h1, Result.toState_pc, b_fetch_head.res, E.eval, BinOp.eval, CmpOp.eval,
      UnOp.eval, LoadKind.fromWord, Addr.eval, hm.s0H, hm.s2H, hptr, huop_mem, h_b0]
    rw [byte_and_1_ne_zero (uopOp u) (u.extractLsb' 0 8).isLt]
    unfold uopUseImm; split <;> decide
  have hreach_disp :
      ∃ h2 k2, k2 ≤ 14 ∧ Steps emuKeygenImage h k2 k2 h2 ∧
      h2.pc = PV 110 ∧
      h2.getReg .x8  = 0xfce000#64 ∧
      h2.getReg .x9  = VM_REGS ∧
      h2.getReg .x18 = g.pc ∧
      h2.getReg .x20 = PC_HANDLERS_BASE ∧
      h2.getReg .x6  = BitVec.ofNat 64 (uopOp u) ∧
      h2.getReg .x10 = g.getReg rs1 ∧
      h2.getReg .x11 = (if uopUseImm u then uopImm u else g.getReg rs2) ∧
      h2.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) ∧
      h2.getReg .x31 = uopImm u ∧
      (∀ a, h2.getMem a = h.getMem a) := by
    cases himm : uopUseImm u
    · rw [himm] at h1_pc_eq
      have hobl2 : b_fetch_rs2.res.obligs h1 := by
        simp only [Result.obligs, b_fetch_rs2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, h1_s1, h1_t5, BitVec.add_zero]
        exact hv_rs2
      have st2 := vmBlk b_fetch_rs2 (by decide) h1 h1_pc_eq hobl2
      refine ⟨b_fetch_rs2.res.toState h1, 14, le_rfl, st1.trans st2, rfl,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, ?_, h1_t3, h1_t6, fun _ => rfl⟩
      change h1.getMem (h1.getReg .x9 + h1.getReg .x30) = g.getReg rs2
      rw [h1_s1, h1_t5, h1_mem, hm.regsH rs2]
    · rw [himm] at h1_pc_eq
      exact ⟨h1, 12, by decide, st1, h1_pc_eq,
        h1_s0, h1_s1, h1_s2, h1_s4, h1_t1, h1_a0, h1_a1, h1_t3, h1_t6, h1_mem⟩
  obtain ⟨h2, k2, hk2, st12, h2_pc, h2_s0, h2_s1, h2_s2, h2_s4,
          h2_t1, h2_a0, h2_a1, h2_t3, h2_t6, h2_mem⟩ := hreach_disp
  have st3 := vmBlk b_vm_disp (by decide) h2 h2_pc trivial
  set h3 := b_vm_disp.res.toState h2
  have h3_pc : h3.pc = ((PC_HANDLERS_BASE + BitVec.ofNat 64 (uopBase u)) &&& ~~~1#64) := by
    change (h2.getReg .x20 + h2.getReg .x6) &&& 0xfffffffffffffffe#64 = _
    rw [h2_s4, h2_t1]
    exact pc_add_op_and_not1 (uopOp u) (u.extractLsb' 0 8).isLt
  have h3_t2 : h3.getReg .x7 = g.getReg rs1 + uopImm u := by
    change h2.getReg .x10 + h2.getReg .x31 = _
    exact congrArg₂ (· + ·) h2_a0 h2_t6
  refine ⟨h3, k2 + 4, by omega,
    Steps.of_eq (st12.trans st3)
      (by dsimp only [b_vm_disp.res])
      (by dsimp only [b_vm_disp.res]),
    h3_pc, h2_s0, h2_s1, ?_, h2_s4, h3_t2, h2_a0, h2_a1, h2_t3, h2_t6, fun a => h2_mem a⟩
  change h2.getReg .x18 + 4#64 = g.pc + 4#64; rw [h2_s2]

/-! ### Writeback (`PC_VM_WB`) & Branch-Taken (`PC_VM_BR_TAKEN`) -/

theorem step_vm_wb {h h0 g : MachineState} {rd : Reg} {val newpc : Word}
    (hm0 : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PC_VM_WB)
    (hs0 : h.getReg .x8 = 0xfce000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = newpc)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ha0 : h.getReg .x10 = val)
    (ht3 : h.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat))
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h' k, k ≤ 4 ∧ Steps emuKeygenImage h k k h' ∧
      HostMatches kgUops64 h' ((g.setReg rd val).setPC newpc) := by
  have st1 := vmBlk b_wb_chk (by decide) h hpc trivial
  set h1 := b_wb_chk.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  by_cases hrd0 : rd = .x0
  · subst hrd0
    have h1_pc : h1.pc = PC_VM_FETCH := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht3]; decide
    refine ⟨h1, 1, by decide, st1, ?_⟩
    exact {
      pcH := h1_pc, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
      regsH := fun r => by
        rw [h1_mem, hm0.regsH r, MachineState.getReg_setPC]
        simp [MachineState.setReg]
      memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }
  · have hne0 : BitVec.ofNat 64 (8 * rd.toNat) ≠ 0#64 := by
      have hrlt : rd.toNat < 32 := reg_toNat_lt rd
      have hrpos : rd.toNat ≠ 0 := by intro h0; apply hrd0; cases rd <;> simp_all [Reg.toNat]
      intro h; have ht := congrArg BitVec.toNat h; simp at ht; omega
    have h1_pc : h1.pc = PV 118 := by
      simp only [h1, Result.toState_pc, b_wb_chk.res, E.eval, CmpOp.eval, ht3,
        beq_iff_eq, hne0, ↓reduceIte]; decide
    have h1_s1 : h1.getReg .x9 = VM_REGS := hs1
    have h1_t3 : h1.getReg .x28 = BitVec.ofNat 64 (8 * rd.toNat) := ht3
    have h1_a0 : h1.getReg .x10 = val := ha0
    have hobl2 : b_wb_st.res.obligs h1 := by
      simp only [Result.obligs, b_wb_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t3, BitVec.add_zero]
      exact reg_ptr_valid rd
    have st2 := vmBlk b_wb_st (by decide) h1 h1_pc hobl2
    set h2 := b_wb_st.res.toState h1
    have h2_mem : ∀ a, h2.getMem a =
        if a = VM_REGS + BitVec.ofNat 64 (8 * rd.toNat) then val else h0.getMem a := by
      intro a
      simp only [h2, Result.toState_getMem, b_wb_st.res, memEval, Addr.eval, E.eval,
        BinOp.eval, h1_s1, h1_t3, h1_a0, BitVec.add_zero, h1_mem]
    refine ⟨h2, 4, le_rfl,
      Steps.of_eq (st1.trans st2) (by dsimp only [b_wb_chk.res, b_wb_st.res])
        (by dsimp only [b_wb_chk.res, b_wb_st.res]), ?_⟩
    exact {
      pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
      uopsH := fun idx hi => by
        have hi1130 : idx < 1123 := by have hlen : kgUops64.length = 1123 := (by decide +kernel); omega
        rw [h2_mem, if_neg (uop_align_ne_reg idx hi1130 rd)]; exact hm0.uopsH idx hi
      regsH := fun r => by
        rw [h2_mem, MachineState.getReg_setPC]
        by_cases hr : r = rd
        · subst hr; rw [if_pos rfl, MachineState.getReg_setReg_eq hrd0]
        · rw [if_neg (reg_align_ne_reg hr), hm0.regsH r, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
      memH := fun a ha => by
        rw [h2_mem, if_neg (reg_align_ne_safe a ha rd), setReg_setPC_getMem]
        exact hm0.memH a ha }

theorem step_vm_br_taken {h h0 g : MachineState} {imm : Word}
    (hm0 : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PC_VM_BR_TAKEN)
    (hs0 : h.getReg .x8 = 0xfce000#64)
    (hs1 : h.getReg .x9 = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (ht3 : h.getReg .x28 = 0#64)
    (ht6 : h.getReg .x31 = imm)
    (hmem : ∀ a, h.getMem a = h0.getMem a) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      HostMatches kgUops64 h' (g.setPC (g.pc + (imm + 4#64))) := by
  have st := vmBlk b_br_taken (by decide) h hpc trivial
  set h1 := b_br_taken.res.toState h
  have h1_mem : ∀ a, h1.getMem a = h0.getMem a := hmem
  have h1_pc : h1.pc = PC_VM_FETCH := by
    simp only [h1, Result.toState_pc, b_br_taken.res, E.eval, CmpOp.eval, ht3]; decide
  refine ⟨h1, st, ?_⟩
  exact {
    pcH := h1_pc, s0H := hs0, s1H := hs1
    s2H := by
      change h.getReg .x18 + h.getReg .x31 = g.pc + (imm + 4#64)
      rw [hs2, ht6]; bv_omega
    s4H := hs4
    uopsH := fun idx hi => (h1_mem _).trans (hm0.uopsH idx hi)
    regsH := fun r => (h1_mem _).trans (hm0.regsH r)
    memH := fun a ha => (h1_mem a).trans (hm0.memH a ha) }

/-! ### Unified 2-instruction handler dispatchers (ALU, Load, Store, Branch) -/

private theorem step_j_at {k : Nat} {w : BitVec 32} {tgt : Word} {off : BitVec 21} {h : MachineState}
    (hw : vmKgCode[k]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (hpc : h.pc = PV k) (htgt : PV k + signExtend21 off = tgt) :
    Steps emuKeygenImage h 1 1 (h.setPC tgt) := by
  have hf : fetch emuKeygenImage h = some (.base (.JAL .x0 off)) := (vm_fetch_word k w hw h hpc).trans hd
  have hm : (Micro.jal .x0 (signExtend21 off)).exec h = some (h.setPC tgt) := by
    simp only [Micro.exec, hpc, htgt]; rfl
  exact Steps.of_micro hf rfl hm

def aluHandlerOk (k : Nat) (op : BinOp) (cyc : Nat) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wa, some wj =>
    match decodeInstruction wa, decodeInstruction wj with
    | some ia, some (.base (.JAL .x0 off)) =>
      match classify ia with
      | some (.alu .x10 op' (.reg .x10) (.reg .x11)) =>
        op' == op && instructionCycles ia == cyc &&
          PV (k + 1) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_alu_op {k cyc : Nat} {op : BinOp} {h : MachineState}
    (hok : aluHandlerOk k op cyc = true) (hpc : h.pc = PV k) :
    Steps emuKeygenImage h 2 (cyc + 1)
      ((h.setReg .x10 (op.eval (h.getReg .x10) (h.getReg .x11))).setPC PC_VM_WB) := by
  unfold aluHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wa wj hwa hwj
  split at hok; case h_2 => cases hok
  rename_i ia off hda hdj
  split at hok; case h_2 => cases hok
  rename_i op' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch emuKeygenImage h = some ia := by rw [vm_fetch_word k wa hwa h hpc, hda]
  have st1 := Steps.of_micro hf1 hcl (show (Micro.alu .x10 op' (.reg .x10) (.reg .x11)).exec h = _ from rfl)
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (op'.eval (h.getReg .x10) (h.getReg .x11))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact st1.trans (step_j_at hwj hdj h1_pc htgt)

def loadHandlerOk (k : Nat) (lk : LoadKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wl, some wj =>
    match decodeInstruction wl, decodeInstruction wj with
    | some il, some (.base (.JAL .x0 off)) =>
      match classify il with
      | some (.load lk' .x10 .x7 0#64) =>
        lk' == lk && instructionCycles il == 1 &&
          PV (k + 1) + signExtend21 off == PC_VM_WB
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_load_op {k : Nat} {lk : LoadKind} {h : MachineState}
    (hok : loadHandlerOk k lk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x7) lk.width = true) :
    Steps emuKeygenImage h 2 2
      ((h.setReg .x10 (lk.read h (h.getReg .x7))).setPC PC_VM_WB) := by
  unfold loadHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wl wj hwl hwj
  split at hok; case h_2 => cases hok
  rename_i il off hdl hdj
  split at hok; case h_2 => cases hok
  rename_i lk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := hok
  have hf1 : fetch emuKeygenImage h = some il := by rw [vm_fetch_word k wl hwl h hpc, hdl]
  have hm1 : (Micro.load lk' .x10 .x7 0#64).exec h =
      some ((h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_micro hf1 hcl hm1
  rw [hcyc] at st1
  set h1 := (h.setReg .x10 (lk'.read h (h.getReg .x7 + 0#64))).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at hwj hdj h1_pc htgt
  have h1_eq : h1.setPC PC_VM_WB = (h.setReg .x10 (lk'.read h (h.getReg .x7))).setPC PC_VM_WB := by
    simp only [h1, BitVec.add_zero, MachineState.setPC]
  exact h1_eq ▸ (st1.trans st2)

def storeHandlerOk (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some w, some wj =>
    match decodeInstruction w, decodeInstruction wj with
    | some i, some (.base (.JAL .x0 off)) =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) =>
        sk' == sk && instructionCycles i == 1 &&
          PV (k + 1) + signExtend21 off == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_store_op {k : Nat} {sk : StoreKind} {h : MachineState}
    (hok : storeHandlerOk k sk = true) (hpc : h.pc = PV k)
    (hv : accessValid (h.getReg .x7) sk.width = true) :
    ∃ h', Steps emuKeygenImage h 2 2 h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a) := by
  unfold storeHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i w wj hk0 hk1
  split at hok; case h_2 => cases hok
  rename_i i off hdec hdecj
  split at hok; case h_2 => cases hok
  rename_i sk' hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨rfl, hcyc⟩, hpcj⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hk0 h hpc).trans hdec
  have hm1 : (Micro.store sk' .x7 .x11 0#64).exec h =
      some ((sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk'.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have st2 := step_j_at hk1 hdecj h1_pc hpcj
  have hreg_sw : ∀ (s : MachineState) (a v : Word) (r : Reg), (sk'.write s a v).getReg r = s.getReg r := by
    intro s a v r; cases sk' <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
  exact ⟨h1.setPC PC_VM_FETCH, st1.trans st2, rfl, fun r => hreg_sw h _ _ r, fun _ => rfl⟩

def branchHandlerOk (k : Nat) (op : CmpOp) : Bool :=
  match vmKgCode[k]?, vmKgCode[k + 1]? with
  | some wb, some wj =>
    match decodeInstruction wb, decodeInstruction wj with
    | some ib, some (.base (.JAL .x0 offj)) =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 &&
          PV k + off == PC_VM_BR_TAKEN &&
          PV (k + 1) + signExtend21 offj == PC_VM_FETCH
      | _ => false
    | _, _ => false
  | _, _ => false

theorem step_branch_op {k : Nat} {op : CmpOp} {h : MachineState}
    (hok : branchHandlerOk k op = true) (hpc : h.pc = PV k) :
    ∃ n, n ≤ 2 ∧
      Steps emuKeygenImage h n n
        (h.setPC (if op.eval (h.getReg .x10) (h.getReg .x11) then PC_VM_BR_TAKEN else PC_VM_FETCH)) := by
  unfold branchHandlerOk at hok
  split at hok; case h_2 => cases hok
  rename_i wb wj hwb hwj
  split at hok; case h_2 => cases hok
  rename_i ib offj hdb hdj
  split at hok; case h_2 => cases hok
  rename_i op' off hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨rfl, hcyc⟩, htgtb⟩, htgtj⟩ := hok
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · refine ⟨1, by decide, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgtb]
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1; exact st1
  · refine ⟨2, le_rfl, ?_⟩
    rw [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcl hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have st2 := step_j_at hwj hdj h1_pc htgtj
    have hset : (h.setPC (h.pc + 4#64)).setPC PC_VM_FETCH = h.setPC PC_VM_FETCH := by
      simp [MachineState.setPC]
    exact hset ▸ (st1.trans st2)

theorem alu_dispatch_ok :
    ∀ b < 124, ∀ op, uopBinOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (114 + b / 4) ∧
      ∃ cyc ≤ 5, aluHandlerOk (114 + b / 4) op cyc = true := by
  intro b hb op hop
  have hb_cases : b = 28 ∨ b = 36 ∨ b = 44 ∨ b = 52 ∨ b = 60 ∨ b = 68 ∨ b = 76 ∨ b = 84 ∨
      b = 92 ∨ b = 100 ∨ b = 108 ∨ b = 116 := by
    unfold uopBinOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [uopBinOp, Option.some.injEq] at hop <;> subst hop <;> refine ⟨by decide, ?_⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩
  · exact ⟨4, by decide, by decide⟩

theorem load_dispatch_ok :
    ∀ b, 124 ≤ b → b < 140 → ∀ lk, uopLoadKind b = some lk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (114 + b / 4) ∧
      loadHandlerOk (114 + b / 4) lk = true := by
  intro b hlo hhi lk hlk
  have hb_cases : b = 124 ∨ b = 132 := by
    unfold uopLoadKind at hlk; split at hlk <;> simp_all
  rcases hb_cases with rfl | rfl <;>
    simp only [uopLoadKind, Option.some.injEq] at hlk <;> subst hlk <;> decide

private theorem kg_merge_d (v : Word) :
    StoreKind.merge .w v 0 v = v := by
  unfold StoreKind.merge replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]

set_option maxHeartbeats 4000000 in
private theorem kg_merge_w (old v : Word) (b : Nat) (hb : b = 0 ∨ b = 4) :
    StoreKind.merge .b (StoreKind.merge .w old b v) b v = StoreKind.merge .w old b v := by
  unfold StoreKind.merge replaceWord32 replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rcases hb with rfl | rfl <;> interval_cases i <;> simp [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat]
private theorem kg_d_then_w (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.d.width = true) :
    accessValid a StoreKind.w.width = true ∧
    ∀ x, (StoreKind.w.write (StoreKind.d.write s a v) a v).getMem x = (StoreKind.d.write s a v).getMem x := by
  change accessValid a 8 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have ha : alignToDword a = a := by
    apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
  have hb : byteOffset a = 0 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 4 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), ha, hb]
  change ((s.setMem a v).setMem a _).getMem x = (s.setMem a v).getMem x
  rw [show StoreKind.d.write s a v = s.setMem a v from rfl, setMem_getMem_self, kg_merge_d]
  by_cases hx : x = a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

private theorem kg_w_then_b (s : MachineState) (a v : Word) (hv : accessValid a StoreKind.w.width = true) :
    accessValid a StoreKind.b.width = true ∧
    ∀ x, (StoreKind.b.write (StoreKind.w.write s a v) a v).getMem x = (StoreKind.w.write s a v).getMem x := by
  change accessValid a 4 = true at hv
  unfold accessValid rangeValid at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hb : byteOffset a = 0 ∨ byteOffset a = 4 := by rw [byteOffset_eq]; omega
  constructor
  · change accessValid a 1 = true
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  intro x
  rw [StoreKind.write_sub _ _ _ _ (by decide), StoreKind.write_sub _ _ _ _ (by decide)]
  rw [setMem_getMem_self, kg_merge_w _ _ _ hb]
  by_cases hx : x = alignToDword a
  · subst hx; simp only [setMem_getMem_self]
  · exact setMem_getMem_ne _ _ hx

def KgStoreRun (k : Nat) (sk : StoreKind) (cycles : Nat) : Prop :=
  ∀ (h : MachineState), h.pc = PV k → accessValid (h.getReg .x7) sk.width = true →
    ∃ h', Steps emuKeygenImage h cycles cycles h' ∧
      h'.pc = PC_VM_FETCH ∧
      (∀ r : Reg, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, h'.getMem a = (sk.write h (h.getReg .x7) (h.getReg .x11)).getMem a)

def kgHasStore (k : Nat) (sk : StoreKind) : Bool :=
  match vmKgCode[k]? with
  | some w =>
    match decodeInstruction w with
    | some i =>
      match classify i with
      | some (.store sk' .x7 .x11 0#64) => sk' == sk && instructionCycles i == 1
      | _ => false
    | none => false
  | none => false

private theorem kg_prepend_store {k cyc : Nat} {sk sk' : StoreKind}
    (hok : kgHasStore k sk = true) (next : KgStoreRun (k + 1) sk' cyc)
    (collapse : ∀ s a v, accessValid a sk.width = true →
      accessValid a sk'.width = true ∧ ∀ x, (sk'.write (sk.write s a v) a v).getMem x = (sk.write s a v).getMem x) :
    KgStoreRun k sk (1 + cyc) := by
  intro h hpc hv
  unfold kgHasStore at hok
  split at hok; case h_2 => cases hok
  rename_i w hw
  split at hok; case h_2 => cases hok
  rename_i i hdec
  split at hok; case h_2 => cases hok
  rename_i sk0 hcl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨rfl, hcyc⟩ := hok
  have hf1 : fetch emuKeygenImage h = some i := (vm_fetch_word k w hw h hpc).trans hdec
  have hm1 : (Micro.store sk0 .x7 .x11 0#64).exec h =
      some ((sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)) := by
    simp only [Micro.exec, BitVec.add_zero, hv, ↓reduceIte]; rfl
  have st1 := Steps.of_eq (Steps.of_micro hf1 hcl hm1) rfl hcyc
  set h1 := (sk0.write h (h.getReg .x7) (h.getReg .x11)).setPC (h.pc + 4#64)
  have h1_pc : h1.pc = PV (k + 1) := by
    change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hreg : ∀ r, h1.getReg r = h.getReg r := by
    intro r; unfold h1; cases sk0 <;> rfl
  obtain ⟨hv', collapse'⟩ := collapse h (h.getReg .x7) (h.getReg .x11) hv
  obtain ⟨h2, st2, h2pc, h2reg, h2mem⟩ := next h1 h1_pc (by rw [hreg]; exact hv')
  refine ⟨h2, st1.trans st2, h2pc, fun r => (h2reg r).trans (hreg r), ?_⟩
  intro a
  rw [h2mem, hreg, hreg]
  exact Eq.trans (by unfold h1; cases sk' <;> rfl) (collapse' a)

private theorem kg_plain_store {k : Nat} {sk : StoreKind} (hok : storeHandlerOk k sk = true) :
    KgStoreRun k sk 2 := fun _ hpc hv => step_store_op hok hpc hv

theorem store_dispatch_ok :
    ∀ b, 140 ≤ b → b < 152 → ∀ sk : StoreKind, uopStoreKind b = some sk →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (114 + b / 4) ∧
      ∃ cyc ≤ 4, KgStoreRun (114 + b / 4) sk cyc := by
  intro b h1 h2 sk hsk
  interval_cases b <;> simp only [uopStoreKind, Option.some.injEq, reduceCtorEq] at hsk <;> subst hsk
  · exact ⟨by decide, 3, by decide, kg_prepend_store (by decide)
      (kg_plain_store (by decide)) kg_d_then_w⟩
  · exact ⟨by decide, 2, by decide, kg_plain_store (by decide)⟩

def BranchRun (k : Nat) (op : CmpOp) : Prop :=
  ∀ h : MachineState, h.pc = PV k →
    ∃ n, n ≤ 3 ∧ Steps emuKeygenImage h n n
      (if op.eval (h.getReg .x10) (h.getReg .x11) then h.setPC PC_VM_BR_TAKEN
       else h.setPC PC_VM_FETCH)

private theorem plain_branch {k : Nat} {op : CmpOp} (hok : branchHandlerOk k op = true) :
    BranchRun k op := fun h hpc => by
  obtain ⟨n, hn, st⟩ := step_branch_op hok hpc
  cases hc : op.eval (h.getReg .x10) (h.getReg .x11) <;> simp_all <;> exact ⟨n, by omega, st⟩

private def firstTest (k : Nat) (op : CmpOp) : Bool :=
  match vmKgCode[k]? with
  | some wb =>
    match decodeInstruction wb with
    | some ib =>
      match classify ib with
      | some (.branch op' .x10 .x11 off) =>
        op' == op && instructionCycles ib == 1 && PV k + off == PC_VM_BR_TAKEN
      | _ => false
    | _ => false
  | _ => false

private theorem shared_branch {k : Nat} {op next : CmpOp} (first : firstTest k op = true)
    (second : branchHandlerOk (k + 1) next = true)
    (miss : ∀ a b : Word, op.eval a b ≠ true → next.eval a b ≠ true) :
    BranchRun k op := fun h hpc => by
  unfold firstTest at first
  split at first; case h_2 => cases first
  rename_i wb hwb
  split at first; case h_2 => cases first
  rename_i ib hdb
  split at first; case h_2 => cases first
  rename_i op' off hcb
  simp only [Bool.and_eq_true, beq_iff_eq] at first
  obtain ⟨⟨rfl, hcyc⟩, htgt⟩ := first
  have hfb : fetch emuKeygenImage h = some ib := by rw [vm_fetch_word k wb hwb h hpc, hdb]
  by_cases hcond : op'.eval (h.getReg .x10) (h.getReg .x11) = true
  · refine ⟨1, by decide, ?_⟩
    rw [if_pos hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC PC_VM_BR_TAKEN) := by
      simp only [Micro.exec, hcond, ↓reduceIte, hpc, htgt]
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1; exact st1
  · rw [if_neg hcond]
    have hmb : (Micro.branch op' .x10 .x11 off).exec h = some (h.setPC (h.pc + 4#64)) := by
      simp only [Micro.exec, if_neg hcond]; rfl
    have st1 := Steps.of_micro hfb hcb hmb; rw [hcyc] at st1
    have h1_pc : (h.setPC (h.pc + 4#64)).pc = PV (k + 1) := by
      change h.pc + 4#64 = PV (k + 1); rw [hpc]; apply BitVec.eq_of_toNat_eq
      simp only [PV, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨n2, hn2, st2⟩ := step_branch_op second h1_pc
    rw [if_neg (show next.eval ((h.setPC (h.pc + 4#64)).getReg .x10)
      ((h.setPC (h.pc + 4#64)).getReg .x11) ≠ true from miss _ _ hcond)] at st2
    have hset : (h.setPC (h.pc + 4#64)).setPC PC_VM_FETCH = h.setPC PC_VM_FETCH := by
      simp [MachineState.setPC]
    exact ⟨1 + n2, by omega, hset ▸ (st1.trans st2)⟩

theorem branch_dispatch_ok :
    ∀ b, 152 ≤ b → b < 176 → ∀ op, uopCmpOp b = some op →
      ((PC_HANDLERS_BASE + BitVec.ofNat 64 b) &&& ~~~1#64) = PV (114 + b / 4) ∧
      BranchRun (114 + b / 4) op := by
  intro b hlo hhi op hop
  have hb_cases : b = 152 ∨ b = 156 ∨ b = 164 ∨ b = 168 := by
    unfold uopCmpOp at hop; split at hop <;> simp_all
  rcases hb_cases with rfl | rfl | rfl | rfl <;>
    simp only [uopCmpOp, Option.some.injEq] at hop <;> subst hop <;> refine ⟨by decide, ?_⟩
  · apply shared_branch (next := .eq) (by decide) (by decide)
    intro a b h he; simp [CmpOp.eval] at he; subst b; simp [CmpOp.eval, BitVec.ult] at h
  · exact plain_branch (by decide)
  · apply shared_branch (next := .ltu) (by decide) (by decide)
    intro a b h; simp [CmpOp.eval] at h; subst b; simp [CmpOp.eval, BitVec.ult]
  · exact plain_branch (by decide)

theorem emu_ordinary_step {h g g' : MachineState} {i : Instruction}
    (hm : HostMatches kgUops64 h g)
    (hf : fetch keygenImage g = some i)
    (hs : ordinaryStep g i = some g')
    (hsafe : SafeInstr g i) :
    ∃ h' k c, k ≤ 30 ∧ c ≤ 30 ∧ Steps emuKeygenImage h k c h' ∧
      HostMatches kgUops64 h' g' := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : keygenImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < keygenCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : keygenCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    set u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    have hne_ecall : i ≠ .base .ECALL := ordinaryStep_ne_ecall hs
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    cases hcl : classify i with
    | none =>
      cases i with
      | base j =>
        cases j <;> first | exact absurd rfl hne_ecall | (simp [hcl] at hok)
      | word _ _ _ _ => simp [hcl] at hok
      | sraiw _ _ _ => simp [hcl] at hok
    | some m =>
      have hm_match : uopMatchesMicro idx u m = true := by
        cases i with
        | base j =>
          cases j <;> first | exact absurd rfl hne_ecall | (simpa [hcl] using hok)
        | word _ _ _ _ => simpa [hcl] using hok
        | sraiw _ _ _ => simpa [hcl] using hok
      have hm_exec : m.exec g = some g' := (classify_sound hcl g).symm.trans hs
      cases m with
      | alu rd op a b =>
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        cases a <;> cases b <;> simp [uopMatchesMicro] at hm_match
        case reg.reg rs1 rs2 =>
          obtain ⟨⟨⟨hbop, hnu⟩, hrd⟩, hpair⟩ := hm_match
          obtain ⟨a, b, hrs1, hrs2, hval⟩ :
              ∃ a b : Reg, uopRs1_8 u = 8 * a.toNat ∧ uopRs2_8 u = 8 * b.toNat ∧
                op.eval (g.getReg a) (g.getReg b) = op.eval (g.getReg rs1) (g.getReg rs2) := by
            rcases hpair with ⟨h1, h2⟩ | ⟨⟨hc, h1⟩, h2⟩
            · exact ⟨rs1, rs2, h1, h2, rfl⟩
            · exact ⟨rs2, rs1, h1, h2, uopCommutative_sound hc _ _⟩
          have hb24 : uopBase u < 124 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb24 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1, hval] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) (g.getReg rs2))).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case reg.imm rs1 v =>
          obtain ⟨⟨⟨⟨⟨hbop, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          have hb24 : uopBase u < 124 := by
            unfold uopBinOp at hbop; split at hbop <;> simp_all
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := alu_dispatch_ok (uopBase u) hb24 op hbop
          rw [hpc_alu] at hd_pc
          have sta := step_alu_op halu hd_pc; rw [hd_a0, hd_a1] at sta
          set ha := (hd.setReg .x10 (op.eval (g.getReg rs1) v)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
        case imm.imm v v0 =>
          cases op <;> simp at hm_match
          obtain ⟨⟨⟨⟨⟨⟨hv0, hb0⟩, hu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
          subst hv0
          obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                  _, hd_a0, hd_a1, hd_t3, _, hd_mem⟩ :=
            step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
          rw [hu, himm] at hd_a1; simp only [↓reduceIte] at hd_a1
          rw [getReg_x0_eq_zero] at hd_a0
          rw [hb0] at hd_pc
          have hd_pc' : hd.pc = PV 121 := hd_pc.trans (by decide)
          have sta := step_alu_op (op := .add) (cyc := 1) (by decide) hd_pc'
          rw [hd_a0, hd_a1] at sta
          have hv_eq : BinOp.eval .add 0#64 v = BinOp.eval .add v 0#64 := by
            simp only [BinOp.eval, BitVec.zero_add, BitVec.add_zero]
          rw [hv_eq] at sta
          set ha := (hd.setReg .x10 (BinOp.eval .add v 0#64)).setPC PC_VM_WB
          obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
            step_vm_wb (h := ha) hm rfl
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
              (setReg_x10_setPC_getReg_eq _ _ _)
              ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
          exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩
      | load lk rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hblk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hbrng : 124 ≤ uopBase u ∧ uopBase u < 140 := by
          unfold uopLoadKind at hblk; split at hblk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        obtain ⟨hpc_ld, hldok⟩ := load_dispatch_ok (uopBase u) hbrng.1 hbrng.2 lk hblk
        rw [hpc_ld] at hd_pc
        rw [himm] at hd_t2
        have hv_hd : accessValid (hd.getReg .x7) lk.width = true := by rw [hd_t2]; exact hv
        have stl := step_load_op hldok hd_pc hv_hd
        have hread_eq : lk.read hd (hd.getReg .x7) = lk.read g (g.getReg rs + off) := by
          rw [hd_t2]
          have heq1 : lk.read hd (g.getReg rs + off) = lk.read h (g.getReg rs + off) := by
            cases lk <;> simp only [LoadKind.read, MachineState.getWord32, MachineState.getHalfword, MachineState.getByte, hd_mem]
          exact heq1.trans (hm.read_eq lk hsafe_a)
        rw [hread_eq] at stl
        set hl := (hd.setReg .x10 (lk.read g (g.getReg rs + off))).setPC PC_VM_WB
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hl) hm rfl
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s0)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s1)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s2)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_s4)
            (setReg_x10_setPC_getReg_eq _ _ _)
            ((setReg_x10_setPC_getReg_ne _ _ _ (by decide)).trans hd_t3) hd_mem
        exact ⟨hf', kd + 2 + kw, kd + 2 + kw, by omega, by omega, (std.trans stl).trans stw, hmf⟩
      | store sk rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbsk, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec] at hm_exec
        split at hm_exec; case isFalse => cases hm_exec
        rename_i hv
        simp only [Option.some.injEq] at hm_exec; subst hm_exec
        have hsafe_a : SafeWord (g.getReg rs1 + off) := by
          cases i with
          | base j =>
            cases j <;> simp only [classify, Option.some.injEq, reduceCtorEq] at hcl
            all_goals
              (injection hcl with h1 h2 h3 h4
               cases h1; subst h2 h3 h4; simpa [SafeInstr, memAccess] using hsafe)
          | word _ _ _ _ => simp [classify] at hcl
          | sraiw _ _ _ => simp [classify] at hcl
        have hbrng : 140 ≤ uopBase u ∧ uopBase u < 152 := by
          unfold uopStoreKind at hbsk; split at hbsk <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, hd_a1, _, _, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        rw [himm] at hd_t2
        obtain ⟨hdisp, ks, hks, hst_ok⟩ := store_dispatch_ok (uopBase u) hbrng.1 hbrng.2 sk hbsk
        have hd_pc' : hd.pc = PV (114 + uopBase u / 4) := hd_pc.trans hdisp
        have hv_hd : accessValid (hd.getReg .x7) sk.width = true := by rw [hd_t2]; exact hv
        obtain ⟨hf', st_s, hf_pc, hf_reg, hf_mem⟩ := hst_ok hd hd_pc' hv_hd
        have hmem_write : ∀ a : Word, hf'.getMem a = (sk.write hd (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a => by
          rw [hf_mem a, hd_t2, hd_a1]
        have halign_d : sk = .d → alignToDword (g.getReg rs1 + off) = g.getReg rs1 + off := by
          intro hskd; subst hskd
          have hv8 : accessValid (g.getReg rs1 + off) 8 = true := hv
          unfold accessValid at hv8; simp only [Bool.and_eq_true] at hv8
          have hm8 : (g.getReg rs1 + off).toNat % 8 = 0 := by
            have := hv8.2; simp only [decide_eq_true_eq] at this; exact this
          apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat]; omega
        have hwrite_ne' : ∀ a : Word, a ≠ alignToDword (g.getReg rs1 + off) →
            hf'.getMem a = hd.getMem a := fun a hne => by
          rw [hmem_write a]
          cases sk with
          | d =>
            simp only [StoreKind.write]
            have hne' : a ≠ g.getReg rs1 + off := by rw [← halign_d rfl]; exact hne
            exact setMem_getMem_ne hd _ hne'
          | w => simp only [StoreKind.write, MachineState.setWord32]; exact setMem_getMem_ne hd _ hne
          | h => simp only [StoreKind.write, MachineState.setHalfword]; exact setMem_getMem_ne hd _ hne
          | b => simp only [StoreKind.write, MachineState.setByte]; exact setMem_getMem_ne hd _ hne
        have hwrite_eq : ∀ a : Word, SafeWord a →
            hf'.getMem a = (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getMem a := fun a hsa => by
          rw [hmem_write a]
          have haddr_mem : hd.getMem (alignToDword (g.getReg rs1 + off)) = g.getMem (alignToDword (g.getReg rs1 + off)) := by
            rw [hd_mem]; exact hm.memH _ (safeWord_alignToDword hsafe_a)
          have ha_mem : hd.getMem a = g.getMem a := by rw [hd_mem]; exact hm.memH a hsa
          cases sk with
          | d =>
            simp only [StoreKind.write]
            by_cases he : a = g.getReg rs1 + off
            · subst he; simp only [setMem_getMem_self]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | w =>
            simp only [StoreKind.write, MachineState.setWord32]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | h =>
            simp only [StoreKind.write, MachineState.setHalfword]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
          | b =>
            simp only [StoreKind.write, MachineState.setByte]
            by_cases he : a = alignToDword (g.getReg rs1 + off)
            · subst he; simp only [setMem_getMem_self, haddr_mem]
            · rw [setMem_getMem_ne _ _ he, setMem_getMem_ne _ _ he, ha_mem]
        have hg_reg_sk : ∀ r : Reg, (sk.write g (g.getReg rs1 + off) (g.getReg rs2)).getReg r = g.getReg r := by
          intro r; cases sk <;> simp [StoreKind.write, MachineState.setWord32, MachineState.setHalfword, MachineState.setByte, MachineState.setMem, MachineState.getReg]
        refine ⟨hf', kd + ks, kd + ks, by omega, by omega, std.trans st_s, ?_⟩
        exact {
          pcH := hf_pc
          s0H := (hf_reg .x8).trans hd_s0
          s1H := (hf_reg .x9).trans hd_s1
          s2H := (hf_reg .x18).trans hd_s2
          s4H := (hf_reg .x20).trans hd_s4
          uopsH := fun idx' hi' => by
            have hi1130 : idx' < 1123 := by have hlen : kgUops64.length = 1123 := (by decide +kernel); omega
            rw [hwrite_ne' _ (safe_align_ne_uop _ hsafe_a idx' hi1130), hd_mem]; exact hm.uopsH idx' hi'
          regsH := fun r => by
            rw [hwrite_ne' _ (reg_align_ne_safe _ (safeWord_alignToDword hsafe_a) r).symm,
              hd_mem, MachineState.getReg_setPC, hg_reg_sk]; exact hm.regsH r
          memH := fun a ha => (hwrite_eq a ha).trans (MachineState.getMem_setPC).symm }
      | branch op rs1 rs2 off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hbop, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        have hbrng : 152 ≤ uopBase u ∧ uopBase u < 176 := by
          unfold uopCmpOp at hbop; split at hbop <;> simp_all
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, hd_a0, hd_a1, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rd := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hnu] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
        obtain ⟨hpc_br, hbrok⟩ := branch_dispatch_ok (uopBase u) hbrng.1 hbrng.2 op hbop
        rw [hpc_br] at hd_pc
        obtain ⟨nb, hnb, stb⟩ := hbrok hd hd_pc
        rw [hd_a0, hd_a1] at stb
        by_cases hcond : op.eval (g.getReg rs1) (g.getReg rs2) = true
        · rw [if_pos hcond] at stb ⊢
          obtain ⟨hf', stt, hmf⟩ :=
            step_vm_br_taken (h := hd.setPC PC_VM_BR_TAKEN) hm rfl
              hd_s0 hd_s1 hd_s2 hd_s4 hd_t3 hd_t6 hd_mem
          rw [himm] at hmf
          exact ⟨hf', kd + nb + 2, kd + nb + 2, by omega, by omega, (std.trans stb).trans stt, hmf⟩
        · rw [if_neg hcond] at stb ⊢
          refine ⟨hd.setPC PC_VM_FETCH, kd + nb, kd + nb, by omega, by omega, std.trans stb, ?_⟩
          exact {
            pcH := rfl, s0H := hd_s0, s1H := hd_s1, s2H := hd_s2, s4H := hd_s4
            uopsH := fun j hj => (hd_mem _).trans (hm.uopsH j hj)
            regsH := fun r => (hd_mem _).trans (hm.regsH r)
            memH := fun a ha => (hd_mem a).trans (hm.memH a ha) }
      | jal rd off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨hb48, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                _, _, _, hd_t3, hd_t6, hd_mem⟩ :=
          step_fetch_disp (rs1 := .x0) (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb48] at hd_pc
        have hd_pc' : hd.pc = PV 114 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jal (by decide) hd hd_pc' trivial
        set hj := b_h_jal.res.toState hd
        have hj_s2 : hj.getReg .x18 = g.pc + off := by
          have hidxpc : guestPC idx = g.pc := by
            unfold guestPC
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := g.pc.isLt; unfold idx; omega)]
            unfold idx
            omega
          change hd.getReg .x20 + 1936#64 + hd.getReg .x31 = g.pc + off
          rw [hd_s4, hd_t6, show PC_HANDLERS_BASE + 1936#64 = jumpOrigin from rfl, himm, hidxpc]
        obtain ⟨hf', kw, hkw, stw, hmf⟩ :=
          step_vm_wb (h := hj) hm rfl hd_s0 hd_s1 hj_s2 hd_s4 hd_s2 hd_t3 hd_mem
        exact ⟨hf', kd + 3 + kw, kd + 3 + kw, by omega, by omega, (std.trans stj).trans stw, hmf⟩
      | jalr rd rs off =>
        simp only [uopMatchesMicro, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm_match
        obtain ⟨⟨⟨⟨⟨⟨hr0, hb51⟩, hnu⟩, hrd⟩, hrs1⟩, hrs2⟩, himm⟩ := hm_match
        subst rd
        simp only [Micro.exec, Option.some.injEq] at hm_exec; subst hm_exec
        obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
                hd_t2, _, _, hd_t3, _, hd_mem⟩ :=
          step_fetch_disp (rs2 := .x0) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
        rw [hb51] at hd_pc
        have hd_pc' : hd.pc = PV 158 := hd_pc.trans (by decide)
        have stj := vmBlk b_h_jalr (by decide) hd hd_pc' trivial
        set hj := b_h_jalr.res.toState hd
        have hj_s2 : hj.getReg .x18 = (g.getReg rs + off) &&& ~~~1#64 := by
          change hd.getReg .x7 &&& 0xfffffffffffffffe#64 = _
          rw [hd_t2, himm]; rfl
        refine ⟨hj, kd + 2, kd + 2, by omega, by omega, std.trans stj,
          { pcH := rfl, s0H := hd_s0, s1H := hd_s1, s2H := hj_s2, s4H := hd_s4,
            uopsH := fun i hi => (hd_mem _).trans (hm.uopsH i hi),
            regsH := fun r => (hd_mem _).trans (hm.regsH r),
            memH := fun a ha => (hd_mem a).trans (hm.memH a ha) }⟩

/-- Reaching the host `ecall` instruction from `PC_VM_FETCH` when the cold guest is at `ECALL`. -/
theorem emu_ecall_pre {h g : MachineState}
    (hm : HostMatches kgUops64 h g)
    (hf : fetch keygenImage g = some (.base .ECALL)) :
    ∃ h' k, k ≤ 25 ∧ Steps emuKeygenImage h k k h' ∧
      fetch emuKeygenImage h' = some (.base .ECALL) ∧
      h'.pc = PV 162 ∧
      h'.getReg .x8  = 0xfce000#64 ∧
      h'.getReg .x9  = VM_REGS ∧
      h'.getReg .x18 = g.pc + 4#64 ∧
      h'.getReg .x20 = PC_HANDLERS_BASE ∧
      h'.getReg .x5  = g.getReg .x5 ∧
      h'.getReg .x10 = g.getReg .x10 ∧
      h'.getReg .x11 = g.getReg .x11 ∧
      h'.getReg .x12 = g.getReg .x12 ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  unfold fetch at hf
  by_cases hgpc : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0
  case neg => simp [hgpc] at hf
  simp only [hgpc, and_self, ↓reduceIte] at hf
  set idx := (g.pc.toNat - 0x1000) / 4
  cases hget : keygenImage.code[idx]? with
  | none => rw [hget] at hf; cases hf
  | some w =>
    rw [hget] at hf
    have hidx : idx < keygenCode.length := (List.getElem?_eq_some_iff.mp hget).1
    have hw_eq : keygenCode[idx]'hidx = w := (List.getElem?_eq_some_iff.mp hget).2
    have hok := kgUops_ok_get idx hidx
    rw [hw_eq] at hok
    set u := kgUops64[idx]'(by rw [kgUops_len]; exact hidx)
    have hu_at : u = kgUops64[idx]'(by rw [kgUops_len]; exact hidx) := rfl
    dsimp only at hf
    unfold uopOk at hok
    rw [hf] at hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hop, hrd⟩, hrs1⟩, hrs2⟩, _⟩ := hok
    have hbase : uopBase u = 184 := by unfold uopBase; rw [hop]
    obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
            _, hd_a0, hd_a1, _, _, hd_mem⟩ :=
      step_fetch_disp (rd := .x0) (rs1 := .x10) (rs2 := .x11) hm ⟨hgpc.1, hgpc.2, rfl⟩ hidx hu_at hrd hrs1 hrs2
    have him : uopUseImm u = false := by unfold uopUseImm; rw [hop]; decide
    rw [him] at hd_a1
    simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
    rw [hbase] at hd_pc
    have hd_pc' : hd.pc = PV 160 := hd_pc.trans (by decide)
    have hobl : b_h_ecall_ld.res.obligs hd := by
      simp only [Result.obligs, b_h_ecall_ld.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd_s1]
      exact ⟨reg_ptr_valid .x12, reg_ptr_valid .x5⟩
    have ste := vmBlk b_h_ecall_ld (by decide) hd hd_pc' hobl
    set he := b_h_ecall_ld.res.toState hd
    have hfe : fetch emuKeygenImage he = some (.base .ECALL) := by
      rw [vm_fetch_word 162 0x00000073#32 (by decide) he rfl]; rfl
    refine ⟨he, kd + 2, by omega, std.trans ste, hfe, rfl,
      hd_s0, hd_s1, hd_s2, hd_s4, ?_, ?_, ?_, ?_, hd_mem⟩
    · change hd.getMem (hd.getReg .x9 + 40#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x5
    · exact hd_a0
    · exact hd_a1
    · change hd.getMem (hd.getReg .x9 + 96#64) = _; rw [hd_s1, hd_mem]; exact hm.regsH .x12

/-- Complete `HASH` ecall simulation across `writeHash` + `j vm_fetch`. -/
theorem emu_hash_post {h h0 g : MachineState} (ans : BitVec 256)
    (hm : HostMatches kgUops64 h0 g)
    (hpc : h.pc = PV 162)
    (hs0 : h.getReg .x8  = 0xfce000#64)
    (hs1 : h.getReg .x9  = VM_REGS)
    (hs2 : h.getReg .x18 = g.pc + 4#64)
    (hs4 : h.getReg .x20 = PC_HANDLERS_BASE)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    ∃ h', Steps emuKeygenImage (writeHash h ans) 1 1 h' ∧
      HostMatches kgUops64 h' (writeHash g ans) := by
  have hpc' : (writeHash h ans).pc = PV 163 := by
    change h.pc + 4#64 = PV 163; rw [hpc]; decide
  have stj := vmBlk b_h_ecall_j (by decide) (writeHash h ans) hpc' trivial
  set h' := b_h_ecall_j.res.toState (writeHash h ans)
  have hdst_rng : (g.getReg .x12).toNat + 32 ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.2
  have hdst_safe : ∀ j < 4, SafeWord (g.getReg .x12 + BitVec.ofNat 64 (8 * j)) := by
    intro j hj
    unfold SafeWord
    have hadd : (g.getReg .x12 + BitVec.ofNat 64 (8 * j)).toNat = (g.getReg .x12).toNat + 8 * j := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [MEMORY_BYTES] at hdst_rng; omega
    rw [hadd]
    rcases hsafe.2 with hlo | hhi
    · left; omega
    · right; omega
  have hwrite_ne : ∀ a : Word, (∀ j < 4, a ≠ g.getReg .x12 + BitVec.ofNat 64 (8 * j)) →
      (writeHash h ans).getMem a = h0.getMem a := by
    intro a hne
    unfold writeHash
    rw [MachineState.getMem_setPC, h12]
    have hstep : ∀ (s : MachineState) (base : Word) (ws : List Word),
        (∀ j < ws.length, a ≠ base + BitVec.ofNat 64 (8 * j)) →
        (s.writeWords base ws).getMem a = s.getMem a := by
      intro s base ws
      induction ws generalizing s base with
      | nil => intro _; rfl
      | cons w ws ih =>
        intro hne'
        simp only [MachineState.writeWords]
        rw [ih _ _ (fun j hj => by
          have := hne' (j + 1) (by simp; omega)
          have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [heq]; exact this)]
        exact setMem_getMem_ne _ _ (by simpa using hne' 0 (by simp))
    rw [hstep h (g.getReg .x12) _ (by simpa using hne), hmem a]
  have hwrite_eq : ∀ a : Word, SafeWord a → (writeHash h ans).getMem a = (writeHash g ans).getMem a := by
    intro a ha
    unfold writeHash
    rw [MachineState.getMem_setPC, MachineState.getMem_setPC, h12]
    have hgo : ∀ (s1 s2 : MachineState) (base : Word) (ws : List Word),
        s1.getMem a = s2.getMem a →
        (s1.writeWords base ws).getMem a = (s2.writeWords base ws).getMem a := by
      intro s1 s2 base ws
      induction ws generalizing s1 s2 base with
      | nil => intro heq; exact heq
      | cons w ws ih =>
        intro heq
        simp only [MachineState.writeWords]
        apply ih
        by_cases hhit : a = base
        · subst hhit; simp [MachineState.setMem, MachineState.getMem]
        · rw [setMem_getMem_ne _ _ hhit, setMem_getMem_ne _ _ hhit, heq]
    exact hgo h g (g.getReg .x12) _ ((hmem a).trans (hm.memH a ha))
  have h'_mem : ∀ a, h'.getMem a = (writeHash h ans).getMem a := fun _ => rfl
  refine ⟨h', stj, ?_⟩
  exact {
    pcH := rfl, s0H := hs0, s1H := hs1, s2H := hs2, s4H := hs4
    uopsH := fun idx hi => by
      have hi1130 : idx < 1123 := by have hlen : kgUops64.length = 1123 := (by decide +kernel); omega
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        safe_align_ne_uop _ (hdst_safe j hj) idx hi1130 (by rw [← uop_ptr_align idx hi1130]; exact congrArg alignToDword heq))]
      exact hm.uopsH idx hi
    regsH := fun r => by
      rw [h'_mem, hwrite_ne _ (fun j hj heq =>
        reg_align_ne_safe _ (hdst_safe j hj) r heq.symm), writeHash_getReg]
      exact hm.regsH r
    memH := fun a ha => (h'_mem a).trans (hwrite_eq a ha) }

theorem emu_hash_input_eq {h h0 g : MachineState}
    (hm : HostMatches kgUops64 h0 g)
    (h10 : h.getReg .x10 = g.getReg .x10)
    (h11 : h.getReg .x11 = g.getReg .x11)
    (h12 : h.getReg .x12 = g.getReg .x12)
    (hmem : ∀ a, h.getMem a = h0.getMem a)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g) :
    hashArgumentsValid h = true ∧ hashInput h = hashInput g := by
  have hv_h : hashArgumentsValid h = true := by
    unfold hashArgumentsValid at hv ⊢; rw [h10, h11, h12]; exact hv
  refine ⟨hv_h, ?_⟩
  have hrng : (g.getReg .x10).toNat + (g.getReg .x11).toNat ≤ MEMORY_BYTES := by
    unfold hashArgumentsValid rangeValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  have hdiv : 64 * ((g.getReg .x11).toNat / 64 - 1 + 1) = (g.getReg .x11).toNat := by
    unfold hashArgumentsValid at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    omega
  have hrb : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
      readBuffer g (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
    have h1 : readBuffer h (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) =
        readBuffer h0 (g.getReg .x10).toNat (64 * ((g.getReg .x11).toNat / 64 - 1 + 1)) := by
      unfold readBuffer; congr 1; apply Finset.sum_congr rfl
      intro i _; simp only [MachineState.getByte, hmem]
    rw [h1]
    apply hm.readBuffer_eq
    rw [hdiv]
    rcases hsafe.1 with h1 | h2
    · exact .inl h1
    · exact .inr ⟨h2, by simp only [MEMORY_BYTES] at hrng; omega⟩
  unfold hashInput; dsimp only
  have h10n : (h.getReg .x10).toNat = (g.getReg .x10).toNat := congrArg BitVec.toNat h10
  have h11n : (h.getReg .x11).toNat = (g.getReg .x11).toNat := congrArg BitVec.toNat h11
  generalize (h.getReg .x10).toNat = a10 at h10n ⊢
  generalize (h.getReg .x11).toNat = a11 at h11n ⊢
  subst h10n h11n
  exact congrArg (fun b => (⟨(g.getReg .x11).toNat / 64 - 1, b⟩ : Query)) hrb

end ShrincsGolfCandidate.S2769.Machine.Vm

end -- VmExec

section -- VmBoot
/-!
# RV64IM Bytecode VM v2.5 Boot Unpacker Verification (`VmBoot.lean`)

Proves that `emuKeygenImage`'s 171w VM boot unpacker (`PV 0 .. PV 93`) starting from `emuKgInit sk`
reaches `PC_VM_FETCH` (`PV 94`) in at most `1,900,000` steps (and equal cycles), producing a
machine state satisfying `HostMatches kgUops64 h_boot (natKgInit sk)`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem vmKgData_len : vmKgData.length = 2207 := emuKeygen_dataLen

/-! ### Initial states -/

def emuKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase emuKeygenImage))

def natKgInit (sk : SecretKey) : MachineState :=
  ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage))

/-! ### Symbolic block witnesses for `CODE_vm_boot` (`PV 0 .. PV 93`) -/

shrincs_block b_boot_init    := symRun {} ((vmKgCode.drop 0).take 4)    (PV 0)   15
shrincs_block b_bl_chk       := symRun {} ((vmKgCode.drop 4).take 1)    (PV 4)   10
shrincs_block b_bl_tag       := symRun {} ((vmKgCode.drop 5).take 2)    (PV 5)   10
shrincs_block b_bl_lz_chk    := symRun {} ((vmKgCode.drop 9).take 1)   (PV 9)  10
shrincs_block b_lz_dist_call := symRun {} ((vmKgCode.drop 10).take 2)   (PV 10)  10
shrincs_block b_lz_ptr_bias  := symRun {} ((vmKgCode.drop 12).take 7)  (PV 12)  20
shrincs_block b_lz_set1      := symRun {} ((vmKgCode.drop 19).take 1)  (PV 19)  10
shrincs_block b_lz_cp        := symRun {} ((vmKgCode.drop 20).take 7)   (PV 20)  15
shrincs_block b_lz_end       := symRun {} ((vmKgCode.drop 27).take 1)   (PV 27)  10
shrincs_block b_lit_op       := symRun {} ((vmKgCode.drop 28).take 3)   (PV 28)  10
shrincs_block b_lit_rd_call  := symRun {} ((vmKgCode.drop 31).take 1)   (PV 31)  10
shrincs_block b_lit_rd_st    := symRun {} ((vmKgCode.drop 32).take 3)   (PV 32)  10
shrincs_block b_lit_skip := symRun {} ((vmKgCode.drop 33).take 2) (PV 33) 10
shrincs_block b_lit_rs1_b1   := symRun {} ((vmKgCode.drop 35).take 1)   (PV 35)  10
shrincs_block b_lit_rs1_call := symRun {} ((vmKgCode.drop 36).take 1)   (PV 36)  10
shrincs_block b_lit_rs1_st   := symRun {} ((vmKgCode.drop 37).take 1)   (PV 37)  10
shrincs_block b_lit_rs2_chk  := symRun {} ((vmKgCode.drop 38).take 2)   (PV 38)  10
shrincs_block b_lit_rs2_call := symRun {} ((vmKgCode.drop 40).take 1)   (PV 40)  10
shrincs_block b_lit_rs2_st   := symRun {} ((vmKgCode.drop 41).take 1)   (PV 41)  10
shrincs_block b_lit_imm_chk0 := symRun {} ((vmKgCode.drop 42).take 2)   (PV 42)  10
shrincs_block b_lit_imm_call := symRun {} ((vmKgCode.drop 44).take 2)   (PV 44)  10
shrincs_block b_lit_imm_chk  := symRun {} ((vmKgCode.drop 46).take 1)   (PV 46)  10
shrincs_block b_lit_imm_rb   := symRun {} ((vmKgCode.drop 47).take 3)   (PV 47)  10
shrincs_block b_lit_imm_sext := symRun {} ((vmKgCode.drop 50).take 2)   (PV 50)  10
shrincs_block b_lit_scale    := symRun {} ((vmKgCode.drop 52).take 3)   (PV 52)  15
shrincs_block b_lit_imm_st   := symRun {} ((vmKgCode.drop 55).take 1)   (PV 55)  10
shrincs_block b_lit_next     := symRun {} ((vmKgCode.drop 56).take 2)   (PV 56)  10
shrincs_block b_rbit_chk     := symRun {} ((vmKgCode.drop 58).take 1)   (PV 58)  10
shrincs_block b_rbit_refill  := symRun {} ((vmKgCode.drop 60).take 2)   (PV 60)  10
shrincs_block b_rbit_ok      := symRun {} ((vmKgCode.drop 62).take 6)   (PV 62)  12
shrincs_block b_rb_init      := symRun {} ((vmKgCode.drop 68).take 1)   (PV 68)  10
shrincs_block b_rb_call      := symRun {} ((vmKgCode.drop 69).take 1)   (PV 69)  10
shrincs_block b_rb_step      := symRun {} ((vmKgCode.drop 70).take 2)   (PV 70)  10
shrincs_block b_rb_ret       := symRun {} ((vmKgCode.drop 72).take 1)   (PV 72)  10
shrincs_block b_huff_reg     := symRun {} ((vmKgCode.drop 73).take 1)   (PV 73)  10
shrincs_block b_hd_init      := symRun {} ((vmKgCode.drop 74).take 2)   (PV 74)  10
shrincs_block b_hd_call      := symRun {} ((vmKgCode.drop 76).take 1)   (PV 76)  10
shrincs_block b_hd_cmp       := symRun {} ((vmKgCode.drop 78).take 4)   (PV 78)  10
shrincs_block b_hd_hit       := symRun {} ((vmKgCode.drop 82).take 1)   (PV 82)  10
shrincs_block b_hd_chk249    := symRun {} ((vmKgCode.drop 84).take 2)   (PV 84)  10
shrincs_block b_hd_ret       := symRun {} ((vmKgCode.drop 87).take 1)   (PV 87)  10
shrincs_block b_boot_done    := symRun {} ((vmKgCode.drop 88).take 3)   (PV 88)  15
shrincs_block b_zero_blob    := symRun {} ((vmKgCode.drop 91).take 3)   (PV 91)  10
shrincs_block b_boot_fin     := symRun {} ((vmKgCode.drop 94).take 2)   (PV 94)  10

/-! ### Helper lemmas for `LBU`, `LB`, byte flags, bias, shift, and packing -/

theorem Steps_of_lbu {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .bu rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_lb {image : Image} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LB rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps image s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LB rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).signExtend 64)).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .load .b rd rs1 (signExtend12 off)) rfl s]
    simp [Micro.exec, hv, LoadKind.read, LoadKind.width]
  exact Steps.step hf hs (Steps.refl _)


private theorem signExtend_byte_bge_zero (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide ((b.toNat &&& 128) = 0) := by
  revert b; decide

private theorem signExtend_byte_bge_zero_lt128 (b : Byte) :
    (!BitVec.slt (b.signExtend 64) 0#64) = decide (b.toNat < 128) := by
  revert b; decide

private theorem signExtend_byte_add_128 (b : Byte) (h : 128 ≤ b.toNat) :
    b.signExtend 64 + 128#64 = BitVec.ofNat 64 (b.toNat - 128) := by
  revert b h; decide

private theorem signExtend_byte_and_15 (b : Byte) :
    (b.signExtend 64 &&& 15#64) = BitVec.ofNat 64 (b.toNat &&& 15) := by
  revert b; decide

private theorem signExtend_byte_and_16 (b : Byte) :
    (b.signExtend 64 &&& 16#64) = BitVec.ofNat 64 (b.toNat &&& 16) := by
  revert b; decide

private theorem signExtend_byte_and_64 (b : Byte) :
    (b.signExtend 64 &&& 64#64) = BitVec.ofNat 64 (b.toNat &&& 64) := by
  revert b; decide

private theorem lz_bit64_zero (flB opB : Byte) (h : flB.toNat &&& 64 = 0) :
    ((flB.signExtend 64 &&& 64#64) <<< ((BitVec.ofNat 64 opB.toNat).toNat % 64)) = 0#64 := by
  rw [signExtend_byte_and_64, h]; simp

private theorem lz_bit64_ne_zero (flB opB : Byte) (h1 : flB.toNat &&& 64 ≠ 0) (h2 : opB.toNat < 58) :
    ((flB.signExtend 64 &&& 64#64) <<< ((BitVec.ofNat 64 opB.toNat).toNat % 64)) ≠ 0#64 := by
  have h64 : flB.toNat &&& 64 = 64 := by
    have := Nat.and_le_right (n := flB.toNat) (m := 64)
    have hmod : (flB.toNat &&& 64) = 0 ∨ (flB.toNat &&& 64) = 64 := by revert flB; decide
    omega
  rw [signExtend_byte_and_64, h64]
  have hsh : (BitVec.ofNat 64 opB.toNat).toNat % 64 = opB.toNat := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hsh]
  intro h0
  have ht := congrArg BitVec.toNat h0
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq] at ht
  have hpow : 64 * 2 ^ opB.toNat < 2 ^ 64 := by
    have : 2 ^ opB.toNat ≤ 2 ^ 57 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [Nat.mod_eq_of_lt hpow] at ht
  have : 0 < 2 ^ opB.toNat := Nat.pow_pos (by decide)
  omega

private theorem signExtend_byte_eq_ofNat (b : Byte) (h : (b.toNat &&& 128) = 0) :
    b.signExtend 64 = BitVec.ofNat 64 b.toNat := by
  revert b h; decide

private theorem signExtend_byte_truncate8 (b : Byte) :
    (b.signExtend 64).truncate 8 = (BitVec.ofNat 64 b.toNat).truncate 8 := by
  revert b; decide

private theorem op_and_neg16 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 0xfffffffffffffff0#64) = BitVec.ofNat 64 (b.toNat &&& 0xf0) := by
  revert b; decide

private theorem op_and_3 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 3#64) = BitVec.ofNat 64 (b.toNat &&& 3) := by
  revert b; decide

private theorem imm_scale_shift_eq (b : Byte) :
    ((0x2030c000#64 >>> ((BitVec.ofNat 64 (b.toNat &&& 28)).toNat % 64)).toNat % 64) =
      immShiftAmt b.toNat := by
  revert b; decide

private theorem byte_and_14 (b : Byte) :
    (BitVec.ofNat 64 b.toNat &&& 28#64) = BitVec.ofNat 64 (b.toNat &&& 28) := by
  revert b; decide

private theorem byte_flag_14_eq0 (b : Byte) :
    ((BitVec.ofNat 64 b.toNat &&& 28#64) == 0#64) = decide (b.toNat &&& 28 = 0) := by
  revert b; decide

private theorem sub_zero_neg_mod64 (w : Nat) (hw : 0 < w) (hw2 : w < 21) :
    ((0#64 - BitVec.ofNat 64 w).toNat % 64) = (64 - w) % 64 := by
  interval_cases w <;> decide

theorem blob_addr_valid (k : Nat) (hk : k < vmKgData.length) :
    accessValid (BitVec.ofNat 64 (VM_DATA_BASE + k)) 1 = true := by
  rw [vmKgData_len] at hk
  apply accessValid_of_nat _ 1
  · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, MEMORY_BYTES]; omega
  · simp only [BitVec.toNat_ofNat]; omega

private theorem replaceByte_zero_noop (w : Word) (bo : Nat) (hbo : bo < 8)
    (hz : extractByte w bo = 0#8) :
    replaceByte w bo ((BitVec.ofNat 64 0).truncate 8) = w := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false]
  by_cases h : bo * 8 ≤ i ∧ i < bo * 8 + 8
  · have hlt : i - bo * 8 < 8 := by omega
    have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i - bo * 8)) hz
    simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and,
      Nat.zero_testBit] at hbit
    have hidx : bo * 8 + (i - bo * 8) = i := by omega
    rw [hidx] at hbit
    simp [hbit]
  · by_cases hge : bo * 8 ≤ i
    · have hnot : ¬ (i < bo * 8) := by omega
      have hge8 : ¬ (i - bo * 8 < 8) := by omega
      have hlt64 : i - bo * 8 < 64 := by omega
      simp [hnot, hlt64, h255 (i - bo * 8) hlt64, hge8]
    · have hlt : i < bo * 8 := by omega
      simp [hlt]

private theorem replaceWord32_1_zero_noop (w : Word) (hz : extractWord32 w 1 = 0#32) :
    replaceWord32 w 1 ((0#64 : Word).truncate 32) = w := by
  unfold replaceWord32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_testBit, Bool.and_false, Bool.or_false, Nat.one_mul]
  by_cases hge : 32 ≤ i
  · have hlt : i - 32 < 32 := by omega
    have hbit := congrArg (fun x : BitVec 32 => x.getLsbD (i - 32)) hz
    simp only [extractWord32, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hlt, decide_true, Bool.true_and,
      Nat.zero_testBit, Nat.mul_one] at hbit
    have hidx : 32 + (i - 32) = i := by omega
    rw [hidx] at hbit
    simp [hbit]
  · have hlt : i < 32 := by omega
    simp [hlt]

private theorem extractByte_replaceByte_ne (w : Word) (bo1 bo2 : Nat) (b : BitVec 8)
    (hne : bo1 ≠ bo2) (h1 : bo1 < 8) (h2 : bo2 < 8) :
    extractByte (replaceByte w bo1 b) bo2 = extractByte w bo2 := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractByte replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  have hlt64 : bo2 * 8 + i < 64 := by omega
  simp only [hlt64, decide_true, Bool.true_and]
  by_cases hge : bo1 * 8 ≤ bo2 * 8 + i
  · have hnot : ¬ (bo2 * 8 + i < bo1 * 8) := by omega
    have hge8 : ¬ (bo2 * 8 + i - bo1 * 8 < 8) := by omega
    have hlt64' : bo2 * 8 + i - bo1 * 8 < 64 := by omega
    have hb0 : b.getLsbD (bo2 * 8 + i - bo1 * 8) = false := by
      simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ bo2 * 8 + i - bo1 * 8)))]
    simp [hnot, hlt64', h255 (bo2 * 8 + i - bo1 * 8) hlt64', hge8, hb0]
  · have hlt : bo2 * 8 + i < bo1 * 8 := by omega
    simp [hlt]

private theorem extractWord32_1_replaceByte_lo (w : Word) (bo : Nat) (b : BitVec 8) (hbo : bo < 4) :
    extractWord32 (replaceByte w bo b) 1 = extractWord32 w 1 := by
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  unfold extractWord32 replaceByte
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.one_mul, Nat.mul_one]
  have hlt64 : 32 + i < 64 := by omega
  have hnot : ¬ (32 + i < bo * 8) := by omega
  have hge8 : ¬ (32 + i - bo * 8 < 8) := by omega
  have hlt64' : 32 + i - bo * 8 < 64 := by omega
  have hb0 : b.getLsbD (32 + i - bo * 8) = false := by
    simp [BitVec.getLsbD, Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 32 + i - bo * 8)))]
  simp [hlt64, hnot, hlt64', h255 (32 + i - bo * 8) hlt64', hge8, hb0]

theorem replace_bytes_word_eq_packUop (w : Word) (op rd8 rs1_8 rs2_8 : Nat)
    (h0 : op < 256) (h1 : rd8 < 256) (h2 : rs1_8 < 256) (h3 : rs2_8 < 256) (imm : Word) :
    replaceWord32
      (replaceByte
        (replaceByte
          (replaceByte
            (replaceByte w 0 ((BitVec.ofNat 64 op).truncate 8))
            1 ((BitVec.ofNat 64 rd8).truncate 8))
          2 ((BitVec.ofNat 64 rs1_8).truncate 8))
        3 ((BitVec.ofNat 64 rs2_8).truncate 8))
      1 (imm.truncate 32) =
    packUop op rd8 rs1_8 rs2_8 imm := by
  have htr : ∀ n < 256, ((BitVec.ofNat 64 n).truncate 8).zeroExtend 64 = BitVec.ofNat 64 n := by
    intro n hn; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold replaceWord32 replaceByte packUop
  simp only [htr op h0, htr rd8 h1, htr rs1_8 h2, htr rs2_8 h3,
    Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  have b_hi : ∀ n < 256, ∀ i, 8 ≤ i → Nat.testBit n i = false := fun n hn i hi =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 0 < 2) hi))
  have h255 : ∀ k < 64, Nat.testBit 255 k = decide (k < 8) := by decide +kernel
  have h32m : ∀ k < 64, Nat.testBit 4294967295 k = decide (k < 32) := by decide +kernel
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.zero_mul, Nat.one_mul, Nat.sub_zero,
    show 2 * 8 = 16 from rfl, show 3 * 8 = 24 from rfl]
  rw [h255 i hi, h255 (i - 8) (by omega), h255 (i - 16) (by omega),
      h255 (i - 24) (by omega), h32m (i - 32) (by omega)]
  by_cases h8 : i < 8
  · simp [h8, show ¬(16 ≤ i) by omega, show ¬(24 ≤ i) by omega, show ¬(32 ≤ i) by omega,
      show i - 8 < 64 by omega, show i - 16 < 64 by omega, show i - 24 < 64 by omega, show i - 32 < 64 by omega,
      show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 8 by omega, show i - 8 < 64 by omega, show i < 24 by omega, show i < 32 by omega,
        b_hi op h0 i (by omega)]
    · by_cases h24 : i < 24
      · simp [h8, h16, h24, show i - 16 < 8 by omega, show i - 16 < 64 by omega, show i < 32 by omega,
          b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega)]
      · by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, show i - 24 < 8 by omega, show i - 24 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega)]
        · simp [h8, h16, h24, h32, show i - 32 < 32 by omega, show i - 32 < 64 by omega,
            b_hi op h0 i (by omega), b_hi rd8 h1 (i - 8) (by omega), b_hi rs1_8 h2 (i - 16) (by omega),
            b_hi rs2_8 h3 (i - 24) (by omega)]

private theorem bv_succ_add_neg1 (k : Nat) :
    BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := by
  rw [show (0xffffffffffffffff#64 : Word) = -1#64 from by decide,
      BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 1 + (-1#64) = 0#64 from by decide, BitVec.add_zero]

private theorem bv_ofNat_bne_zero {k : Nat} (hk0 : k ≠ 0) (hklt : k < 2 ^ 64) :
    (BitVec.ofNat 64 k != 0#64) = true := by
  rw [bne_iff_ne]
  intro heq
  have h := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt] at h
  exact hk0 h

private theorem byte_and_1 :
    ∀ n < 256, (BitVec.ofNat 64 n &&& 1#64) = BitVec.ofNat 64 (n % 2) := by
  intro n hn
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (1 : Nat) % 2 ^ 64 = 1 from rfl,
      Nat.and_one_is_mod, Nat.mod_eq_of_lt (by omega : n % 2 < 2 ^ 64)]

private theorem byte_flag_eq0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 96, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) == 0#64) = decide ((n &&& mask) = 0) := by
  intro n hn mask hm
  have hmlt : mask < 256 := by simp at hm; omega
  have hto : (BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask).toNat = n &&& mask := by
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mask < 2 ^ 64)]
  by_cases h : (n &&& mask) = 0
  · rw [decide_eq_true h, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq; rw [hto, h]; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro heq; exact h (hto.symm.trans (congrArg BitVec.toNat heq))

private theorem byte_flag_ne0 :
    ∀ n < 256, ∀ mask ∈ [1, 2, 4, 8, 16, 32, 64, 96, 128],
      ((BitVec.ofNat 64 n &&& BitVec.ofNat 64 mask) != 0#64) = decide ((n &&& mask) ≠ 0) := by
  intro n hn mask hm
  rw [bne, byte_flag_eq0 n hn mask hm]
  cases h : decide ((n &&& mask) = 0) <;> simp_all

private theorem byte_and_96_val (n : Nat) (hn : n < 256) :
    (BitVec.ofNat 64 n &&& 96#64) = BitVec.ofNat 64 (n &&& 96) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), show (96 : Nat) % 2 ^ 64 = 96 from rfl]
  have hle : n &&& 96 < 2 ^ 64 := by have := Nat.and_le_right (n := n) (m := 96); omega
  rw [Nat.mod_eq_of_lt hle]

private theorem mode_and_96_cases (n : Nat) (hn : n < 256) :
    (n &&& 96) = 0 ∨ (n &&& 96) = 32 ∨ (n &&& 96) = 64 ∨ (n &&& 96) = 96 := by
  interval_cases n <;> decide


private theorem append_bit_nat {acc bit : Nat} (hbit : bit < 2) (hacc : acc * 2 + bit < 2 ^ 64) :
    ((BitVec.ofNat 64 acc <<< 1) ||| BitVec.ofNat 64 bit) = BitVec.ofNat 64 (acc * 2 + bit) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hacc_mod : acc % 2 ^ 64 * 2 % 2 ^ 64 = acc * 2 := by omega
  rw [hacc_mod, Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64)]
  have hbit_eq : bit = 0 ∨ bit = 1 := by omega
  rcases hbit_eq with rfl | rfl
  · simp only [Nat.or_zero, Nat.add_zero]; omega
  · have : (acc * 2) ||| 1 = acc * 2 + 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      cases i with
      | zero => simp [Nat.testBit_zero]
      | succ j =>
        have h1s : Nat.testBit 1 (j + 1) = false := by
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have : 2 ^ (j + 1) ≥ 2 := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
            simpa using this
          rw [Nat.div_eq_of_lt (by omega)]
        rw [h1s, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
        rw [show (acc * 2 + 1) / 2 = acc by omega, show (acc * 2) / 2 = acc by omega]
    omega

theorem uops_slot_ne_outside (idx : Nat) (hi : idx < N_UOPS) {a : Word}
    (ha : a.toNat < VM_LO ∨ 0xfd2318 ≤ a.toNat) :
    a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h; subst h
  simp only [VM_UOPS, VM_LO, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at ha hi; omega

theorem uops_slot_ne_blob (idx : Nat) (hi : idx < N_UOPS) (k : Nat) (hk : k < vmKgData.length) :
    alignToDword (BitVec.ofNat 64 (VM_DATA_BASE + k)) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hlen : vmKgData.length = 2207 := vmKgData_len
  have h1 := alignToDword_toNat (BitVec.ofNat 64 (VM_DATA_BASE + k))
  have h2 := congrArg BitVec.toNat h
  simp only [VM_DATA_BASE, VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at h1 h2 hi
  omega

theorem uops_slot_ne_earlier (idx i : Nat) (hi : i < idx) (hlt : idx < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

theorem uops_slot_ne_later (idx i : Nat) (hi : idx < i) (hlt : i < N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) := by
  intro h
  have hto := congrArg BitVec.toNat h
  simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlt
  omega

/-! ### Boot unpacker invariants -/

def BlobAt (h : MachineState) : Prop :=
  ∀ k (hk : k < vmKgData.length), h.getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk

theorem BlobAt.of_mem_eq {h h' : MachineState} (hb : BlobAt h)
    (hm : ∀ a, h'.getMem a = h.getMem a) : BlobAt h' := by
  intro k hk; unfold MachineState.getByte; rw [hm]; exact hb k hk

theorem BlobAt.of_set_uop {h h' : MachineState} {idx : Nat} (hb : BlobAt h) (hi : idx < N_UOPS)
    (hm : ∀ a, a ≠ VM_UOPS + BitVec.ofNat 64 (8 * idx) → h'.getMem a = h.getMem a) : BlobAt h' := by
  intro k hk
  unfold MachineState.getByte
  rw [hm _ (uops_slot_ne_blob idx hi k hk)]
  exact hb k hk

structure BitStAt (h : MachineState) (st : BitSt) : Prop where
  posLe : st.pos ≤ vmKgData.length
  bsEq  : st.bytes = vmKgData.drop st.pos
  bufLt : st.buf < 256
  remLe : st.rem ≤ 8
  s2    : h.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos)
  s3    : h.getReg .x19 = BitVec.ofNat 64 st.buf
  s4    : h.getReg .x20 = BitVec.ofNat 64 st.rem

def RbitPreserved (h h' : MachineState) : Prop :=
  ∀ r : Reg, r ≠ .x5 → r ≠ .x11 → r ≠ .x18 → r ≠ .x19 → r ≠ .x20 → h'.getReg r = h.getReg r

def BootRegsPreserved (h h' : MachineState) : Prop :=
  h'.getReg .x2 = h.getReg .x2 ∧
  h'.getReg .x8 = h.getReg .x8 ∧
  h'.getReg .x9 = h.getReg .x9 ∧
  h'.getReg .x16 = h.getReg .x16 ∧
  h'.getReg .x24 = h.getReg .x24 ∧
  h'.getReg .x25 = h.getReg .x25

theorem BootRegsPreserved.trans {a b c : MachineState}
    (h1 : BootRegsPreserved a b) (h2 : BootRegsPreserved b c) : BootRegsPreserved a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.trans h1.2.2.2.2.2⟩

structure BootInv (h h0 : MachineState) (acc : List Word) (st : BitSt) : Prop where
  lenLe    : acc.length ≤ N_UOPS
  sp       : h.getReg .x2  = BitVec.ofNat 64 VM_DATA_BASE
  s0       : h.getReg .x8  = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
  s1       : h.getReg .x9  = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)
  bs       : BitStAt h st
  blob     : BlobAt h
  uops     : ∀ i (hi : i < acc.length),
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi)
  zeroTail : ∀ i, acc.length ≤ i → i < N_UOPS →
    h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = 0#64
  outM     : ∀ a : Word, (a.toNat < VM_LO ∨ 0xfd2318 ≤ a.toNat) → h.getMem a = h0.getMem a

/-! ### 1. `read_bit` (`PV 62 .. PV 71`): shifts next bit into `x11`, returns via `x28` -/

theorem step_read_bit {h : MachineState} {st st' : BitSt} {bit : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBit st = some (bit, st'))
    (hpc : h.pc = PC_READ_BIT)
    (ht3 : h.getReg .x28 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' k, k ≤ 10 ∧ Steps emuKeygenImage h k k h' ∧
      h'.pc = retpc ∧
      h'.getReg .x5 = BitVec.ofNat 64 bit ∧
      h'.getReg .x11 = ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) ∧
      bit < 2 ∧
      BitStAt h' st' ∧ RbitPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_chk := vmBlk b_rbit_chk (by decide) h hpc trivial
  set h1 := b_rbit_chk.res.toState h
  unfold readBit at hcall
  by_cases hrem0 : st.rem = 0
  · simp only [hrem0, ↓reduceIte] at hcall
    cases hbytes : st.bytes with
    | nil => rw [hbytes] at hcall; cases hcall
    | cons b bs =>
      rw [hbytes] at hcall
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      have hpos_lt : st.pos < vmKgData.length := by
        have hlen := congrArg List.length (hbs.bsEq.symm.trans hbytes)
        simp only [List.length_drop, List.length_cons] at hlen; omega
      have hb_eq : b = vmKgData[st.pos]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) (hbs.bsEq.symm.trans hbytes)
        simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hpos_lt,
          List.getElem?_cons_zero, Option.some.injEq] at h0
        exact h0.symm
      have hbs_eq : bs = vmKgData.drop (st.pos + 1) := by
        have htl := congrArg List.tail (hbs.bsEq.symm.trans hbytes)
        simp only [List.tail_cons] at htl
        have hdrop : ∀ (l : List Byte) (n : Nat), (l.drop n).tail = l.drop (n + 1) := by
          intro l n; induction n generalizing l with
          | zero => cases l <;> rfl
          | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
        rw [hdrop] at htl; exact htl.symm
      have h1_pc : h1.pc = PV 59 := by
        simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hbs.s4, hrem0]; decide
      have hf_lbu : fetch emuKeygenImage h1 = some (.base (.LBU .x19 .x18 0#12)) := by
        rw [vm_fetch_word 59 0x00094983#32 (by decide) h1 h1_pc]; rfl
      have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := hbs.s2
      have hv_lbu : accessValid (h1.getReg .x18 + signExtend12 0#12) 1 = true := by
        rw [h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        exact blob_addr_valid st.pos hpos_lt
      have st_lbu := Steps_of_lbu hf_lbu hv_lbu
      set h2 := (h1.setReg .x19 ((h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64)).setPC (h1.pc + 4#64)
      have h2_pc : h2.pc = PV 60 := by
        change h1.pc + 4#64 = PV 60; rw [h1_pc]; decide
      have h2_s3 : h2.getReg .x19 = BitVec.ofNat 64 b.toNat := by
        have hg : h2.getReg .x19 = (h1.getByte (h1.getReg .x18 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h1_s2, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have hgetb : h1.getByte (BitVec.ofNat 64 (VM_DATA_BASE + st.pos)) = b := by
          rw [hb_eq]; exact (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) st.pos hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have st_ref := vmBlk b_rbit_refill (by decide) h2 h2_pc trivial
      set h3 := b_rbit_refill.res.toState h2
      have h3_pc : h3.pc = PC_RBIT_OK := rfl
      have st_ok := vmBlk b_rbit_ok (by decide) h3 h3_pc trivial
      set h4 := b_rbit_ok.res.toState h3
      have hb_lt : b.toNat < 256 := b.isLt
      have h3_s2 : h3.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + (st.pos + 1)) := by
        change h2.getReg .x18 + 1#64 = _
        have h2_s2 : h2.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + st.pos) := by
          simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_s2
        rw [h2_s2]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
        rw [vmKgData_len] at hpos_lt; omega
      have h3_s3 : h3.getReg .x19 = BitVec.ofNat 64 b.toNat := h2_s3
      have h3_s4 : h3.getReg .x20 = 8#64 := rfl
      have h3_t3 : h3.getReg .x28 = retpc := by
        change h2.getReg .x28 = retpc
        have h1_t3 : h1.getReg .x28 = retpc := ht3
        simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_t3
      have h3_a1 : h3.getReg .x11 = h.getReg .x11 := by
        change h2.getReg .x11 = h.getReg .x11
        have h1_a1 : h1.getReg .x11 = h.getReg .x11 := rfl
        simpa [h2, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h1_a1
      have hand1 : (BitVec.ofNat 64 b.toNat &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2) :=
        byte_and_1 b.toNat hb_lt
      have hshr1 : (BitVec.ofNat 64 b.toNat >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (b.toNat / 2) := by
        have : ((1#64 : Word).toNat % 64) = 1 := by decide
        rw [this]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
      refine ⟨h4, 10, by decide,
        Steps.of_eq (((st_chk.trans st_lbu).trans st_ref).trans st_ok)
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res])
          (by dsimp only [b_rbit_chk.res, b_rbit_refill.res, b_rbit_ok.res]),
        ?_, ?_, ?_, by omega,
        { posLe := by dsimp only; omega, bsEq := hbs_eq, bufLt := by dsimp only; omega, remLe := by dsimp only; decide,
          s2 := h3_s2,
          s3 := by change (h3.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [h3_s3, hshr1],
          s4 := by change h3.getReg .x20 + 0xffffffffffffffff#64 = 7#64; rw [h3_s4]; decide },
        fun r h5 h11 h18 h19 h20 => by
          cases r <;> first
            | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
            | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
        fun _ => rfl⟩
      · change (h3.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
        rw [h3_t3]; exact hret
      · change (h3.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (b.toNat % 2)
        rw [h3_s3, hand1]
      · change ((h3.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h3.getReg .x19 &&& 1#64)) = _
        rw [h3_a1, h3_s3, hand1]; rfl
  · simp only [hrem0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
    obtain ⟨rfl, rfl⟩ := hcall
    have hrem_nz : (BitVec.ofNat 64 st.rem != 0#64) = true :=
      bv_ofNat_bne_zero hrem0 (by have := hbs.remLe; omega)
    have h1_pc : h1.pc = PC_RBIT_OK := by
      simp only [h1, Result.toState_pc, b_rbit_chk.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [hbs.s4, hrem_nz]; decide
    have st_ok := vmBlk b_rbit_ok (by decide) h1 h1_pc trivial
    set h4 := b_rbit_ok.res.toState h1
    have hand1 : (BitVec.ofNat 64 st.buf &&& 1#64) = BitVec.ofNat 64 (st.buf % 2) :=
      byte_and_1 st.buf hbs.bufLt
    have hshr1 : (BitVec.ofNat 64 st.buf >>> ((1#64 : Word).toNat % 64)) = BitVec.ofNat 64 (st.buf / 2) := by
      have := hbs.bufLt; have : ((1#64 : Word).toNat % 64) = 1 := by decide
      rw [this]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]; omega
    have hsub1 : BitVec.ofNat 64 st.rem + 0xffffffffffffffff#64 = BitVec.ofNat 64 (st.rem - 1) := by
      have := hbs.remLe; interval_cases st.rem <;> first | exact absurd rfl hrem0 | decide
    refine ⟨h4, 7, by decide,
      Steps.of_eq (st_chk.trans st_ok)
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res])
        (by dsimp only [b_rbit_chk.res, b_rbit_ok.res]),
      ?_, ?_, ?_, by omega,
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := by dsimp only; have := hbs.bufLt; omega,
        remLe := by dsimp only; have := hbs.remLe; omega,
        s2 := hbs.s2,
        s3 := by change (h.getReg .x19 >>> ((1#64 : Word).toNat % 64)) = _; rw [hbs.s3, hshr1],
        s4 := by change h.getReg .x20 + 0xffffffffffffffff#64 = _; rw [hbs.s4, hsub1] },
      fun r h5 h11 h18 h19 h20 => by
        cases r <;> first
          | exact absurd rfl h5 | exact absurd rfl h11 | exact absurd rfl h18
          | exact absurd rfl h19 | exact absurd rfl h20 | rfl,
      fun _ => rfl⟩
    · change (h.getReg .x28 &&& 0xfffffffffffffffe#64) = retpc
      rw [ht3]; exact hret
    · change (h.getReg .x19 &&& 1#64) = BitVec.ofNat 64 (st.buf % 2)
      rw [hbs.s3, hand1]
    · change ((h.getReg .x11 <<< ((1#64 : Word).toNat % 64)) ||| (h.getReg .x19 &&& 1#64)) = _
      rw [hbs.s3, hand1]; rfl

/-! ### 2. `read_bits` (`PV 72 .. PV 77`): count in `x10` (`k ≥ 1`), result in `x10` -/

theorem readBitsAux_lt : ∀ k acc st val st',
    readBitsAux k acc st = some (val, st') → val < (acc + 1) * 2 ^ k := by
  intro k
  induction k with
  | zero => intro acc st val st' h; simp [readBitsAux] at h; omega
  | succ k ih =>
    intro acc st val st' h
    unfold readBitsAux at h
    cases hr : readBit st with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hr] at h; simp only [Bind.bind, Option.bind_some] at h
      have hbit : bit < 2 := by
        unfold readBit at hr
        by_cases h0 : st.rem = 0
        · simp only [h0, ↓reduceIte] at hr
          cases hb : st.bytes with
          | nil => rw [hb] at hr; cases hr
          | cons b bs => rw [hb] at hr; simp only [Option.some.injEq, Prod.mk.injEq] at hr; omega
        · simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr; omega
      have hlt := ih (acc * 2 + bit) st1 val st' h
      have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith
      omega

theorem step_read_bits_aux :
    ∀ k (_hk : 0 < k) (_hklt : k < 64) (acc : Nat) (_hacc : acc < 2 ^ (64 - k))
      {h : MachineState} {st st' : BitSt} {val : Nat},
      BlobAt h → BitStAt h st →
      readBitsAux k acc st = some (val, st') →
      h.pc = PC_RB_LP →
      h.getReg .x10 = BitVec.ofNat 64 k →
      h.getReg .x11 = BitVec.ofNat 64 acc →
      ∃ h' steps, steps ≤ 13 * k ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = PV 72 ∧
        h'.getReg .x11 = BitVec.ofNat 64 val ∧
        h'.getReg .x1 = h.getReg .x1 ∧
        val < (acc + 1) * 2 ^ k ∧
        BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ hklt acc hacc h st st' val hblob hbs hcall hpc ha0 ha1
    unfold readBitsAux at hcall
    cases hrb : readBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_rb_call (by decide) h hpc trivial
      set h1 := b_rb_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 70) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have hacc_lt : acc * 2 + bit < 2 ^ 64 := by
        have hpow : 2 ^ (64 - (k + 1)) * 2 ≤ 2 ^ 64 := by
          have : 64 - (k + 1) + 1 ≤ 64 := by omega
          calc 2 ^ (64 - (k + 1)) * 2 = 2 ^ (64 - (k + 1) + 1) := (Nat.pow_succ _ _).symm
            _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) this
        omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact append_bit_nat hbit hacc_lt
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (k + 1) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have st_step := vmBlk b_rb_step (by decide) h2 h2_pc trivial
      set h3 := b_rb_step.res.toState h2
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 k := by
        change h2.getReg .x10 + 0xffffffffffffffff#64 = _
        rw [h2_a0, bv_succ_add_neg1]
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (acc * 2 + bit) := h2_a1
      have h3_ra : h3.getReg .x1 = h.getReg .x1 :=
        h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have h3_bs : BitStAt h3 st1 :=
        { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
          s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
      have h3_mem : ∀ a, h3.getMem a = h.getMem a := h2_mem
      have h3_blob : BlobAt h3 := hblob.of_mem_eq h3_mem
      by_cases hk0 : k = 0
      · subst hk0
        simp only [readBitsAux, Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have h3_pc : h3.pc = PV 72 := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = 0#64 from h3_a0]; decide
        exact ⟨h3, 1 + krb + 2, by omega,
          Steps.of_eq ((st_call.trans st_rb).trans st_step)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h3_pc, h3_a1, h3_ra, by omega, h3_bs, h3_boot, h3_mem⟩
      · have hnz : (BitVec.ofNat 64 k != 0#64) = true := bv_ofNat_bne_zero hk0 (by omega)
        have h3_pc : h3.pc = PC_RB_LP := by
          simp only [h3, Result.toState_pc, b_rb_step.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [show h2.getReg .x10 + 0xffffffffffffffff#64 = BitVec.ofNat 64 k from h3_a0, hnz]; decide
        have hacc' : acc * 2 + bit < 2 ^ (64 - k) := by
          have hpow : 2 ^ (64 - k) = 2 ^ (64 - (k + 1)) * 2 := by
            rw [show 64 - k = (64 - (k + 1)) + 1 by omega, Nat.pow_succ]
          omega
        obtain ⟨h4, ktail, hktail, st_tail, h4_pc, h4_a1, h4_ra, hval_lt, h4_bs, h4_boot, h4_mem⟩ :=
          ih (by omega) (by omega) (acc * 2 + bit) hacc' h3_blob h3_bs hcall h3_pc h3_a0 h3_a1
        have hval_lt' : val < (acc + 1) * 2 ^ (k + 1) := by
          have hpow : (acc * 2 + bit + 1) * 2 ^ k ≤ (acc + 1) * 2 ^ (k + 1) := by
            rw [Nat.pow_succ]; nlinarith
          omega
        exact ⟨h4, 1 + krb + 2 + ktail, by omega,
          Steps.of_eq (((st_call.trans st_rb).trans st_step).trans st_tail)
            (by dsimp only [b_rb_call.res, b_rb_step.res])
            (by dsimp only [b_rb_call.res, b_rb_step.res]),
          h4_pc, h4_a1, h4_ra.trans h3_ra, hval_lt', h4_bs,
          h3_boot.trans h4_boot, fun a => (h4_mem a).trans (h3_mem a)⟩

theorem step_read_bits {h : MachineState} {k val : Nat} {st st' : BitSt} {retpc : Word}
    (hk0 : 0 < k) (hklt : k < 64)
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : readBits k st = some (val, st'))
    (hpc : h.pc = PC_READ_BITS)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 k)
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 13 * k + 3 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      h'.getReg .x11 = BitVec.ofNat 64 val ∧
      val < 2 ^ k ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := vmBlk b_rb_init (by decide) h hpc trivial
  set h1 := b_rb_init.res.toState h
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have h0_lt : 0 < 2 ^ (64 - k) := Nat.two_pow_pos _
  obtain ⟨h2, kloop, hkloop, st_lp, h2_pc, h2_a1, h2_ra, hval_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_read_bits_aux k hk0 hklt 0 h0_lt (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl ha0 rfl
  have st_ret := vmBlk b_rb_ret (by decide) h2 h2_pc trivial
  set h3 := b_rb_ret.res.toState h2
  refine ⟨h3, 1 + kloop + 1, by omega,
    Steps.of_eq ((st_init.trans st_lp).trans st_ret)
      (by dsimp only [b_rb_init.res, b_rb_ret.res])
      (by dsimp only [b_rb_init.res, b_rb_ret.res]),
    ?_, ?_, by simpa using hval_lt,
    { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
      s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 },
    h2_boot, h2_mem⟩
  · change (h2.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
    have h1_ra : h1.getReg .x1 = retpc := hra
    rw [h2_ra, h1_ra]; exact hret
  · change h2.getReg .x11 = _; exact h2_a1

/-! ### 3. `huff_dec` (`PV 78 .. PV 90`) & `huff_reg` (`PV 77`) -/

private theorem signExtend_byte_add7_eq0 (b : Byte) :
    ((b.signExtend 64 + 7#64) != 0#64) = decide (b.toNat ≠ 249) := by
  revert b; decide

private theorem signExtend12_neg7_eq : signExtend12 0xff9#12 = -7#64 := by decide

private theorem vm_uops_sub7 (idx : Nat) (hi : idx ≤ N_UOPS) :
    VM_UOPS + BitVec.ofNat 64 (8 * idx) + signExtend12 0xff9#12 = BitVec.ofNat 64 (0xfd0000 - 7 + 8 * idx) := by
  rw [signExtend12_neg7_eq, show VM_UOPS = BitVec.ofNat 64 0xfd0000 from rfl, BitVec.ofNat_add_ofNat]
  rw [show -7#64 = BitVec.ofNat 64 (2 ^ 64 - 7) from rfl, BitVec.ofNat_add_ofNat]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold N_UOPS at hi
  have h1 : 0xfd0000 + 8 * idx + (2 ^ 64 - 7) = (0xfd0000 - 7 + 8 * idx) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem prev_rd_addr_valid (idx : Nat) (hi : idx ≤ N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + signExtend12 0xff9#12) 1 = true := by
  rw [vm_uops_sub7 idx hi]
  apply accessValid_of_nat _ 1
  · unfold N_UOPS at hi; unfold MEMORY_BYTES; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · exact Nat.mod_one _

private theorem prev_rd_getByte (h : MachineState) (prev : Word) (rest : List Word)
    (huop : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest.length)) = prev)
    (hlen : rest.length < N_UOPS) :
    h.getByte (VM_UOPS + BitVec.ofNat 64 (8 * (rest.length + 1)) + signExtend12 0xff9#12) = prev.extractLsb' 8 8 := by
  have hi : rest.length + 1 ≤ N_UOPS := hlen
  have hlen' : rest.length < 1123 := hlen
  rw [vm_uops_sub7 (rest.length + 1) hi]
  have hto : (BitVec.ofNat 64 (0xfd0000 - 7 + 8 * (rest.length + 1))).toNat = 0xfd0000 + 8 * rest.length + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hal : alignToDword (BitVec.ofNat 64 (0xfd0000 - 7 + 8 * (rest.length + 1))) =
      VM_UOPS + BitVec.ofNat 64 (8 * rest.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hto, show VM_UOPS = BitVec.ofNat 64 0xfd0000 from rfl, BitVec.ofNat_add_ofNat,
      BitVec.toNat_ofNat]
    have hmod : (0xfd0000 + 8 * rest.length) % 2 ^ 64 = 0xfd0000 + 8 * rest.length := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; omega
  have hbo : byteOffset (BitVec.ofNat 64 (0xfd0000 - 7 + 8 * (rest.length + 1))) = 1 := by
    rw [byteOffset_eq, hto]; omega
  unfold MachineState.getByte
  rw [hal, hbo, huop, extractByte_eq_extractLsb]

private def sumBytes : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + sumBytes bs

private theorem step_hd_epilogue {h6 : MachineState} {sb : Byte} {retpc : Word}
    (h6_pc : h6.pc = PV 84)
    (h6_a0 : h6.getReg .x10 = sb.signExtend 64)
    (h6_ra : h6.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hx8v : accessValid (h6.getReg .x8 + signExtend12 0xff9#12) 1 = true) :
    ∃ h7 ke, ke ≤ 4 ∧ Steps emuKeygenImage h6 ke ke h7 ∧
      h7.pc = retpc ∧
      h7.getReg .x10 = (if sb.toNat = 249 then (h6.getByte (h6.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64 else sb.signExtend 64) ∧
      (∀ r : Reg, r ≠ .x5 → r ≠ .x10 → h7.getReg r = h6.getReg r) ∧
      (∀ a, h7.getMem a = h6.getMem a) := by
  have st_chk := vmBlk b_hd_chk249 (by decide) h6 h6_pc trivial
  set h6a := b_hd_chk249.res.toState h6
  have h6a_reg : ∀ r : Reg, r ≠ .x5 → h6a.getReg r = h6.getReg r := fun r hr =>
    SymState.regsPreserved (clob := [.x5]) rfl h6 _ r (by simp [hr])
  have h6a_mem : ∀ a, h6a.getMem a = h6.getMem a := SymState.memEq_of_nil rfl h6 _
  by_cases h249 : sb.toNat = 249
  · have h6a_pc : h6a.pc = PV 86 := by
      simp only [h6a, Result.toState_pc, b_hd_chk249.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [h6_a0, signExtend_byte_add7_eq0 sb, decide_eq_false (not_not.mpr h249)]; decide
    clear_value h6a
    have hf_lbu : fetch emuKeygenImage h6a = some (.base (.LBU .x10 .x8 0xff9#12)) := by
      rw [vm_fetch_word 86 0xff944503#32 (by decide) h6a h6a_pc]; rfl
    have hv_lbu : accessValid (h6a.getReg .x8 + signExtend12 0xff9#12) 1 = true := by
      rw [h6a_reg .x8 (by decide)]; exact hx8v
    have st_lbu := Steps_of_lbu hf_lbu hv_lbu
    set h6b := (h6a.setReg .x10 ((h6a.getByte (h6a.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64)).setPC (h6a.pc + 4#64)
    have h6b_pc : h6b.pc = PV 87 := by change h6a.pc + 4#64 = PV 87; rw [h6a_pc]; decide
    have h6b_mem : ∀ a, h6b.getMem a = h6.getMem a := fun a => by
      simp only [h6b, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact h6a_mem a
    have st_ret := vmBlk b_hd_ret (by decide) h6b h6b_pc trivial
    set h7 := b_hd_ret.res.toState h6b
    refine ⟨h7, 2 + 1 + 1, le_rfl,
      Steps.of_eq ((st_chk.trans st_lbu).trans st_ret)
        (by dsimp only [b_hd_chk249.res, b_hd_ret.res])
        (by dsimp only [b_hd_chk249.res, b_hd_ret.res]),
      ?_, ?_, ?_, fun a => (SymState.memEq_of_nil rfl h6b _ a).trans (h6b_mem a)⟩
    · change (h6b.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      have h6b_ra : h6b.getReg .x1 = retpc := by
        simp only [h6b, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x10 _ _ (by decide)]
        exact (h6a_reg .x1 (by decide)).trans h6_ra
      rw [h6b_ra]; exact hret
    · rw [if_pos h249]
      have h7_10 : h7.getReg .x10 = h6b.getReg .x10 := SymState.regsPreserved (clob := []) rfl h6b _ .x10 List.not_mem_nil
      have hg : h6b.getReg .x10 = (h6a.getByte (h6a.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64 := by
        simp [h6b, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
      rw [h7_10, hg, h6a_reg .x8 (by decide)]
      have hgb : h6a.getByte (h6.getReg .x8 + signExtend12 0xff9#12) = h6.getByte (h6.getReg .x8 + signExtend12 0xff9#12) := by
        unfold MachineState.getByte; rw [h6a_mem]
      rw [hgb]
    · intro r hr5 hr10
      have h7_r : h7.getReg r = h6b.getReg r := SymState.regsPreserved (clob := []) rfl h6b _ r List.not_mem_nil
      have h6b_r : h6b.getReg r = h6a.getReg r := by
        simp only [h6b, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr10)]
      exact (h7_r.trans h6b_r).trans (h6a_reg r hr5)
  · have h6a_pc : h6a.pc = PV 87 := by
      simp only [h6a, Result.toState_pc, b_hd_chk249.res, E.eval, BinOp.eval, CmpOp.eval]
      simp only [h6_a0, signExtend_byte_add7_eq0 sb, decide_eq_true h249]; decide
    clear_value h6a
    have st_ret := vmBlk b_hd_ret (by decide) h6a h6a_pc trivial
    set h7 := b_hd_ret.res.toState h6a
    refine ⟨h7, 2 + 1, by decide,
      Steps.of_eq (st_chk.trans st_ret)
        (by dsimp only [b_hd_chk249.res, b_hd_ret.res])
        (by dsimp only [b_hd_chk249.res, b_hd_ret.res]),
      ?_, ?_, fun r hr5 _ => (SymState.regsPreserved (clob := []) rfl h6a _ r List.not_mem_nil).trans (h6a_reg r hr5),
      fun a => (SymState.memEq_of_nil rfl h6a _ a).trans (h6a_mem a)⟩
    · change (h6a.getReg .x1 &&& 0xfffffffffffffffe#64) = retpc
      rw [h6a_reg .x1 (by decide), h6_ra]; exact hret
    · rw [if_neg h249]
      exact (SymState.regsPreserved (clob := []) rfl h6a _ .x10 List.not_mem_nil).trans ((h6a_reg .x10 (by decide)).trans h6_a0)

theorem step_huff_dec_aux (ordOnly : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length)
    (htbl_hdr : MAX_HLEN ≤ tblLen)
    (hord_valid : ordOnly = true → tblOff + 7 + 256 ≤ vmKgData.length) :
    ∀ (cnts : List Byte) (step code idx : Nat)
      {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word},
      step + cnts.length = huffLevels ordOnly →
      cnts = ((vmKgData.drop tblOff).take (huffLevels ordOnly)).drop step →
      idx + sumBytes cnts ≤ 256 →
      code < 2 ^ step →
      BlobAt h → BitStAt h st →
      huffDecAux ordOnly (((vmKgData.drop tblOff).take tblLen).drop 7) cnts code idx st = some (sym, st') →
      h.pc = PC_HD_LP →
      h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) →
      h.getReg .x11 = BitVec.ofNat 64 code →
      h.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) →
      h.getReg .x1 = retpc →
      (retpc &&& 0xfffffffffffffffe#64) = retpc →
      accessValid (h.getReg .x8 + signExtend12 0xff9#12) 1 = true →
      ∃ h' steps, steps ≤ 17 * cnts.length + 8 ∧ Steps emuKeygenImage h steps steps h' ∧
        h'.pc = retpc ∧
        (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym)
         else h'.getReg .x10 = (if sym = 249 then (h.getByte (h.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64 else (BitVec.ofNat 8 sym).signExtend 64)) ∧
        sym < 256 ∧
        BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  intro cnts
  induction cnts with
  | nil =>
    intro step code idx h st st' sym retpc _ _ _ _ _ _ hcall
    simp [huffDecAux] at hcall
  | cons cb rest ih =>
    intro step code idx h st st' sym retpc hlen hcnts hsum hcode hblob hbs hcall hpc ha0 ha1 ha3 hra hret hx8v
    unfold huffDecAux at hcall
    cases hrb : readBit st with
    | none => rw [hrb] at hcall; cases hcall
    | some p =>
      rcases p with ⟨bit, st1⟩
      rw [hrb] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
      have st_call := vmBlk b_hd_call (by decide) h hpc trivial
      set h1 := b_hd_call.res.toState h
      have h1_bs : BitStAt h1 st :=
        { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
          s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
      obtain ⟨h2, krb, hkrb, st_rb, h2_pc, _, h2_a1_raw, hbit, h2_bs, h2_pres, h2_mem⟩ :=
        step_read_bit (retpc := PV 77) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hrb rfl rfl (by decide)
      have levels_le : huffLevels ordOnly ≤ MAX_HLEN := by cases ordOnly <;> decide
      have hstep_lt : step < MAX_HLEN := by simp only [List.length_cons] at hlen; omega
      have hcode_lt : code * 2 + bit < 2 ^ (step + 1) := by rw [Nat.pow_succ]; omega
      have hcode_64 : code * 2 + bit < 2 ^ 64 := by
        have : 2 ^ (step + 1) ≤ 2 ^ MAX_HLEN := Nat.pow_le_pow_right (by decide) (by omega)
        unfold MAX_HLEN at this; omega
      have h2_a1 : h2.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        rw [h2_a1_raw]
        change ((h.getReg .x11 <<< 1) ||| BitVec.ofNat 64 bit) = _
        rw [ha1]
        exact append_bit_nat hbit hcode_64
      have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) :=
        (h2_pres .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha0
      have h2_a3 : h2.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) :=
        (h2_pres .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha3
      have h2_ra : h2.getReg .x1 = retpc :=
        (h2_pres .x1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hra
      have hpos_lt : tblOff + step < vmKgData.length := by omega
      have hcb_eq : cb = vmKgData[tblOff + step]'hpos_lt := by
        have h0 := congrArg (fun l => l[0]?) hcnts
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero, List.getElem?_take,
          if_pos (show step < huffLevels ordOnly by simp only [List.length_cons] at hlen; omega), List.getElem?_eq_getElem hpos_lt, Option.some.injEq] at h0
        exact h0
      have hf_lbu : fetch emuKeygenImage h2 = some (.base (.LBU .x6 .x10 0#12)) := by
        rw [vm_fetch_word 77 0x00054303#32 (by decide) h2 h2_pc]; rfl
      have hv_lbu : accessValid (h2.getReg .x10 + signExtend12 0#12) 1 = true := by
        rw [h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : VM_DATA_BASE + tblOff + step = VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]; exact blob_addr_valid _ hpos_lt
      have st_lbu := Steps_of_lbu hf_lbu hv_lbu
      set h3 := (h2.setReg .x6 ((h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64)).setPC (h2.pc + 4#64)
      have h3_pc : h3.pc = PV 78 := by change h2.pc + 4#64 = PV 78; rw [h2_pc]; decide
      have h3_t1 : h3.getReg .x6 = BitVec.ofNat 64 cb.toNat := by
        have hg : h3.getReg .x6 = (h2.getByte (h2.getReg .x10 + signExtend12 0#12)).zeroExtend 64 := by
          simp [h3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
        rw [hg, h2_a0, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        have heq : VM_DATA_BASE + tblOff + step = VM_DATA_BASE + (tblOff + step) := by omega
        rw [heq]
        have hgetb : h2.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + step))) = cb := by
          rw [hcb_eq]; exact (hblob.of_mem_eq h2_mem) _ hpos_lt
        rw [hgetb]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
      have h3_a0 : h3.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + step) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a0
      have h3_a1 : h3.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a1
      have h3_a3 : h3.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_a3
      have h3_ra : h3.getReg .x1 = retpc := by
        simpa [h3, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h2_ra
      have h3_boot : BootRegsPreserved h h3 :=
        ⟨h2_pres .x2 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x8 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x9 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x16 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x24 (by decide) (by decide) (by decide) (by decide) (by decide),
         h2_pres .x25 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      have st_cmp := vmBlk b_hd_cmp (by decide) h3 h3_pc trivial
      set h4 := b_hd_cmp.res.toState h3
      have hcb_lt : cb.toNat < 256 := cb.isLt
      have hult_eq :
          BitVec.ult (BitVec.ofNat 64 (code * 2 + bit) - BitVec.ofNat 64 cb.toNat)
            (BitVec.ofNat 64 (VM_DATA_BASE + tblOff + idx) + BitVec.ofNat 64 cb.toNat) =
          decide (¬ code * 2 + bit < cb.toNat) := by
        have h9 : 2 ^ (step + 1) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (show step+1 ≤ 9 by unfold MAX_HLEN at hstep_lt; omega)
        rw [vmKgData_len] at htbl_end
        simp only [sumBytes] at hsum
        simp only [BitVec.ult, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
        omega
      by_cases hhit : code * 2 + bit < cb.toNat
      · -- HIT branch
        simp only [hhit, ↓reduceIte] at hcall
        have hord_lt : idx + (code * 2 + bit) < 256 := by
          simp only [sumBytes] at hsum; omega
        have h4_pc : h4.pc = PC_HD_HIT := by
          simp only [h4, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_t1, h3_a3, hult_eq, decide_eq_false (not_not.mpr hhit)]; decide
        have st_hit := vmBlk b_hd_hit (by decide) h4 h4_pc trivial
        set h5 := b_hd_hit.res.toState h4
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
          change (h3.getReg .x13 + h3.getReg .x6) + (h3.getReg .x11 - h3.getReg .x6) = _
          have cancel : ∀ a b c : Word, a + c + (b - c) = a + b := by
            intro a b c
            rw [add_assoc,add_comm c,sub_add_cancel]
          rw [cancel]
          rw [h3_a3, h3_a1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at htbl_end; omega
        have h5_pc : h5.pc = PV 83 := rfl
        have hf_lb : fetch emuKeygenImage h5 = some (.base (.LB .x10 .x13 7#12)) := by
          rw [vm_fetch_word 83 0x00768503#32 (by decide) h5 h5_pc]; rfl
        cases ordOnly with
        | true =>
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcall
          obtain ⟨rfl, rfl⟩ := hcall
          have hsym_pos_lt : tblOff + 7 + (idx + (code * 2 + bit)) < vmKgData.length := by
            have := hord_valid rfl; omega
          have haddr_sym : h5.getReg .x13 + signExtend12 7#12 =
              BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit)))) := by
            rw [h5_a3, show signExtend12 7#12 = 7#64 from by decide]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
            rw [vmKgData_len] at hsym_pos_lt; omega
          have hv_lb : accessValid (h5.getReg .x13 + signExtend12 7#12) 1 = true := by
            rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
          have st_lb := Steps.of_lb hf_lb hv_lb
          set sb0 : Byte := h5.getByte (h5.getReg .x13 + signExtend12 7#12)
          set h6 := (h5.setReg .x10 (sb0.signExtend 64)).setPC (h5.pc + 4#64)
          have h6_pc : h6.pc = PV 84 := by change h5.pc + 4#64 = PV 84; rw [h5_pc]; decide
          have h6_a0 : h6.getReg .x10 = sb0.signExtend 64 := by
            simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
          have h6_ra : h6.getReg .x1 = retpc := by
            have : h6.getReg .x1 = h3.getReg .x1 := by
              simp only [h6, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x10 _ _ (by decide)]; rfl
            exact this.trans h3_ra
          have h6_x8 : h6.getReg .x8 = h.getReg .x8 := by
            have : h6.getReg .x8 = h3.getReg .x8 := by
              simp only [h6, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x10 _ _ (by decide)]; rfl
            exact this.trans h3_boot.2.1
          obtain ⟨h7, ke, hke, st_ep, h7_pc, _, h7_reg, h7_mem⟩ :=
            step_hd_epilogue h6_pc h6_a0 h6_ra hret (by rw [h6_x8]; exact hx8v)
          have h6_a3 : h6.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + (code * 2 + bit))) := by
            simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_a3
          refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + ke, by simp only [List.length_cons]; omega,
            Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ep)
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res])
              (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res]),
            h7_pc, by simp only [↓reduceIte]; exact (h7_reg .x13 (by decide) (by decide)).trans h6_a3, hord_lt,
            { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
              s2 := (h7_reg .x18 (by decide) (by decide)).trans h2_bs.s2,
              s3 := (h7_reg .x19 (by decide) (by decide)).trans h2_bs.s3,
              s4 := (h7_reg .x20 (by decide) (by decide)).trans h2_bs.s4 },
            ⟨(h7_reg .x2 (by decide) (by decide)).trans h3_boot.1,
             (h7_reg .x8 (by decide) (by decide)).trans h3_boot.2.1,
             (h7_reg .x9 (by decide) (by decide)).trans h3_boot.2.2.1,
             (h7_reg .x16 (by decide) (by decide)).trans h3_boot.2.2.2.1,
             (h7_reg .x24 (by decide) (by decide)).trans h3_boot.2.2.2.2.1,
             (h7_reg .x25 (by decide) (by decide)).trans h3_boot.2.2.2.2.2⟩,
            fun a => (h7_mem a).trans (h2_mem a)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hcall
          cases hgetsym : (((vmKgData.drop tblOff).take tblLen).drop 7)[idx + (code * 2 + bit)]? with
          | none => rw [hgetsym] at hcall; cases hcall
          | some sb =>
            rw [hgetsym] at hcall
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hcall
            obtain ⟨rfl, rfl⟩ := hcall
            have hsym_idx_lt : idx + (code * 2 + bit) < tblLen - 7 := by
              have := (List.getElem?_eq_some_iff.mp hgetsym).1
              simp only [List.length_drop, List.length_take] at this; omega
            have hsym_pos_lt : tblOff + 7 + (idx + (code * 2 + bit)) < vmKgData.length := by omega
            have hsb_eq : sb = vmKgData[tblOff + 7 + (idx + (code * 2 + bit))]'hsym_pos_lt := by
              rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega), List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega)] at hgetsym
              have := Option.some.inj hgetsym
              have heq_idx : tblOff + (7 + (idx + (code * 2 + bit))) =
                  tblOff + 7 + (idx + (code * 2 + bit)) := by omega
              simpa [heq_idx] using this.symm
            have haddr_sym : h5.getReg .x13 + signExtend12 7#12 =
                BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit)))) := by
              rw [h5_a3, show signExtend12 7#12 = 7#64 from by decide]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, MAX_HLEN]
              rw [vmKgData_len] at hsym_pos_lt; omega
            have hv_lb : accessValid (h5.getReg .x13 + signExtend12 7#12) 1 = true := by
              rw [haddr_sym]; exact blob_addr_valid _ hsym_pos_lt
            have st_lb := Steps.of_lb hf_lb hv_lb
            set h6 := (h5.setReg .x10 ((h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64)).setPC (h5.pc + 4#64)
            have h6_pc : h6.pc = PV 84 := by change h5.pc + 4#64 = PV 84; rw [h5_pc]; decide
            have h6_a0 : h6.getReg .x10 = sb.signExtend 64 := by
              have hg : h6.getReg .x10 = (h5.getByte (h5.getReg .x13 + signExtend12 7#12)).signExtend 64 := by
                simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
              rw [hg, haddr_sym]
              have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (tblOff + 7 + (idx + (code * 2 + bit))))) = sb := by
                rw [hsb_eq]; exact (hblob.of_mem_eq h2_mem) _ hsym_pos_lt
              rw [hgetb]
            have h6_ra : h6.getReg .x1 = retpc := by
              have : h6.getReg .x1 = h3.getReg .x1 := by
                simp only [h6, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x10 _ _ (by decide)]; rfl
              exact this.trans h3_ra
            have h6_x8 : h6.getReg .x8 = h.getReg .x8 := by
              have : h6.getReg .x8 = h3.getReg .x8 := by
                simp only [h6, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ .x10 _ _ (by decide)]; rfl
              exact this.trans h3_boot.2.1
            obtain ⟨h7, ke, hke, st_ep, h7_pc, h7_a0, h7_reg, h7_mem⟩ :=
              step_hd_epilogue h6_pc h6_a0 h6_ra hret (by rw [h6_x8]; exact hx8v)
            refine ⟨h7, 1 + krb + 1 + 4 + 1 + 1 + ke, by simp only [List.length_cons]; omega,
              Steps.of_eq ((((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_hit).trans st_lb).trans st_ep)
                (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res])
                (by dsimp only [b_hd_call.res, b_hd_cmp.res, b_hd_hit.res]),
              h7_pc, ?_, sb.isLt,
              { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
                s2 := (h7_reg .x18 (by decide) (by decide)).trans h2_bs.s2,
                s3 := (h7_reg .x19 (by decide) (by decide)).trans h2_bs.s3,
                s4 := (h7_reg .x20 (by decide) (by decide)).trans h2_bs.s4 },
              ⟨(h7_reg .x2 (by decide) (by decide)).trans h3_boot.1,
               (h7_reg .x8 (by decide) (by decide)).trans h3_boot.2.1,
               (h7_reg .x9 (by decide) (by decide)).trans h3_boot.2.2.1,
               (h7_reg .x16 (by decide) (by decide)).trans h3_boot.2.2.2.1,
               (h7_reg .x24 (by decide) (by decide)).trans h3_boot.2.2.2.2.1,
               (h7_reg .x25 (by decide) (by decide)).trans h3_boot.2.2.2.2.2⟩,
              fun a => (h7_mem a).trans (h2_mem a)⟩
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [h7_a0, h6_x8, show h6.getByte (h.getReg .x8 + signExtend12 0xff9#12) = h.getByte (h.getReg .x8 + signExtend12 0xff9#12) by
                unfold MachineState.getByte; rw [show h6.getMem _ = h.getMem _ from h2_mem _]]
              simp [BitVec.ofNat_toNat]
      · -- MISS branch
        simp only [hhit, ↓reduceIte] at hcall
        have h4_pc : h4.pc = PV 76 := by
          simp only [h4, Result.toState_pc, b_hd_cmp.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [h3_a1, h3_t1, h3_a3, hult_eq, decide_eq_true hhit]; decide
        let h5 := h4
        have h5_a1 : h5.getReg .x11 = BitVec.ofNat 64 (code * 2 + bit - cb.toNat) := by
          change h3.getReg .x11 - h3.getReg .x6 = _
          rw [h3_a1, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hcode_64, Nat.mod_eq_of_lt (by omega : cb.toNat < 2 ^ 64)]
          have hge : cb.toNat ≤ code * 2 + bit := by omega
          have hsub_lt : code * 2 + bit - cb.toNat < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          omega
        have h5_a3 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (idx + cb.toNat)) := by
          change h3.getReg .x13 + h3.getReg .x6 = _
          rw [h3_a3, h3_t1]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          simp only [sumBytes] at hsum; rw [vmKgData_len] at htbl_end; omega
        have h5_a0 : h5.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + (step + 1)) := by
          change h3.getReg .x10 + 1#64 = _
          rw [h3_a0]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
          rw [vmKgData_len] at hpos_lt; omega
        have hrest_eq : rest = ((vmKgData.drop tblOff).take (huffLevels ordOnly)).drop (step + 1) := by
          have hdrop_succ : ∀ (l : List Byte) (n : Nat), l.drop (n + 1) = (l.drop n).tail := by
            intro l n; induction n generalizing l with
            | zero => cases l <;> rfl
            | succ n ih => cases l with | nil => rfl | cons _ t => exact ih t
          rw [hdrop_succ, ← hcnts]; rfl
        have h5_bs : BitStAt h5 st1 :=
          { posLe := h2_bs.posLe, bsEq := h2_bs.bsEq, bufLt := h2_bs.bufLt, remLe := h2_bs.remLe,
            s2 := h2_bs.s2, s3 := h2_bs.s3, s4 := h2_bs.s4 }
        have h5_x8 : h5.getReg .x8 = h.getReg .x8 := (show h5.getReg .x8 = h3.getReg .x8 from rfl).trans h3_boot.2.1
        obtain ⟨h6, ktail, hktail, st_tail, h6_pc, h6_res, hsym_lt, h6_bs, h6_boot, h6_mem⟩ :=
          ih (step + 1) (code * 2 + bit - cb.toNat) (idx + cb.toNat)
            (by simp only [List.length_cons] at hlen; omega) hrest_eq
            (by simp only [sumBytes] at hsum; omega) (by omega)
            (hblob.of_mem_eq (h' := h5) h2_mem) h5_bs hcall h4_pc h5_a0 h5_a1 h5_a3 h3_ra hret (by rw [h5_x8]; exact hx8v)
        have h6_res' :
            (if ordOnly then h6.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym)
             else h6.getReg .x10 = (if sym = 249 then (h.getByte (h.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64 else (BitVec.ofNat 8 sym).signExtend 64)) := by
          have hb5 : h5.getByte (h5.getReg .x8 + signExtend12 0xff9#12) = h.getByte (h.getReg .x8 + signExtend12 0xff9#12) := by
            rw [h5_x8]; unfold MachineState.getByte; rw [show h5.getMem _ = h.getMem _ from h2_mem _]
          rw [hb5] at h6_res; exact h6_res
        exact ⟨h6, 1 + krb + 1 + 4 + ktail, by simp only [List.length_cons]; omega,
          Steps.of_eq ((((st_call.trans st_rb).trans st_lbu).trans st_cmp).trans st_tail)
            (by dsimp only [b_hd_call.res, b_hd_cmp.res])
            (by dsimp only [b_hd_call.res, b_hd_cmp.res]),
          h6_pc, h6_res', hsym_lt, h6_bs,
          h3_boot.trans h6_boot, fun a => (h6_mem a).trans (h2_mem a)⟩

theorem step_huff_dec (ordOnly : Bool) (tblOff tblLen : Nat)
    (htbl_end : tblOff + tblLen ≤ vmKgData.length)
    (htbl_hdr : MAX_HLEN ≤ tblLen)
    (hsum : sumBytes ((vmKgData.drop tblOff).take (huffLevels ordOnly)) ≤ 256)
    (hord_valid : ordOnly = true → tblOff + 7 + 256 ≤ vmKgData.length)
    {h : MachineState} {st st' : BitSt} {sym : Nat} {retpc : Word}
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : huffDecMode ordOnly ((vmKgData.drop tblOff).take tblLen) st = some (sym, st'))
    (hpc : h.pc = PC_HUFF_DEC)
    (ha0 : h.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc)
    (hx8v : accessValid (h.getReg .x8 + signExtend12 0xff9#12) 1 = true) :
    ∃ h' steps, steps ≤ 165 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (if ordOnly then h'.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + sym)
       else h'.getReg .x10 = (if sym = 249 then (h.getByte (h.getReg .x8 + signExtend12 0xff9#12)).zeroExtend 64 else (BitVec.ofNat 8 sym).signExtend 64)) ∧
      sym < 256 ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  have st_init := vmBlk b_hd_init (by decide) h hpc trivial
  set h1 := b_hd_init.res.toState h
  have levels_le : huffLevels ordOnly ≤ MAX_HLEN := by cases ordOnly <;> decide
  have htake_eq : ((vmKgData.drop tblOff).take tblLen).take (huffLevels ordOnly) =
      (vmKgData.drop tblOff).take (huffLevels ordOnly) := by
    rw [List.take_take, Nat.min_eq_left (le_trans levels_le htbl_hdr)]
  have hcnts_len : ((vmKgData.drop tblOff).take (huffLevels ordOnly)).length = huffLevels ordOnly := by
    simp only [List.length_take, List.length_drop]; omega
  unfold huffDecMode at hcall
  rw [htake_eq] at hcall
  have h1_bs : BitStAt h1 st :=
    { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
      s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
  have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0) := by
    change h.getReg .x10 = _; rw [ha0]; simp
  have h1_a3 : h1.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tblOff + 0) := by
    have : h1.getReg .x13 = h.getReg .x10 := rfl
    rw [this, ha0]; simp
  obtain ⟨h2, ktail, hktail, st_tail, h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
    step_huff_dec_aux ordOnly tblOff tblLen htbl_end htbl_hdr hord_valid
      ((vmKgData.drop tblOff).take (huffLevels ordOnly)) 0 0 0
      (by omega) rfl (by omega) (by decide)
      (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hcall rfl h1_a0 rfl h1_a3 hra hret hx8v
  exact ⟨h2, 2 + ktail, by rw [hcnts_len] at hktail; unfold MAX_HLEN at levels_le; omega,
    Steps.of_eq (st_init.trans st_tail) (by dsimp only [b_hd_init.res]) (by dsimp only [b_hd_init.res]),
    h2_pc, h2_res, hsym_lt, h2_bs, h2_boot, h2_mem⟩

private theorem sumBytes_tTag : sumBytes ((vmKgData.drop OFF_T_TAG).take (huffLevels true)) ≤ 256 := by decide +kernel
private theorem sumBytes_tReg : sumBytes ((vmKgData.drop OFF_T_REG).take (huffLevels false)) ≤ 256 := by decide +kernel
private theorem sumBytes_tImm : sumBytes ((vmKgData.drop OFF_T_IMM).take (huffLevels false)) ≤ 256 := by decide +kernel
private theorem tImm_no_249 : ∀ b ∈ vmTImm.drop 7, b ≠ 249#8 := by decide +kernel

private theorem huffDecAux_false_mem : ∀ (syms cnts : List Byte) (code idx : Nat) (st st' : BitSt) (sym : Nat),
    huffDecAux false syms cnts code idx st = some (sym, st') → ∃ b ∈ syms, b.toNat = sym
  | _, [], _, _, _, _, _, h => by simp [huffDecAux] at h
  | syms, c :: cs, code, idx, st, st', sym, h => by
    unfold huffDecAux at h
    cases hr : readBit st with
    | none => rw [hr] at h; cases h
    | some p =>
      rcases p with ⟨b, st1⟩; rw [hr] at h; simp only [Bind.bind, Option.bind_some, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h
      · cases hg : syms[idx + (code * 2 + b)]? with
        | none => rw [hg] at h; cases h
        | some sb =>
          rw [hg] at h; simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨sb, List.mem_of_getElem? hg, h.1⟩
      · exact huffDecAux_false_mem syms cs _ _ st1 st' sym h

theorem step_huff_reg {h : MachineState} {acc : List Word} {st st' : BitSt} {reg8 : Nat} {retpc : Word}
    (hacc_le : acc.length ≤ N_UOPS)
    (hblob : BlobAt h) (hbs : BitStAt h st)
    (hcall : huffDecReg vmTReg acc st = some (reg8, st'))
    (hpc : h.pc = PC_HUFF_REG)
    (hsp : h.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hs0 : h.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
    (huops : ∀ i (hi : i < acc.length),
      h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi))
    (hra : h.getReg .x1 = retpc)
    (hret : (retpc &&& 0xfffffffffffffffe#64) = retpc) :
    ∃ h' steps, steps ≤ 166 ∧ Steps emuKeygenImage h steps steps h' ∧
      h'.pc = retpc ∧
      (h'.getReg .x10).truncate 8 = (BitVec.ofNat 64 reg8).truncate 8 ∧
      reg8 < 256 ∧
      BitStAt h' st' ∧ BootRegsPreserved h h' ∧ (∀ a, h'.getMem a = h.getMem a) := by
  unfold huffDecReg at hcall
  cases hd : huffDec vmTReg st with
  | none => rw [hd] at hcall; cases hcall
  | some p =>
    rcases p with ⟨sym, st1⟩
    rw [hd] at hcall; simp only [Bind.bind, Option.bind_some] at hcall
    have st_r := vmBlk b_huff_reg (by decide) h hpc trivial
    set h1 := b_huff_reg.res.toState h
    have h1_a0 : h1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_REG) := by
      change h.getReg .x2 + BitVec.ofNat 64 OFF_T_REG = _
      rw [hsp]; decide
    have h1_bs : BitStAt h1 st :=
      { posLe := hbs.posLe, bsEq := hbs.bsEq, bufLt := hbs.bufLt, remLe := hbs.remLe,
        s2 := hbs.s2, s3 := hbs.s3, s4 := hbs.s4 }
    have hx8v : accessValid (h1.getReg .x8 + signExtend12 0xff9#12) 1 = true := by
      change accessValid (h.getReg .x8 + signExtend12 0xff9#12) 1 = true
      rw [hs0]; exact prev_rd_addr_valid acc.length hacc_le
    obtain ⟨h2, kdec, hkdec, st_dec, h2_pc, h2_a0, hsym_lt, h2_bs, h2_boot, h2_mem⟩ :=
      step_huff_dec false OFF_T_REG (OFF_T_IMM - OFF_T_REG) (by rw [vmKgData_len]; decide) (by decide)
        sumBytes_tReg (by intro h; cases h) (hblob.of_mem_eq (h' := h1) (fun _ => rfl)) h1_bs hd rfl h1_a0 hra hret hx8v
    simp only [Bool.false_eq_true, ↓reduceIte] at h2_a0
    by_cases h249 : sym = 249
    · rw [if_pos h249] at hcall h2_a0
      cases acc with
      | nil => cases hcall
      | cons prev rest =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        have hlt_r : rest.length < N_UOPS := by simp only [List.length_cons] at hacc_le; omega
        have hprev_mem : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * rest.length)) = prev := by
          have hu := huops rest.length (by simp)
          simpa [List.reverse_cons] using hu
        have hgb : h1.getByte (h1.getReg .x8 + signExtend12 0xff9#12) = prev.extractLsb' 8 8 := by
          change h.getByte (h.getReg .x8 + signExtend12 0xff9#12) = _
          rw [hs0]; simp only [List.length_cons]
          exact prev_rd_getByte h prev rest hprev_mem hlt_r
        refine ⟨h2, 1 + kdec, by omega,
          Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_huff_reg.res]) (by dsimp only [b_huff_reg.res]),
          h2_pc, ?_, (prev.extractLsb' 8 8).isLt, h2_bs, h2_boot, h2_mem⟩
        rw [h2_a0, hgb]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    · rw [if_neg h249] at hcall h2_a0
      simp only [Option.some.injEq, Prod.mk.injEq] at hcall
      obtain ⟨rfl, rfl⟩ := hcall
      refine ⟨h2, 1 + kdec, by omega,
        Steps.of_eq (st_r.trans st_dec) (by dsimp only [b_huff_reg.res]) (by dsimp only [b_huff_reg.res]),
        h2_pc, ?_, hsym_lt, h2_bs, h2_boot, h2_mem⟩
      rw [h2_a0]
      have htr := signExtend_byte_truncate8 (BitVec.ofNat 8 sym)
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsym_lt] using htr

/-! ### 4. Biased LZ77 copy loop (`PV 20 .. PV 27` → `PV 4`) -/

private theorem uops_dword_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 8 = true := by
  apply accessValid_of_nat _ 8
  · simp only [VM_UOPS, N_UOPS, MEMORY_BYTES, BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢; omega
  · simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hi ⊢; omega

private theorem step_lz_cp {h0 : MachineState} (bias : Word) (dist : Nat) (hd_pos : 0 < dist) :
    ∀ (len : Nat) (_hlen : 0 < len) {acc acc' : List Word} {st : BitSt} {h : MachineState},
      dist ≤ acc.length →
      acc.length + len ≤ N_UOPS →
      lzCopyAux bias dist len acc = some acc' →
      BootInv h h0 acc st →
      h.pc = PC_LZ_CP →
      (h.getReg .x8 - h.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist)) →
      h.getReg .x7  = bias →
      h.getReg .x25 = BitVec.ofNat 64 len →
      ∃ h', Steps emuKeygenImage h (7 * len) (7 * len) h' ∧
        h'.pc = PV 27 ∧
        BootInv h' h0 acc' st ∧
        acc'.length = acc.length + len := by
  intro len
  induction len with
  | zero => intro hlen; omega
  | succ len ih =>
    intro _ acc acc' st h hd_le hcap hlz hinv hpc ht0 ht2 hs9
    unfold lzCopyAux at hlz
    have hdm1 : dist - 1 < acc.length := by omega
    rw [List.getElem?_eq_getElem hdm1] at hlz
    simp only [Bind.bind, Option.bind_some] at hlz
    set w := acc[dist - 1]'hdm1
    have hsrc_lt : acc.length - dist < acc.length := by omega
    have hsrc_val : h.getMem (VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - dist))) = w := by
      rw [hinv.uops (acc.length - dist) hsrc_lt, List.getElem_reverse]
      congr 1; omega
    have haddr := ht0
    rw [hinv.s0] at haddr
    have hobl : b_lz_cp.res.obligs h := by
      simp only [Result.obligs, b_lz_cp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, haddr, hinv.s0, BitVec.add_zero]
      exact ⟨uops_dword_valid acc.length (by omega), uops_dword_valid (acc.length - dist) (by omega)⟩
    have st1 := vmBlk b_lz_cp (by decide) h hpc hobl
    set h1 := b_lz_cp.res.toState h
    have h1_mem : ∀ a, h1.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w + bias else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_lz_cp.res, memEval, Addr.eval, E.eval, BinOp.eval,
        haddr, ht2, hinv.s0, BitVec.add_zero, hsrc_val]
    have h1_s0 : h1.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * ((w + bias) :: acc).length) := by
      change h.getReg .x8 + 8#64 = _
      rw [hinv.s0]; simp only [List.length_cons]
      apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hcap ⊢; omega
    have h1_t0 : (h1.getReg .x8 - h1.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (((w + bias) :: acc).length - dist)) := by
      change ((h.getReg .x8 + 8#64) - h.getReg .x11) + 0xfffffffffffffff8#64 = _
      rw [show ∀ a b : Word, (a + 8#64) - b + 0xfffffffffffffff8#64 =
          a - b + 0xfffffffffffffff8#64 + 8#64 by intros; abel, ht0]
      simp only [List.length_cons]
      apply BitVec.eq_of_toNat_eq
      simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hcap hd_le ⊢; omega
    have h1_s9 : h1.getReg .x25 = BitVec.ofNat 64 len := by
      change h.getReg .x25 + 0xffffffffffffffff#64 = _
      rw [hs9, bv_succ_add_neg1]
    have h1_inv : BootInv h1 h0 ((w + bias) :: acc) st :=
      { lenLe := by simp; omega
        sp := hinv.sp, s0 := h1_s0, s1 := hinv.s1
        bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt,
                remLe := hinv.bs.remLe, s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
        blob := hinv.blob.of_set_uop (idx := acc.length) (by omega) (fun a hne => by rw [h1_mem, if_neg hne])
        uops := fun i hi => by
          simp only [List.length_cons] at hi
          simp only [List.reverse_cons]
          by_cases hilt : i < acc.length
          · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hilt),
                h1_mem, if_neg (uops_slot_ne_earlier acc.length i hilt (by omega))]
            exact hinv.uops i hilt
          · have hieq : i = acc.length := by omega
            subst hieq
            rw [List.getElem_append_right (by rw [List.length_reverse])]
            simp [h1_mem]
        zeroTail := fun i hge hilt => by
          simp only [List.length_cons] at hge
          rw [h1_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hilt)]
          exact hinv.zeroTail i (by omega) hilt
        outM := fun a ha => by
          rw [h1_mem, if_neg (uops_slot_ne_outside acc.length (by omega) ha)]
          exact hinv.outM a ha }
    by_cases hlen0 : len = 0
    · subst hlen0
      simp only [lzCopyAux, Option.some.injEq] at hlz
      subst hlz
      have h1_pc : h1.pc = PV 27 := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x25 + 0xffffffffffffffff#64 = 0#64 from h1_s9]; decide
      exact ⟨h1, Steps.of_eq st1 (by dsimp only [b_lz_cp.res]) (by dsimp only [b_lz_cp.res]),
        h1_pc, h1_inv, by simp⟩
    · have hnz : (BitVec.ofNat 64 len != 0#64) = true := bv_ofNat_bne_zero hlen0 (by unfold N_UOPS at hcap; omega)
      have h1_pc : h1.pc = PC_LZ_CP := by
        simp only [h1, Result.toState_pc, b_lz_cp.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x25 + 0xffffffffffffffff#64 = BitVec.ofNat 64 len from h1_s9, hnz]; decide
      obtain ⟨h2, st2, h2_pc, h2_inv, h2_len⟩ :=
        ih (by omega) (by simp; omega) (by simp; omega) hlz h1_inv h1_pc h1_t0 ht2 h1_s9
      exact ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_lz_cp.res]; ring) (by dsimp only [b_lz_cp.res]; ring),
        h2_pc, h2_inv, by simp only [List.length_cons] at h2_len; omega⟩

/-! ### 5. Literal branch (`PV 28 .. PV 61` → `PV 4`) -/

private theorem boot_slot_valid (idx : Nat) (hi : idx < N_UOPS) :
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx)) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 1#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 2#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 3#64) 1 = true ∧
    accessValid (VM_UOPS + BitVec.ofNat 64 (8 * idx) + 4#64) 4 = true ∧
    (VM_UOPS + BitVec.ofNat 64 (8 * idx)).toNat % 8 = 0 :=
  uop_ptr_valid idx hi

/-- Immediate post-fixup (`PV 50 .. PV 59` → `PV 60`). -/
private theorem step_boot_imm {hl6 : MachineState} {flB : Byte} {idx : Nat} {st4 st5 : BitSt} {imm0 : Word}
    (hidx_le : idx ≤ N_UOPS) (hl6_pc : hl6.pc = PV 44) (hl6_blob : BlobAt hl6) (hl6_bs : BitStAt hl6 st4)
    (hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28))
    (hl6_sp : hl6.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE)
    (hl6_s0 : hl6.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx))
    (hl6_s1 : hl6.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS))
    (himm_call : vmImmediate vmTImm st4 = some (imm0, st5)) :
    ∃ h66 k66, k66 ≤ 460 ∧ Steps emuKeygenImage hl6 k66 k66 h66 ∧
      h66.pc = PV 55 ∧ h66.getReg .x10 = imm0 <<< immShiftAmt flB.toNat ∧
      h66.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      h66.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
      h66.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt h66 st5 ∧ (∀ a, h66.getMem a = hl6.getMem a) := by
  unfold vmImmediate at himm_call
  cases him : huffDec vmTImm st4 with
  | none => rw [him] at himm_call; cases himm_call
  | some pim =>
    rcases pim with ⟨sym, st'⟩
    rw [him] at himm_call
    simp only [Bind.bind, Option.bind_some] at himm_call
    have st_imc := vmBlk b_lit_imm_call (by decide) hl6 hl6_pc trivial
    set him1 := b_lit_imm_call.res.toState hl6
    have him1_a0 : him1.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_IMM) := by
      change hl6.getReg .x2 + BitVec.ofNat 64 OFF_T_IMM = _
      rw [hl6_sp]; decide
    have him1_bs : BitStAt him1 st4 :=
      { posLe := hl6_bs.posLe, bsEq := hl6_bs.bsEq, bufLt := hl6_bs.bufLt, remLe := hl6_bs.remLe,
        s2 := hl6_bs.s2, s3 := hl6_bs.s3, s4 := hl6_bs.s4 }
    have him1_x8v : accessValid (him1.getReg .x8 + signExtend12 0xff9#12) 1 = true := by
      change accessValid (hl6.getReg .x8 + signExtend12 0xff9#12) 1 = true
      rw [hl6_s0]; exact prev_rd_addr_valid idx hidx_le
    obtain ⟨him2, kimd, hkimd, st_imd, him2_pc, him2_a0, hsym_lt, him2_bs, him2_boot, him2_mem⟩ :=
      step_huff_dec false OFF_T_IMM (OFF_TAG_INFO - OFF_T_IMM) (by rw [vmKgData_len]; decide) (by decide)
        sumBytes_tImm (by intro h; cases h) (retpc := PV 46) (hl6_blob.of_mem_eq (h' := him1) (fun _ => rfl)) him1_bs him rfl him1_a0 rfl (by decide) him1_x8v
    have hsym_ne249 : sym ≠ 249 := by
      obtain ⟨b, hb, rfl⟩ := huffDecAux_false_mem _ _ _ _ _ _ _ him
      intro h249; exact tImm_no_249 b hb (BitVec.eq_of_toNat_eq h249)
    simp only [Bool.false_eq_true, ↓reduceIte, if_neg hsym_ne249] at him2_a0
    have st_chk := vmBlk b_lit_imm_chk (by decide) him2 him2_pc trivial
    set him3 := b_lit_imm_chk.res.toState him2
    have hreach_scale :
        ∃ hsc ksc, ksc ≤ 450 ∧ Steps emuKeygenImage hl6 ksc ksc hsc ∧
          hsc.pc = PC_L_SCALE ∧ hsc.getReg .x10 = imm0 ∧
          hsc.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28) ∧
          hsc.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
          hsc.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * idx) ∧
          hsc.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
          BitStAt hsc st5 ∧ (∀ a, hsc.getMem a = hl6.getMem a) := by
      set symB : Byte := BitVec.ofNat 8 sym
      have hsymB_toNat : symB.toNat = sym := by
        simp [symB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsym_lt]
      by_cases hwide : 128 ≤ sym
      · simp only [hwide, ↓reduceIte] at himm_call
        by_cases hbad : sym - 128 = 0 ∨ 21 ≤ sym - 128
        · rw [if_pos hbad] at himm_call; cases himm_call
        · rw [if_neg hbad] at himm_call
          have hw_pos : 0 < sym - 128 := by omega
          have hw_lt : sym - 128 < 21 := by omega
          cases hrb : readBits (sym - 128) st' with
          | none => rw [hrb] at himm_call; cases himm_call
          | some prb =>
            rcases prb with ⟨raw, st''⟩
            rw [hrb] at himm_call
            simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
            obtain ⟨rfl, rfl⟩ := himm_call
            have him3_pc : him3.pc = PV 47 := by
              simp only [him3, Result.toState_pc, b_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval]
              have hnlt : ¬ sym < 128 := by omega
              simp only [him2_a0, signExtend_byte_bge_zero_lt128 symB, hsymB_toNat, decide_eq_false hnlt]; decide
            have st_irbc := vmBlk b_lit_imm_rb (by decide) him3 him3_pc trivial
            set him4 := b_lit_imm_rb.res.toState him3
            have him4_a0 : him4.getReg .x10 = BitVec.ofNat 64 (sym - 128) := by
              change him2.getReg .x10 + 128#64 = _
              rw [him2_a0]
              have := signExtend_byte_add_128 symB (by omega)
              simpa [hsymB_toNat] using this
            have him4_s0x16 : him4.getReg .x16 = 0#64 - BitVec.ofNat 64 (sym - 128) := by
              change 0#64 - (him2.getReg .x10 + 128#64) = _
              rw [show him2.getReg .x10 + 128#64 = BitVec.ofNat 64 (sym - 128) from him4_a0]
            have him4_bs : BitStAt him4 st' :=
              { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
                s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4 }
            obtain ⟨him5, krb, hkrb, st_irb, him5_pc, him5_a0, _, him5_bs, him5_boot, him5_mem⟩ :=
              step_read_bits (retpc := PV 50) hw_pos (by omega) (hl6_blob.of_mem_eq (h' := him4) him2_mem) him4_bs hrb rfl him4_a0 rfl (by decide)
            have st_sext := vmBlk b_lit_imm_sext (by decide) him5 him5_pc trivial
            set him6 := b_lit_imm_sext.res.toState him5
            have him6_a0 : him6.getReg .x10 = sextNat raw (sym - 128) := by
              change ((him5.getReg .x11 <<< ((him5.getReg .x16).toNat % 64)).sshiftRight ((him5.getReg .x16).toNat % 64)) = _
              rw [him5_a0, him5_boot.2.2.2.1.trans him4_s0x16, sub_zero_neg_mod64 (sym - 128) hw_pos hw_lt]; rfl
            exact ⟨him6, 2 + kimd + 1 + 3 + krb + 2, by omega,
              Steps.of_eq (((((st_imc.trans st_imd).trans st_chk).trans st_irbc).trans st_irb).trans st_sext)
                (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res, b_lit_imm_rb.res, b_lit_imm_sext.res])
                (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res, b_lit_imm_rb.res, b_lit_imm_sext.res]),
              rfl, him6_a0,
              him5_boot.2.2.2.2.1.trans (him2_boot.2.2.2.2.1.trans hl6_s8),
              him5_boot.1.trans (him2_boot.1.trans hl6_sp),
              him5_boot.2.1.trans (him2_boot.2.1.trans hl6_s0),
              him5_boot.2.2.1.trans (him2_boot.2.2.1.trans hl6_s1),
              { posLe := him5_bs.posLe, bsEq := him5_bs.bsEq, bufLt := him5_bs.bufLt, remLe := him5_bs.remLe,
                s2 := him5_bs.s2, s3 := him5_bs.s3, s4 := him5_bs.s4 },
              fun a => (him5_mem a).trans (him2_mem a)⟩
      · simp only [hwide, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have him3_pc : him3.pc = PC_L_SCALE := by
          simp only [him3, Result.toState_pc, b_lit_imm_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          have hlt128 : sym < 128 := by omega
          simp only [him2_a0, signExtend_byte_bge_zero_lt128 symB, hsymB_toNat, decide_eq_true hlt128]; decide
        exact ⟨him3, 2 + kimd + 1, by omega,
          Steps.of_eq ((st_imc.trans st_imd).trans st_chk)
            (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res])
            (by dsimp only [b_lit_imm_call.res, b_lit_imm_chk.res]),
          him3_pc, him2_a0,
          him2_boot.2.2.2.2.1.trans hl6_s8,
          him2_boot.1.trans hl6_sp,
          him2_boot.2.1.trans hl6_s0,
          him2_boot.2.2.1.trans hl6_s1,
          { posLe := him2_bs.posLe, bsEq := him2_bs.bsEq, bufLt := him2_bs.bufLt, remLe := him2_bs.remLe,
            s2 := him2_bs.s2, s3 := him2_bs.s3, s4 := him2_bs.s4 },
          him2_mem⟩
    obtain ⟨hsc, ksc, hksc, st_sc, hsc_pc, hsc_a0, hsc_s8, hsc_sp, hsc_s0, hsc_s1, hsc_bs, hsc_mem⟩ := hreach_scale
    have st_scale := vmBlk b_lit_scale (by decide) hsc hsc_pc trivial
    set h66 := b_lit_scale.res.toState hsc
    have h66_a0 : h66.getReg .x10 = imm0 <<< immShiftAmt flB.toNat := by
      change hsc.getReg .x10 <<<
        ((0x2030c000#64 >>> ((hsc.getReg .x24).toNat % 64)).toNat % 64) = _
      rw [hsc_a0, hsc_s8, imm_scale_shift_eq flB]
    exact ⟨h66, ksc + 3, by omega,
      Steps.of_eq (st_sc.trans st_scale) (by dsimp only [b_lit_scale.res]) (by dsimp only [b_lit_scale.res]),
      rfl, h66_a0, hsc_sp, hsc_s0, hsc_s1,
      { posLe := hsc_bs.posLe, bsEq := hsc_bs.bsEq, bufLt := hsc_bs.bufLt, remLe := hsc_bs.remLe,
        s2 := hsc_bs.s2, s3 := hsc_bs.s3, s4 := hsc_bs.s4 },
      hsc_mem⟩

private theorem literal_flags : ∀ i : Fin 62,
    let f := (vmTagInfo.getD (2*i.val+1) 0#8).toNat
    f &&& 128 = 0 → f &&& 32 = 0 → f &&& 2 = 0 := by decide +kernel

private theorem shcopy (b : Byte) :
    BitVec.slt (BitVec.ofNat 64 b.toNat <<< ((62#64 : Word).toNat % 64)) 0#64 = decide (b.toNat &&& 2 ≠ 0) := by
  revert b; decide

private theorem shzero (b : Byte) (hb : ¬(b.toNat &&& 2) ≠ 0) :
    ((BitVec.ofNat 64 b.toNat <<< ((62#64 : Word).toNat % 64)) == 0#64) = decide (b.toNat &&& 1 = 0) := by
  revert hb b; decide

private theorem step_boot_lit {h0 h7 : MachineState} {acc : List Word} {st1 st2 st3 st4 st5 : BitSt}
    {opB flB : Byte} {rd8 rs1_8 rs2_8 : Nat} {imm : Word}
    (hacc_lt : acc.length < N_UOPS)
    (h7_inv : BootInv h7 h0 acc st1) (h7_pc : h7.pc = PC_BOOT_LIT)
    (h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat)
    (h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat)
    (hflags : flB.toNat &&& 32 = 0 → flB.toNat &&& 2 = 0)
    (hrd_call : (if flB.toNat &&& 32 != 0 then huffDecReg vmTReg acc st1 else some (0, st1)) = some (rd8, st2))
    (hrs1_call :
      (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
       else if flB.toNat &&& 1 != 0 then huffDecReg vmTReg acc st2
       else some (0, st2)) = some (rs1_8, st3))
    (hrs2_call : (if flB.toNat &&& 64 != 0 then huffDecReg vmTReg acc st3 else some (0, st3)) = some (rs2_8, st4))
    (himm_call :
      (if flB.toNat &&& 28 == 0 then some (0#64, st4)
       else do
         let (w0, st7) ← vmImmediate vmTImm st4
         some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5)) :
    let uop := packUop opB.toNat rd8 rs1_8 rs2_8 imm
    ∃ hl8 k, k ≤ 1020 ∧ Steps emuKeygenImage h7 k k hl8 ∧
      hl8.pc = PC_BOOT_LOOP ∧ BootInv hl8 h0 (uop :: acc) st5 := by
  intro uop
  have hslot := boot_slot_valid acc.length hacc_lt
  have hzero0 : h7.getMem (VM_UOPS + BitVec.ofNat 64 (8 * acc.length)) = 0#64 :=
    h7_inv.zeroTail acc.length le_rfl hacc_lt
  have hobl_op : b_lit_op.res.obligs h7 := by
    simp only [Result.obligs, b_lit_op.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      h7_inv.s0, BitVec.add_zero]
    exact ⟨hslot.2.2.2.2.2, hslot.1⟩
  have st_lop := vmBlk b_lit_op (by decide) h7 h7_pc hobl_op
  set hl0 := b_lit_op.res.toState h7
  set w0 := replaceByte 0#64 0 ((BitVec.ofNat 64 opB.toNat).truncate 8)
  have hl0_mem : ∀ a, hl0.getMem a =
      if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w0 else h7.getMem a := by
    intro a
    simp only [hl0, Result.toState_getMem, b_lit_op.res, memEval, Addr.eval, E.eval,
      BinOp.eval, StoreKind.merge, h7_inv.s0, h7_s9, BitVec.add_zero]
    by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
    · subst he; simp only [↓reduceIte, hzero0]; rfl
    · rw [if_neg he, if_neg he]
  have hl0_blob : BlobAt hl0 :=
    h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl0_mem, if_neg hne])
  -- Step L2: rd8 and rs1_8 → reach `PC_L_RS2` (`PV 38`)
  have hreach_rs2_entry :
      ∃ hl3 k12, k12 ≤ 350 ∧ Steps emuKeygenImage hl0 k12 k12 hl3 ∧
      hl3.pc = PC_L_RS2 ∧ rd8 < 256 ∧ rs1_8 < 256 ∧
      hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt hl3 st3 ∧
      (∀ a, hl3.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        then replaceByte (replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)) 2 ((BitVec.ofNat 64 rs1_8).truncate 8)
        else h7.getMem a) := by
    by_cases hf1 : (flB.toNat &&& 32) ≠ 0
    · have hf1b : (flB.toNat &&& 32 != 0) = true := bne_iff_ne.mpr hf1
      simp only [hf1b, ↓reduceIte, Bool.true_and] at hrd_call hrs1_call
      have hl0_pc : hl0.pc = PV 31 := by
        simp only [hl0, Result.toState_pc, b_lit_op.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [h7_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_false hf1]; decide
      have st_rdc := vmBlk b_lit_rd_call (by decide) hl0 hl0_pc trivial
      set hr1 := b_lit_rd_call.res.toState hl0
      have hr1_bs : BitStAt hr1 st1 :=
        { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
          s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
      have hr1_uops : ∀ i (hi : i < acc.length), hr1.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi) := fun i hi => by
        change hl0.getMem _ = _; rw [hl0_mem, if_neg (uops_slot_ne_earlier acc.length i hi hacc_lt)]; exact h7_inv.uops i hi
      obtain ⟨hr2, krd, hkrd, st_rd, hr2_pc, hr2_a0_t8, hrd_lt, hr2_bs, hr2_boot, hr2_mem⟩ :=
        step_huff_reg (retpc := PV 32) h7_inv.lenLe (hl0_blob.of_mem_eq (h' := hr1) (fun _ => rfl)) hr1_bs hrd_call rfl h7_inv.sp h7_inv.s0 hr1_uops rfl (by decide)
      have hobl_rdst : b_lit_rd_st.res.obligs hr2 := by
        simp only [Result.obligs, b_lit_rd_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr2_boot.2.1.trans h7_inv.s0]
        exact ⟨hslot.2.2.2.2.2, hslot.2.1⟩
      have st_rdst := vmBlk b_lit_rd_st (by decide) hr2 hr2_pc hobl_rdst
      set hr3 := b_lit_rd_st.res.toState hr2
      set w1 := replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)
      have hr3_mem : ∀ a, hr3.getMem a =
          if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else h7.getMem a := by
        intro a
        simp only [hr3, Result.toState_getMem, b_lit_rd_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hr2_boot.2.1.trans h7_inv.s0, hr2_a0_t8, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hr2_mem, show hr1.getMem _ = hl0.getMem _ from rfl, hl0_mem]; rfl
        · rw [if_neg he, if_neg he, hr2_mem, show hr1.getMem a = hl0.getMem a from rfl, hl0_mem, if_neg he]
      have hr3_s8 : hr3.getReg .x24 = BitVec.ofNat 64 flB.toNat := hr2_boot.2.2.2.2.1.trans h7_s8
      have hr3_sp : hr3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := hr2_boot.1.trans h7_inv.sp
      have hr3_s0 : hr3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) := hr2_boot.2.1.trans h7_inv.s0
      have hr3_s1 : hr3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) := hr2_boot.2.2.1.trans h7_inv.s1
      have hr3_a0_t8 : (hr3.getReg .x10).truncate 8 = (BitVec.ofNat 64 rd8).truncate 8 := hr2_a0_t8
      have hr3_bs : BitStAt hr3 st2 :=
        { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
          s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4 }
      have hr3_blob : BlobAt hr3 :=
        h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hr3_mem, if_neg hne])
      have hdo_rs1_st : ∀ {hs : MachineState} {sts : BitSt} {val : Nat},
          hs.pc = PC_L_RS1_ST →
          (hs.getReg .x10).truncate 8 = (BitVec.ofNat 64 val).truncate 8 →
          hs.getReg .x24 = BitVec.ofNat 64 flB.toNat →
          hs.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE →
          hs.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) →
          hs.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) →
          BitStAt hs sts →
          (∀ a, hs.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then w1 else h7.getMem a) →
          ∃ hl3, Steps emuKeygenImage hs 1 1 hl3 ∧ hl3.pc = PC_L_RS2 ∧
            hl3.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
            hl3.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
            hl3.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
            hl3.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
            BitStAt hl3 sts ∧
            (∀ a, hl3.getMem a =
              if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
              then replaceByte w1 2 ((BitVec.ofNat 64 val).truncate 8) else h7.getMem a) := by
        intro hs sts val hspc hsa0 hss8 hssp hss0 hss1 hsbs hsmem
        have hobl : b_lit_rs1_st.res.obligs hs := by
          simp only [Result.obligs, b_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hss0]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
        have st_s := vmBlk b_lit_rs1_st (by decide) hs hspc hobl
        set hl3 := b_lit_rs1_st.res.toState hs
        refine ⟨hl3, Steps.of_eq st_s (by dsimp only [b_lit_rs1_st.res]) (by dsimp only [b_lit_rs1_st.res]),
          rfl, hss8, hssp, hss0, hss1,
          { posLe := hsbs.posLe, bsEq := hsbs.bsEq, bufLt := hsbs.bufLt, remLe := hsbs.remLe,
            s2 := hsbs.s2, s3 := hsbs.s3, s4 := hsbs.s4 }, fun a => ?_⟩
        simp only [hl3, Result.toState_getMem, b_lit_rs1_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hss0, hsa0, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hsmem]
        · rw [if_neg he, if_neg he, hsmem, if_neg he]
      by_cases hf4 : (flB.toNat &&& 2) ≠ 0
      · have hf4b : (flB.toNat &&& 2 != 0) = true := bne_iff_ne.mpr hf4
        simp only [hf4b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl⟩ := hrs1_call
        have hr3_pc : hr3.pc = PC_L_RS1_ST := by
          simp only [hr3, Result.toState_pc, b_lit_rd_st.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hr2_boot.2.2.2.2.1.trans h7_s8, shcopy flB, decide_eq_true hf4]; decide
        obtain ⟨hl3, st_rs1st, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩ :=
          hdo_rs1_st hr3_pc hr3_a0_t8 hr3_s8 hr3_sp hr3_s0 hr3_s1 hr3_bs hr3_mem
        exact ⟨hl3, 1 + krd + 3 + 1, by omega,
          Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_rs1st)
            (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res])
            (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res]),
          hl3_pc, hrd_lt, hrd_lt, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩
      · have hf4b : (flB.toNat &&& 2 != 0) = false := by rw [show (flB.toNat &&& 2) = 0 by omega]; rfl
        simp only [hf4b, Bool.false_eq_true, ↓reduceIte] at hrs1_call
        have hr3_pc : hr3.pc = PC_L_RS1_CHK := by
          simp only [hr3, Result.toState_pc, b_lit_rd_st.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hr2_boot.2.2.2.2.1.trans h7_s8, shcopy flB, decide_eq_false hf4]; decide
        have st_b1 := vmBlk b_lit_rs1_b1 (by decide) hr3 hr3_pc trivial
        have htest : hr3.getReg .x5 = BitVec.ofNat 64 flB.toNat <<< ((62#64 : Word).toNat % 64) := by
          change (hr2.getReg .x24 <<< ((62#64 : Word).toNat % 64)) = _
          rw [hr2_boot.2.2.2.2.1.trans h7_s8]
        set hr4 := b_lit_rs1_b1.res.toState hr3
        by_cases hf2 : (flB.toNat &&& 1) ≠ 0
        · have hf2b : (flB.toNat &&& 1 != 0) = true := bne_iff_ne.mpr hf2
          simp only [hf2b, ↓reduceIte] at hrs1_call
          have hr4_pc : hr4.pc = PV 36 := by
            simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
            simp only [htest, shzero flB hf4, decide_eq_false hf2]; decide
          have st_r1c := vmBlk b_lit_rs1_call (by decide) hr4 hr4_pc trivial
          set hr5 := b_lit_rs1_call.res.toState hr4
          have hr5_bs : BitStAt hr5 st2 :=
            { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
              s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4 }
          have hr5_uops : ∀ i (hi : i < acc.length), hr5.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi) := fun i hi => by
            change hr3.getMem _ = _; rw [hr3_mem, if_neg (uops_slot_ne_earlier acc.length i hi hacc_lt)]; exact h7_inv.uops i hi
          obtain ⟨hr6, kr1, hkr1, st_r1, hr6_pc, hr6_a0_t8, hrs1_lt, hr6_bs, hr6_boot, hr6_mem⟩ :=
            step_huff_reg (retpc := PV 37) h7_inv.lenLe (hr3_blob.of_mem_eq (h' := hr5) (fun _ => rfl)) hr5_bs hrs1_call rfl hr3_sp hr3_s0 hr5_uops rfl (by decide)
          obtain ⟨hl3, st_rs1st, hl3_pc, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩ :=
            hdo_rs1_st hr6_pc hr6_a0_t8 (hr6_boot.2.2.2.2.1.trans hr3_s8) (hr6_boot.1.trans hr3_sp)
              (hr6_boot.2.1.trans hr3_s0) (hr6_boot.2.2.1.trans hr3_s1) hr6_bs (fun a => (hr6_mem a).trans (hr3_mem a))
          exact ⟨hl3, 1 + krd + 3 + 1 + 1 + kr1 + 1, by omega,
            Steps.of_eq ((((((st_rdc.trans st_rd).trans st_rdst).trans st_b1).trans st_r1c).trans st_r1).trans st_rs1st)
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res, b_lit_rs1_call.res])
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res, b_lit_rs1_call.res]),
            hl3_pc, hrd_lt, hrs1_lt, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩
        · have hf2b : (flB.toNat &&& 1 != 0) = false := by rw [show (flB.toNat &&& 1) = 0 by omega]; rfl
          simp only [hf2b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
          obtain ⟨rfl, rfl⟩ := hrs1_call
          have hr4_pc : hr4.pc = PC_L_RS2 := by
            simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
            have hf2_0 : (flB.toNat &&& 1) = 0 := by omega
            simp only [htest, shzero flB hf4, decide_eq_true hf2_0]; decide
          have hnoop : replaceByte w1 2 ((BitVec.ofNat 64 0).truncate 8) = w1 := by
            apply replaceByte_zero_noop w1 2 (by decide)
            rw [extractByte_replaceByte_ne w0 1 2 _ (by decide) (by decide) (by decide),
                extractByte_replaceByte_ne 0#64 0 2 _ (by decide) (by decide) (by decide)]; rfl
          exact ⟨hr4, 1 + krd + 3 + 1, by omega,
            Steps.of_eq (((st_rdc.trans st_rd).trans st_rdst).trans st_b1)
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res])
              (by dsimp only [b_lit_rd_call.res, b_lit_rd_st.res, b_lit_rs1_b1.res]),
            hr4_pc, hrd_lt, by decide, hr3_s8, hr3_sp, hr3_s0, hr3_s1,
            { posLe := hr3_bs.posLe, bsEq := hr3_bs.bsEq, bufLt := hr3_bs.bufLt, remLe := hr3_bs.remLe,
              s2 := hr3_bs.s2, s3 := hr3_bs.s3, s4 := hr3_bs.s4 },
            fun a => by rw [show hr4.getMem a = hr3.getMem a from rfl, hr3_mem, hnoop]⟩
    · have hf1_0 : (flB.toNat &&& 32) = 0 := by omega
      have hf1b : (flB.toNat &&& 32 != 0) = false := by simp [hf1_0]
      simp only [hf1b, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Option.some.injEq, Prod.mk.injEq] at hrd_call hrs1_call
      obtain ⟨rfl, rfl⟩ := hrd_call
      have hl0_pc : hl0.pc = PV 33 := by
        simp only [hl0, Result.toState_pc, b_lit_op.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [h7_s8, byte_flag_eq0 flB.toNat flB.isLt 32 (by decide), decide_eq_true hf1_0]; decide
      have hnoop1 : replaceByte w0 1 ((BitVec.ofNat 64 0).truncate 8) = w0 := by
        apply replaceByte_zero_noop w0 1 (by decide)
        rw [extractByte_replaceByte_ne 0#64 0 1 _ (by decide) (by decide) (by decide)]; rfl
      have hf4 : ¬(flB.toNat &&& 2) ≠ 0 := not_not.mpr (hflags hf1_0)
      have st_skip := vmBlk b_lit_skip (by decide) hl0 hl0_pc trivial
      set hskip := b_lit_skip.res.toState hl0
      have hskip_pc : hskip.pc = PC_L_RS1_CHK := by
        simp only [hskip,Result.toState_pc,b_lit_skip.res,E.eval,BinOp.eval,CmpOp.eval]
        have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
        simp only [h0_s8,shcopy flB,decide_eq_false hf4]; decide
      have htest : hskip.getReg .x5 = BitVec.ofNat 64 flB.toNat <<< ((62#64 : Word).toNat % 64) := by
        change h7.getReg .x24 <<< ((62#64 : Word).toNat % 64) = _
        rw [h7_s8]
      have st_b1 := st_skip.trans (vmBlk b_lit_rs1_b1 (by decide) hskip hskip_pc trivial)
      set hr4 := b_lit_rs1_b1.res.toState hskip
      by_cases hf2 : (flB.toNat &&& 1) ≠ 0
      · have hf2b : (flB.toNat &&& 1 != 0) = true := bne_iff_ne.mpr hf2
        simp only [hf2b, ↓reduceIte] at hrs1_call
        have hr4_pc : hr4.pc = PV 36 := by
          simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
          have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
          simp only [htest, shzero flB hf4, decide_eq_false hf2]; decide
        have st_r1c := vmBlk b_lit_rs1_call (by decide) hr4 hr4_pc trivial
        set hr5 := b_lit_rs1_call.res.toState hr4
        have hr5_bs : BitStAt hr5 st1 :=
          { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
            s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
        have hr5_uops : ∀ i (hi : i < acc.length), hr5.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi) := fun i hi => by
          change hl0.getMem _ = _; rw [hl0_mem, if_neg (uops_slot_ne_earlier acc.length i hi hacc_lt)]; exact h7_inv.uops i hi
        obtain ⟨hr6, kr1, hkr1, st_r1, hr6_pc, hr6_a0_t8, hrs1_lt, hr6_bs, hr6_boot, hr6_mem⟩ :=
          step_huff_reg (retpc := PV 37) h7_inv.lenLe (hl0_blob.of_mem_eq (h' := hr5) (fun _ => rfl)) hr5_bs hrs1_call rfl h7_inv.sp h7_inv.s0 hr5_uops rfl (by decide)
        have hobl : b_lit_rs1_st.res.obligs hr6 := by
          simp only [Result.obligs, b_lit_rs1_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hr6_boot.2.1.trans h7_inv.s0]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.1⟩
        have st_rs1st := vmBlk b_lit_rs1_st (by decide) hr6 hr6_pc hobl
        set hl3 := b_lit_rs1_st.res.toState hr6
        refine ⟨hl3, 3 + 1 + kr1 + 1, by omega,
          Steps.of_eq (((st_b1.trans st_r1c).trans st_r1).trans st_rs1st)
            (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res, b_lit_rs1_call.res, b_lit_rs1_st.res])
            (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res, b_lit_rs1_call.res, b_lit_rs1_st.res]),
          rfl, by decide, hrs1_lt,
          hr6_boot.2.2.2.2.1.trans h7_s8, hr6_boot.1.trans h7_inv.sp,
          hr6_boot.2.1.trans h7_inv.s0, hr6_boot.2.2.1.trans h7_inv.s1,
          { posLe := hr6_bs.posLe, bsEq := hr6_bs.bsEq, bufLt := hr6_bs.bufLt, remLe := hr6_bs.remLe,
            s2 := hr6_bs.s2, s3 := hr6_bs.s3, s4 := hr6_bs.s4 }, fun a => ?_⟩
        simp only [hl3, Result.toState_getMem, b_lit_rs1_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hr6_boot.2.1.trans h7_inv.s0, hr6_a0_t8, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hr6_mem, show hr5.getMem _ = hl0.getMem _ from rfl, hl0_mem, hnoop1]
        · rw [if_neg he, if_neg he, hr6_mem, show hr5.getMem a = hl0.getMem a from rfl, hl0_mem, if_neg he]
      · have hf2b : (flB.toNat &&& 1 != 0) = false := by rw [show (flB.toNat &&& 1) = 0 by omega]; rfl
        simp only [hf2b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs1_call
        obtain ⟨rfl, rfl⟩ := hrs1_call
        have hr4_pc : hr4.pc = PC_L_RS2 := by
          simp only [hr4, Result.toState_pc, b_lit_rs1_b1.res, E.eval, BinOp.eval, CmpOp.eval]
          have hf2_0 : (flB.toNat &&& 1) = 0 := by omega
          have h0_s8 : hl0.getReg .x24 = BitVec.ofNat 64 flB.toNat := h7_s8
          simp only [htest, shzero flB hf4, decide_eq_true hf2_0]; decide
        have hnoop2 : replaceByte (replaceByte w0 1 ((BitVec.ofNat 64 0).truncate 8)) 2 ((BitVec.ofNat 64 0).truncate 8) = w0 := by
          rw [hnoop1]
          apply replaceByte_zero_noop w0 2 (by decide)
          rw [extractByte_replaceByte_ne 0#64 0 2 _ (by decide) (by decide) (by decide)]; rfl
        exact ⟨hr4, 3, by decide,
          Steps.of_eq st_b1 (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res]) (by dsimp only [b_lit_skip.res, b_lit_rs1_b1.res]),
          hr4_pc, by decide, by decide, h7_s8, h7_inv.sp, h7_inv.s0, h7_inv.s1,
          { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
            s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 },
          fun a => by rw [show hr4.getMem a = hl0.getMem a from rfl, hl0_mem, hnoop2]⟩
  obtain ⟨hl3, k12, hk12, st_l12, hl3_pc, hrd_lt, hrs1_lt, hl3_s8, hl3_sp, hl3_s0, hl3_s1, hl3_bs, hl3_mem⟩ := hreach_rs2_entry
  set w12 := replaceByte (replaceByte w0 1 ((BitVec.ofNat 64 rd8).truncate 8)) 2 ((BitVec.ofNat 64 rs1_8).truncate 8)
  -- Step L3: rs2_8 → reach `PC_L_IMM` (`PV 42`)
  have st_rs2chk := vmBlk b_lit_rs2_chk (by decide) hl3 hl3_pc trivial
  set hl4 := b_lit_rs2_chk.res.toState hl3
  have hl4_blob : BlobAt hl4 := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, if_neg hne])
  have hreach_imm_entry :
      ∃ hl5 k3, k3 ≤ 170 ∧ Steps emuKeygenImage hl4 k3 k3 hl5 ∧
      hl5.pc = PC_L_IMM ∧ rs2_8 < 256 ∧
      hl5.getReg .x24 = BitVec.ofNat 64 flB.toNat ∧
      hl5.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl5.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl5.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt hl5 st4 ∧
      (∀ a, hl5.getMem a =
        if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        then replaceByte w12 3 ((BitVec.ofNat 64 rs2_8).truncate 8)
        else h7.getMem a) := by
    by_cases hf8 : (flB.toNat &&& 64) ≠ 0
    · have hf8b : (flB.toNat &&& 64 != 0) = true := bne_iff_ne.mpr hf8
      simp only [hf8b, ↓reduceIte] at hrs2_call
      have hl4_pc : hl4.pc = PV 40 := by
        simp only [hl4, Result.toState_pc, b_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_false hf8]; decide
      have st_r2c := vmBlk b_lit_rs2_call (by decide) hl4 hl4_pc trivial
      set hr1 := b_lit_rs2_call.res.toState hl4
      have hr1_bs : BitStAt hr1 st3 :=
        { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, remLe := hl3_bs.remLe,
          s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 }
      have hr1_uops : ∀ i (hi : i < acc.length), hr1.getMem (VM_UOPS + BitVec.ofNat 64 (8 * i)) = acc.reverse[i]'(by rw [List.length_reverse]; exact hi) := fun i hi => by
        change hl3.getMem _ = _; rw [hl3_mem, if_neg (uops_slot_ne_earlier acc.length i hi hacc_lt)]; exact h7_inv.uops i hi
      obtain ⟨hr2, kr2, hkr2, st_r2, hr2_pc, hr2_a0_t8, hrs2_lt, hr2_bs, hr2_boot, hr2_mem⟩ :=
        step_huff_reg (retpc := PV 41) h7_inv.lenLe (hl4_blob.of_mem_eq (h' := hr1) (fun _ => rfl)) hr1_bs hrs2_call rfl hl3_sp hl3_s0 hr1_uops rfl (by decide)
      have hobl : b_lit_rs2_st.res.obligs hr2 := by
        simp only [Result.obligs, b_lit_rs2_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hr2_boot.2.1.trans hl3_s0]
        exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.1⟩
      have st_r2st := vmBlk b_lit_rs2_st (by decide) hr2 hr2_pc hobl
      set hl5 := b_lit_rs2_st.res.toState hr2
      refine ⟨hl5, 1 + kr2 + 1, by omega,
        Steps.of_eq ((st_r2c.trans st_r2).trans st_r2st)
          (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_st.res])
          (by dsimp only [b_lit_rs2_call.res, b_lit_rs2_st.res]),
        rfl, hrs2_lt,
        hr2_boot.2.2.2.2.1.trans hl3_s8, hr2_boot.1.trans hl3_sp,
        hr2_boot.2.1.trans hl3_s0, hr2_boot.2.2.1.trans hl3_s1,
        { posLe := hr2_bs.posLe, bsEq := hr2_bs.bsEq, bufLt := hr2_bs.bufLt, remLe := hr2_bs.remLe,
          s2 := hr2_bs.s2, s3 := hr2_bs.s3, s4 := hr2_bs.s4 }, fun a => ?_⟩
      simp only [hl5, Result.toState_getMem, b_lit_rs2_st.res, memEval, Addr.eval, E.eval,
        BinOp.eval, StoreKind.merge, hr2_boot.2.1.trans hl3_s0, hr2_a0_t8, BitVec.add_zero]
      by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
      · subst he; simp only [↓reduceIte, hr2_mem, show hr1.getMem _ = hl4.getMem _ from rfl, show hl4.getMem _ = hl3.getMem _ from rfl, hl3_mem]
      · rw [if_neg he, if_neg he, hr2_mem, show hr1.getMem a = hl4.getMem a from rfl, show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, if_neg he]
    · have hf8b : (flB.toNat &&& 64 != 0) = false := by rw [show (flB.toNat &&& 64) = 0 by omega]; rfl
      simp only [hf8b, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrs2_call
      obtain ⟨rfl, rfl⟩ := hrs2_call
      have hl4_pc : hl4.pc = PC_L_IMM := by
        simp only [hl4, Result.toState_pc, b_lit_rs2_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        have hf8_0 : (flB.toNat &&& 64) = 0 := by omega
        simp only [hl3_s8, byte_flag_eq0 flB.toNat flB.isLt 64 (by decide), decide_eq_true hf8_0]; decide
      have hnoop3 : replaceByte w12 3 ((BitVec.ofNat 64 0).truncate 8) = w12 := by
        apply replaceByte_zero_noop w12 3 (by decide)
        rw [extractByte_replaceByte_ne _ 2 3 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 1 3 _ (by decide) (by decide) (by decide),
            extractByte_replaceByte_ne _ 0 3 _ (by decide) (by decide) (by decide)]; rfl
      exact ⟨hl4, 0, by decide, Steps.refl hl4, hl4_pc, by decide,
        hl3_s8, hl3_sp, hl3_s0, hl3_s1,
        { posLe := hl3_bs.posLe, bsEq := hl3_bs.bsEq, bufLt := hl3_bs.bufLt, remLe := hl3_bs.remLe,
          s2 := hl3_bs.s2, s3 := hl3_bs.s3, s4 := hl3_bs.s4 },
        fun a => by rw [show hl4.getMem a = hl3.getMem a from rfl, hl3_mem, hnoop3]⟩
  obtain ⟨hl5, k3, hk3, st_l3, hl5_pc, hrs2_lt, hl5_s8, hl5_sp, hl5_s0, hl5_s1, hl5_bs, hl5_mem⟩ := hreach_imm_entry
  set w123 := replaceByte w12 3 ((BitVec.ofNat 64 rs2_8).truncate 8)
  have hw_pack : replaceWord32 w123 1 (imm.truncate 32) = uop :=
    replace_bytes_word_eq_packUop 0#64 opB.toNat rd8 rs1_8 rs2_8 opB.isLt hrd_lt hrs1_lt hrs2_lt imm
  -- Step L4: immediate → reach `PC_L_NEXT` (`PV 60`)
  have st_immchk0 := vmBlk b_lit_imm_chk0 (by decide) hl5 hl5_pc trivial
  set hl6 := b_lit_imm_chk0.res.toState hl5
  have hl6_blob : BlobAt hl6 := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, if_neg hne])
  have hreach_next :
      ∃ hl7 k4, k4 ≤ 465 ∧ Steps emuKeygenImage hl6 k4 k4 hl7 ∧
      hl7.pc = PC_L_NEXT ∧
      hl7.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE ∧
      hl7.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) ∧
      hl7.getReg .x9 = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS) ∧
      BitStAt hl7 st5 ∧
      (∀ a, hl7.getMem a = if a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length) then uop else h7.getMem a) := by
    by_cases hf16 : (flB.toNat &&& 28) = 0
    · have hf16b : (flB.toNat &&& 28 == 0) = true := beq_iff_eq.mpr hf16
      simp only [hf16b, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at himm_call
      obtain ⟨rfl, rfl⟩ := himm_call
      have hl6_pc : hl6.pc = PC_L_NEXT := by
        simp only [hl6, Result.toState_pc, b_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hl5_s8, byte_flag_14_eq0 flB, decide_eq_true hf16]; decide
      have hw123_eq_uop : w123 = uop := by
        rw [← hw_pack]
        symm; apply replaceWord32_1_zero_noop w123
        rw [extractWord32_1_replaceByte_lo _ 3 _ (by decide),
            extractWord32_1_replaceByte_lo _ 2 _ (by decide),
            extractWord32_1_replaceByte_lo _ 1 _ (by decide),
            extractWord32_1_replaceByte_lo _ 0 _ (by decide)]; rfl
      exact ⟨hl6, 0, by decide, Steps.refl hl6, hl6_pc, hl5_sp, hl5_s0, hl5_s1,
        { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, remLe := hl5_bs.remLe,
          s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 },
        fun a => by rw [show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, hw123_eq_uop]⟩
    · have hf16b : (flB.toNat &&& 28 == 0) = false := beq_false_of_ne hf16
      simp only [hf16b, Bool.false_eq_true, ↓reduceIte] at himm_call
      cases himv : vmImmediate vmTImm st4 with
      | none => rw [himv] at himm_call; cases himm_call
      | some pimv =>
        rcases pimv with ⟨imm0, st7⟩
        rw [himv] at himm_call
        simp only [Bind.bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at himm_call
        obtain ⟨rfl, rfl⟩ := himm_call
        have hl6_pc : hl6.pc = PV 44 := by
          simp only [hl6, Result.toState_pc, b_lit_imm_chk0.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hl5_s8, byte_flag_14_eq0 flB, decide_eq_false hf16]; decide
        have hl6_bs : BitStAt hl6 st4 :=
          { posLe := hl5_bs.posLe, bsEq := hl5_bs.bsEq, bufLt := hl5_bs.bufLt, remLe := hl5_bs.remLe,
            s2 := hl5_bs.s2, s3 := hl5_bs.s3, s4 := hl5_bs.s4 }
        have hl6_s8 : hl6.getReg .x24 = BitVec.ofNat 64 (flB.toNat &&& 28) := by
          change (hl5.getReg .x24 &&& 28#64) = _
          rw [hl5_s8]; exact byte_and_14 flB
        obtain ⟨hi1, ki1, hki1, st_i1, hi1_pc, hi1_a0, hi1_sp, hi1_s0, hi1_s1, hi1_bs, hi1_mem⟩ :=
          step_boot_imm h7_inv.lenLe hl6_pc hl6_blob hl6_bs hl6_s8 hl5_sp hl5_s0 hl5_s1 himv
        have hobl_st : b_lit_imm_st.res.obligs hi1 := by
          simp only [Result.obligs, b_lit_imm_st.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hi1_s0, BitVec.add_zero]
          exact ⟨hslot.2.2.2.2.2, hslot.2.2.2.2.1⟩
        have st_ist := vmBlk b_lit_imm_st (by decide) hi1 hi1_pc hobl_st
        set hi2 := b_lit_imm_st.res.toState hi1
        refine ⟨hi2, ki1 + 1, by omega,
          Steps.of_eq (st_i1.trans st_ist)
            (by dsimp only [b_lit_imm_st.res]) (by dsimp only [b_lit_imm_st.res]),
          rfl, hi1_sp, hi1_s0, hi1_s1,
          { posLe := hi1_bs.posLe, bsEq := hi1_bs.bsEq, bufLt := hi1_bs.bufLt, remLe := hi1_bs.remLe,
            s2 := hi1_bs.s2, s3 := hi1_bs.s3, s4 := hi1_bs.s4 }, fun a => ?_⟩
        simp only [hi2, Result.toState_getMem, b_lit_imm_st.res, memEval, Addr.eval, E.eval,
          BinOp.eval, StoreKind.merge, hi1_s0, hi1_a0, BitVec.add_zero]
        by_cases he : a = VM_UOPS + BitVec.ofNat 64 (8 * acc.length)
        · subst he; simp only [↓reduceIte, hi1_mem, show hl6.getMem _ = hl5.getMem _ from rfl, hl5_mem]; exact hw_pack
        · rw [if_neg he, if_neg he, hi1_mem, show hl6.getMem a = hl5.getMem a from rfl, hl5_mem, if_neg he]
  obtain ⟨hl7, k4, hk4, st_l4, hl7_pc, hl7_sp, hl7_s0, hl7_s1, hl7_bs, hl7_mem⟩ := hreach_next
  -- Step L5: `addi s0, s0, 8; j boot_loop`
  have st_end := vmBlk b_lit_next (by decide) hl7 hl7_pc trivial
  set hl8 := b_lit_next.res.toState hl7
  have hl8_mem : ∀ a, hl8.getMem a = hl7.getMem a := fun _ => rfl
  have hl8_s0 : hl8.getReg .x8 = VM_UOPS + BitVec.ofNat 64 (8 * (uop :: acc).length) := by
    change hl7.getReg .x8 + 8#64 = _
    rw [hl7_s0]; simp only [List.length_cons]
    apply BitVec.eq_of_toNat_eq
    simp only [VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hacc_lt ⊢; omega
  have st_all := (((((st_lop.trans st_l12).trans st_rs2chk).trans st_l3).trans st_immchk0).trans st_l4).trans st_end
  refine ⟨hl8, 3 + k12 + 2 + k3 + 2 + k4 + 2, by omega,
    Steps.of_eq st_all
      (by dsimp only [b_lit_op.res, b_lit_rs2_chk.res, b_lit_imm_chk0.res, b_lit_next.res])
      (by dsimp only [b_lit_op.res, b_lit_rs2_chk.res, b_lit_imm_chk0.res, b_lit_next.res]),
    rfl, ?_⟩
  exact {
    lenLe := by simp; omega
    sp := hl7_sp, s0 := hl8_s0, s1 := hl7_s1
    bs := { posLe := hl7_bs.posLe, bsEq := hl7_bs.bsEq, bufLt := hl7_bs.bufLt, remLe := hl7_bs.remLe,
            s2 := hl7_bs.s2, s3 := hl7_bs.s3, s4 := hl7_bs.s4 }
    blob := h7_inv.blob.of_set_uop hacc_lt (fun a hne => by rw [hl8_mem, hl7_mem, if_neg hne])
    uops := fun i hi => by
      simp only [List.length_cons] at hi
      simp only [List.reverse_cons]
      by_cases hilt : i < acc.length
      · rw [List.getElem_append_left (by rw [List.length_reverse]; exact hilt),
            hl8_mem, hl7_mem, if_neg (uops_slot_ne_earlier acc.length i hilt hacc_lt)]
        exact h7_inv.uops i hilt
      · have hieq : i = acc.length := by omega
        subst hieq
        rw [List.getElem_append_right (by rw [List.length_reverse])]; simp [hl8_mem, hl7_mem]
    zeroTail := fun i hge hilt => by
      simp only [List.length_cons] at hge
      rw [hl8_mem, hl7_mem, if_neg (uops_slot_ne_later acc.length i (by omega) hilt)]
      exact h7_inv.zeroTail i (by omega) hilt
    outM := fun a ha => by
      rw [hl8_mem, hl7_mem, if_neg (uops_slot_ne_outside acc.length hacc_lt ha)]
      exact h7_inv.outM a ha }

/-! ### 6. Main boot loop (`PV 4 .. PV 61` → `PV 91`) & `zero_blob` (`PV 95 .. PV 97`) -/

private theorem lzCopyAux_dist_le : ∀ bias dist len acc acc',
    0 < len → lzCopyAux bias dist len acc = some acc' → dist ≤ acc.length ∧ acc'.length = acc.length + len
  | _, _, 0, _, _, hlen, _ => by omega
  | bias, dist, len + 1, acc, acc', _, h => by
    unfold lzCopyAux at h
    cases hg : acc[dist - 1]? with
    | none => rw [hg] at h; cases h
    | some w =>
      rw [hg] at h; simp only [Bind.bind, Option.bind_some] at h
      have hlt : dist - 1 < acc.length := (List.getElem?_eq_some_iff.mp hg).1
      cases len with
      | zero =>
        simp only [lzCopyAux, Option.some.injEq] at h; subst h; simp; omega
      | succ k =>
        have ih := lzCopyAux_dist_le bias dist (k + 1) ((w + bias) :: acc) acc' (by omega) h
        simp only [List.length_cons] at ih; omega

set_option maxRecDepth 24000 in
private theorem step_boot_loop {h0 : MachineState} :
    ∀ (rem fuel : Nat) {st stf : BitSt} {acc out : List Word} {h : MachineState},
      acc.length + rem = N_UOPS →
      vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st acc = some (out, stf) →
      BootInv h h0 acc st →
      h.pc = PC_BOOT_LOOP →
      ∃ h' k, k ≤ 1300 * rem + 1 ∧ Steps emuKeygenImage h k k h' ∧
        h'.pc = PC_BOOT_DONE ∧ BootInv h' h0 out.reverse stf ∧ out.length = N_UOPS := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro fuel st stf acc out h hsum hdec hinv hpc
    have st_chk := vmBlk b_bl_chk (by decide) h hpc trivial
    set h1 := b_bl_chk.res.toState h
    cases rem with
    | zero =>
      simp only [vmDecodeAux, Option.some.injEq, Prod.mk.injEq] at hdec
      obtain ⟨rfl, rfl⟩ := hdec
      have hlen : acc.length = N_UOPS := by omega
      have h1_pc : h1.pc = PC_BOOT_DONE := by
        simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [hinv.s0, hinv.s1, hlen]; decide
      exact ⟨h1, 1, by decide,
        Steps.of_eq st_chk (by dsimp only [b_bl_chk.res]) (by dsimp only [b_bl_chk.res]),
        h1_pc,
        { lenLe := by simpa using hinv.lenLe, sp := hinv.sp,
          s0 := by change h.getReg .x8 = _; simpa using hinv.s0, s1 := hinv.s1,
          bs := { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
                  s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 },
          blob := hinv.blob.of_mem_eq (h' := h1) (fun _ => rfl),
          uops := fun i hi => by
            have hi' : i < acc.length := by simpa using hi
            change h.getMem _ = _; simpa [List.reverse_reverse] using hinv.uops i hi',
          zeroTail := fun i hge hilt => by
            change h.getMem _ = _; exact hinv.zeroTail i (by simpa using hge) hilt,
          outM := fun a ha => hinv.outM a ha },
        by simp [hlen]⟩
    | succ rem =>
      cases fuel with
      | zero => simp [vmDecodeAux] at hdec
      | succ fuel =>
        unfold vmDecodeAux at hdec
        have hacc_lt : acc.length < N_UOPS := by omega
        have hult : BitVec.ult (VM_UOPS + BitVec.ofNat 64 (8 * acc.length))
            (VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS)) = true := by
          simp only [BitVec.ult, VM_UOPS, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_true_eq] at hacc_lt ⊢
          omega
        have h1_pc : h1.pc = PV 5 := by
          simp only [h1, Result.toState_pc, b_bl_chk.res, E.eval, BinOp.eval, CmpOp.eval]
          simp only [hinv.s0, hinv.s1, hult]; decide
        cases htag : huffDecMode true vmTTag st with
        | none => rw [htag] at hdec; cases hdec
        | some pt =>
          rcases pt with ⟨tid, st1⟩
          rw [htag] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
          cases hopB : vmTagInfo[2 * tid]? with
          | none => rw [hopB] at hdec; cases hdec
          | some opB =>
            rw [hopB] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
            cases hflB : vmTagInfo[2 * tid + 1]? with
            | none => rw [hflB] at hdec; cases hdec
            | some flB =>
              rw [hflB] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
              have st_tag1 := vmBlk b_bl_tag (by decide) h1 h1_pc trivial
              set h2 := b_bl_tag.res.toState h1
              have h2_a0 : h2.getReg .x10 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_T_TAG) := by
                change h.getReg .x2 = _
                rw [hinv.sp]; decide
              have h2_bs : BitStAt h2 st :=
                { posLe := hinv.bs.posLe, bsEq := hinv.bs.bsEq, bufLt := hinv.bs.bufLt, remLe := hinv.bs.remLe,
                  s2 := hinv.bs.s2, s3 := hinv.bs.s3, s4 := hinv.bs.s4 }
              have h2_x8v : accessValid (h2.getReg .x8 + signExtend12 0xff9#12) 1 = true := by
                change accessValid (h.getReg .x8 + signExtend12 0xff9#12) 1 = true
                rw [hinv.s0]; exact prev_rd_addr_valid acc.length hinv.lenLe
              obtain ⟨h3, ktag, hktag, st_tag2, h3_pc, h3_tid, htid_lt, h3_bs, h3_boot, h3_mem⟩ :=
                step_huff_dec true OFF_T_TAG MAX_HLEN (by rw [vmKgData_len]; decide) (by decide)
                  sumBytes_tTag (by intro _; rw [vmKgData_len]; decide)
                  (retpc := PV 7) (hinv.blob.of_mem_eq (h' := h2) (fun _ => rfl)) h2_bs htag rfl h2_a0 rfl (by decide) h2_x8v
              let h4 := h3
              have tidlt : tid < 62 := by
                have := (List.getElem?_eq_some_iff.mp hflB).1
                rw [tagColumnLength] at this
                omega
              have hti_len : 2 * tid + 1 < OFF_BS - OFF_TAG_INFO := by
                unfold OFF_TAG_INFO OFF_BS; omega
              obtain ⟨colOp, colFl⟩ := tagColumns ⟨tid,tidlt⟩
              change vmTagInfo[2 * tid]? = vmKgData[OFF_TAG_INFO + tid]? at colOp
              change vmTagInfo[2 * tid + 1]? = vmKgData[OFF_TAG_INFO + 62 + tid]? at colFl
              have hop_pos : OFF_TAG_INFO + tid < vmKgData.length := by
                rw [vmKgData_len]; unfold OFF_TAG_INFO; omega
              have hfl_pos : OFF_TAG_INFO + 62 + tid < vmKgData.length := by
                rw [vmKgData_len]; unfold OFF_TAG_INFO; omega
              have hopB_eq : opB = vmKgData[OFF_TAG_INFO + tid]'hop_pos :=
                ((List.getElem?_eq_some_iff.mp (colOp.symm.trans hopB)).2).symm
              have hflB_eq : flB = vmKgData[OFF_TAG_INFO + 62 + tid]'hfl_pos :=
                ((List.getElem?_eq_some_iff.mp (colFl.symm.trans hflB)).2).symm
              have h4_t0 : h4.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tid) := by
                simpa [OFF_T_TAG] using h3_tid
              have hf_lbu_op : fetch emuKeygenImage h4 = some (.base (.LBU .x25 .x13 76#12)) := by
                rw [vm_fetch_word 7 0x04c6cc83#32 (by decide) h4 h3_pc]; rfl
              have h4_op_addr : h4.getReg .x13 + signExtend12 76#12 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + tid)) := by
                rw [h4_t0, show signExtend12 76#12 = 76#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_TAG_INFO]
                unfold OFF_TAG_INFO OFF_BS at hti_len; omega
              have hv_lbu_op : accessValid (h4.getReg .x13 + signExtend12 76#12) 1 = true := by
                rw [h4_op_addr]; exact blob_addr_valid _ hop_pos
              have st_op := Steps_of_lbu hf_lbu_op hv_lbu_op
              set h5 := (h4.setReg .x25 ((h4.getByte (h4.getReg .x13 + signExtend12 76#12)).zeroExtend 64)).setPC (h4.pc + 4#64)
              have h5_pc : h5.pc = PV 8 := by change h4.pc + 4#64 = PV 8; rw [show h4.pc = PV 7 from h3_pc]; decide
              have h5_t0 : h5.getReg .x13 = BitVec.ofNat 64 (VM_DATA_BASE + tid) := by
                simpa [h5, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h4_t0
              have h5_s9 : h5.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                have hg : h5.getReg .x25 = (h4.getByte (h4.getReg .x13 + signExtend12 76#12)).zeroExtend 64 := by
                  simp [h5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
                rw [hg, h4_op_addr]
                have hgetb : h4.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + tid))) = opB := by
                  rw [hopB_eq]; exact (hinv.blob.of_mem_eq (h' := h4) h3_mem) _ hop_pos
                rw [hgetb]; apply BitVec.eq_of_toNat_eq
                simp [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
              have hf_lb_fl : fetch emuKeygenImage h5 = some (.base (.LB .x24 .x13 138#12)) := by
                rw [vm_fetch_word 8 0x08a68c03#32 (by decide) h5 h5_pc]; rfl
              have h5_fl_addr : h5.getReg .x13 + signExtend12 138#12 = BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 62 + tid)) := by
                rw [h5_t0, show signExtend12 138#12 = 138#64 from by decide]
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, OFF_TAG_INFO]
                unfold OFF_TAG_INFO OFF_BS at hti_len; omega
              have hv_lb_fl : accessValid (h5.getReg .x13 + signExtend12 138#12) 1 = true := by
                rw [h5_fl_addr]; exact blob_addr_valid _ hfl_pos
              have st_fl := Steps.of_lb hf_lb_fl hv_lb_fl
              set h6 := (h5.setReg .x24 ((h5.getByte (h5.getReg .x13 + signExtend12 138#12)).signExtend 64)).setPC (h5.pc + 4#64)
              have h6_pc : h6.pc = PV 9 := by change h5.pc + 4#64 = PV 9; rw [h5_pc]; decide
              have h6_s8 : h6.getReg .x24 = flB.signExtend 64 := by
                have hg : h6.getReg .x24 = (h5.getByte (h5.getReg .x13 + signExtend12 138#12)).signExtend 64 := by
                  simp [h6, MachineState.getReg_setPC, MachineState.getReg_setReg_eq]
                rw [hg, h5_fl_addr]
                have hgetb : h5.getByte (BitVec.ofNat 64 (VM_DATA_BASE + (OFF_TAG_INFO + 62 + tid))) = flB := by
                  rw [hflB_eq]; exact (hinv.blob.of_mem_eq (h' := h5) h3_mem) _ hfl_pos
                rw [hgetb]
              have h6_s9 : h6.getReg .x25 = BitVec.ofNat 64 opB.toNat := by
                simpa [h6, MachineState.setPC, MachineState.setReg, MachineState.getReg] using h5_s9
              have st_lzc := vmBlk b_bl_lz_chk (by decide) h6 h6_pc trivial
              set h7 := b_bl_lz_chk.res.toState h6
              have h7_inv : BootInv h7 h0 acc st1 :=
                { lenLe := hinv.lenLe,
                  sp := h3_boot.1.trans hinv.sp,
                  s0 := h3_boot.2.1.trans hinv.s0, s1 := h3_boot.2.2.1.trans hinv.s1,
                  bs := { posLe := h3_bs.posLe, bsEq := h3_bs.bsEq, bufLt := h3_bs.bufLt, remLe := h3_bs.remLe,
                          s2 := h3_bs.s2, s3 := h3_bs.s3, s4 := h3_bs.s4 },
                  blob := hinv.blob.of_mem_eq (h' := h7) h3_mem,
                  uops := fun i hi => (h3_mem _).trans (hinv.uops i hi),
                  zeroTail := fun i hge hilt => (h3_mem _).trans (hinv.zeroTail i hge hilt),
                  outM := fun a ha => (h3_mem a).trans (hinv.outM a ha) }
              have st_pre : Steps emuKeygenImage h (1 + 2 + ktag + 1 + 1 + 1) (1 + 2 + ktag + 1 + 1 + 1) h7 :=
                Steps.of_eq (((((st_chk.trans st_tag1).trans st_tag2).trans st_op).trans st_fl).trans st_lzc)
                  (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_lz_chk.res])
                  (by dsimp only [b_bl_chk.res, b_bl_tag.res, b_bl_lz_chk.res])
              by_cases hlz : (flB.toNat &&& 128) ≠ 0
              · have hlzb : ((flB.toNat &&& 128) != 0) = true := bne_iff_ne.mpr hlz
                simp only [hlzb, ↓reduceIte] at hdec
                set ln : Nat := if flB.toNat &&& 64 == 0 then opB.toNat else 1
                by_cases hbad : (flB.toNat &&& 15) == 0 ∨ ln == 0 ∨ ln > rem + 1 ∨ (flB.toNat &&& 64 != 0 && decide (58 ≤ opB.toNat))
                · rw [if_pos hbad] at hdec; cases hdec
                · rw [if_neg hbad] at hdec
                  have hdb_pos : 0 < (flB.toNat &&& 15) := by
                    have : (flB.toNat &&& 15) ≠ 0 := fun h0 => hbad (Or.inl (beq_iff_eq.mpr h0)); omega
                  have hdb_lt : (flB.toNat &&& 15) < 16 := by
                    have := Nat.and_le_right (n := flB.toNat) (m := 15); omega
                  have hln_pos : 0 < ln := by
                    have : ln ≠ 0 := fun h0 => hbad (Or.inr (Or.inl (beq_iff_eq.mpr h0))); omega
                  have hln_le : ln ≤ rem + 1 := by
                    have : ¬ (ln > rem + 1) := fun hgt => hbad (Or.inr (Or.inr (Or.inl hgt))); omega
                  have hop_lt58 : flB.toNat &&& 64 ≠ 0 → opB.toNat < 58 := by
                    intro hnz
                    by_contra hge
                    have hge' : 58 ≤ opB.toNat := by omega
                    exact hbad (Or.inr (Or.inr (Or.inr (by simp [bne_iff_ne.mpr hnz, hge']))))
                  cases hrb : readBits (flB.toNat &&& 15) st1 with
                  | none => rw [hrb] at hdec; cases hdec
                  | some prb =>
                    rcases prb with ⟨d0, st2⟩
                    rw [hrb] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                    cases hlzc : lzCopyAux (lzBias opB.toNat flB.toNat) (d0 + 1) ln acc with
                    | none => rw [hlzc] at hdec; cases hdec
                    | some acc' =>
                      rw [hlzc] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                      have ⟨hd_le, hacc'_len⟩ := lzCopyAux_dist_le (lzBias opB.toNat flB.toNat) (d0 + 1) ln acc acc' hln_pos hlzc
                      have h7_pc : h7.pc = PV 10 := by
                        simp only [h7, Result.toState_pc, b_bl_lz_chk.res, E.eval, BinOp.eval, CmpOp.eval]
                        simp only [h6_s8, signExtend_byte_bge_zero flB, decide_eq_false hlz]; decide
                      have st_dc := vmBlk b_lz_dist_call (by decide) h7 h7_pc trivial
                      set hdc := b_lz_dist_call.res.toState h7
                      have hdc_a0 : hdc.getReg .x10 = BitVec.ofNat 64 (flB.toNat &&& 15) := by
                        change h7.getReg .x24 &&& 15#64 = _
                        rw [show h7.getReg .x24 = flB.signExtend 64 from h6_s8, signExtend_byte_and_15]
                      have hdc_bs : BitStAt hdc st1 :=
                        { posLe := h7_inv.bs.posLe, bsEq := h7_inv.bs.bsEq, bufLt := h7_inv.bs.bufLt, remLe := h7_inv.bs.remLe,
                          s2 := h7_inv.bs.s2, s3 := h7_inv.bs.s3, s4 := h7_inv.bs.s4 }
                      obtain ⟨hrbS, krb, hkrb, st_rb, hrb_pc, hrb_a0, hd0_lt, hrb_bs, hrb_boot, hrb_mem⟩ :=
                        step_read_bits (retpc := PV 12) hdb_pos (by omega) (h7_inv.blob.of_mem_eq (h' := hdc) (fun _ => rfl)) hdc_bs hrb rfl hdc_a0 rfl (by decide)
                      have st_ptr := vmBlk b_lz_ptr_bias (by decide) hrbS hrb_pc trivial
                      set hp0 := b_lz_ptr_bias.res.toState hrbS
                      have hp0_t0 : (hp0.getReg .x8 - hp0.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) := by
                        change hrbS.getReg .x8 - (hrbS.getReg .x11 <<< ((3#64 : Word).toNat % 64)) + 0xfffffffffffffff8#64 = _
                        rw [hrb_boot.2.1.trans h7_inv.s0, hrb_a0]
                        have hsh : ((3#64 : Word).toNat % 64) = 3 := by decide
                        have fold : ∀ a b : Word, a - (b <<< 3) + 0xfffffffffffffff8#64 = a - ((b+1#64) <<< 3) := by
                          intro a b
                          rw [BitVec.shiftLeft_add_distrib, ← sub_sub, sub_eq_add_neg _ ((1#64 : Word) <<< 3), show -((1#64 : Word) <<< 3) = 0xfffffffffffffff8#64 by decide]
                        rw [hsh, fold]; apply BitVec.eq_of_toNat_eq
                        simp only [VM_UOPS, N_UOPS, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft,
                          BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hacc_lt hd_le ⊢
                        have : d0 < 2 ^ 16 := lt_of_lt_of_le hd0_lt (Nat.pow_le_pow_right (by decide) (by omega))
                        omega
                      have hp0_t2 : hp0.getReg .x7 = lzBias opB.toNat flB.toNat := by
                        change ((hrbS.getReg .x24 &&& 48#64) <<< ((31#64 : Word).toNat % 64)) |||
                          ((hrbS.getReg .x24 &&& 64#64) <<< ((hrbS.getReg .x25).toNat % 64)) = _
                        rw [hrb_boot.2.2.2.2.2.trans h6_s9, hrb_boot.2.2.2.2.1.trans h6_s8]
                        unfold lzBias
                        rw [show BitVec.ofNat 8 flB.toNat = flB by simp]
                      have hp0_inv : BootInv hp0 h0 acc st2 :=
                        { lenLe := h7_inv.lenLe, sp := hrb_boot.1.trans h7_inv.sp,
                          s0 := hrb_boot.2.1.trans h7_inv.s0, s1 := hrb_boot.2.2.1.trans h7_inv.s1,
                          bs := { posLe := hrb_bs.posLe, bsEq := hrb_bs.bsEq, bufLt := hrb_bs.bufLt, remLe := hrb_bs.remLe,
                                  s2 := hrb_bs.s2, s3 := hrb_bs.s3, s4 := hrb_bs.s4 },
                          blob := h7_inv.blob.of_mem_eq (h' := hp0) hrb_mem,
                          uops := fun i hi => (hrb_mem _).trans (h7_inv.uops i hi),
                          zeroTail := fun i hge hilt => (hrb_mem _).trans (h7_inv.zeroTail i hge hilt),
                          outM := fun a ha => (hrb_mem a).trans (h7_inv.outM a ha) }
                      have hreach_cp : ∃ hp kset, kset ≤ 1 ∧ Steps emuKeygenImage hp0 kset kset hp ∧
                          hp.pc = PC_LZ_CP ∧ BootInv hp h0 acc st2 ∧
                          (hp.getReg .x8 - hp.getReg .x11) + 0xfffffffffffffff8#64 = VM_UOPS + BitVec.ofNat 64 (8 * (acc.length - (d0 + 1))) ∧
                          hp.getReg .x7 = lzBias opB.toNat flB.toNat ∧
                          hp.getReg .x25 = BitVec.ofNat 64 ln := by
                        by_cases hf64 : flB.toNat &&& 64 = 0
                        · have hln_eq : ln = opB.toNat := by simp [ln, hf64]
                          have hp0_pc : hp0.pc = PC_LZ_CP := by
                            simp only [hp0, Result.toState_pc, b_lz_ptr_bias.res, E.eval, BinOp.eval, CmpOp.eval,
                              hrb_boot.2.2.2.2.1.trans h6_s8, hrb_boot.2.2.2.2.2.trans h6_s9, lz_bit64_zero flB opB hf64]
                            decide
                          refine ⟨hp0, 0, by decide, Steps.refl _, hp0_pc, hp0_inv, hp0_t0, hp0_t2, ?_⟩
                          rw [hln_eq]; exact hrb_boot.2.2.2.2.2.trans h6_s9
                        · have hln_eq : ln = 1 := by simp [ln, hf64]
                          have hp0_pc : hp0.pc = PV 19 := by
                            have hne := lz_bit64_ne_zero flB opB hf64 (hop_lt58 hf64)
                            simp only [hp0, Result.toState_pc, b_lz_ptr_bias.res, E.eval, BinOp.eval, CmpOp.eval,
                              hrb_boot.2.2.2.2.1.trans h6_s8, hrb_boot.2.2.2.2.2.trans h6_s9,
                              beq_iff_eq, hne, ↓reduceIte]
                            decide
                          have st_s1 := vmBlk b_lz_set1 (by decide) hp0 hp0_pc trivial
                          set hp1 := b_lz_set1.res.toState hp0
                          refine ⟨hp1, 1, le_rfl, Steps.of_eq st_s1 (by dsimp only [b_lz_set1.res]) (by dsimp only [b_lz_set1.res]),
                            rfl,
                            { lenLe := hp0_inv.lenLe, sp := hp0_inv.sp, s0 := hp0_inv.s0, s1 := hp0_inv.s1,
                              bs := { posLe := hp0_inv.bs.posLe, bsEq := hp0_inv.bs.bsEq, bufLt := hp0_inv.bs.bufLt,
                                      remLe := hp0_inv.bs.remLe, s2 := hp0_inv.bs.s2, s3 := hp0_inv.bs.s3, s4 := hp0_inv.bs.s4 },
                              blob := hp0_inv.blob, uops := hp0_inv.uops, zeroTail := hp0_inv.zeroTail, outM := hp0_inv.outM },
                            hp0_t0, hp0_t2, ?_⟩
                          rw [hln_eq]; rfl
                      obtain ⟨hp, kset, hkset, st_set, hp_pc, hp_inv, hp_t0, hp_t2, hp_s9⟩ := hreach_cp
                      obtain ⟨hcp, st_cp, hcp_pc, hcp_inv, _⟩ :=
                        step_lz_cp (lzBias opB.toNat flB.toNat) (d0 + 1) (by omega) ln hln_pos
                          hd_le (by omega) hlzc hp_inv hp_pc hp_t0 hp_t2 hp_s9
                      have st_end := vmBlk b_lz_end (by decide) hcp hcp_pc trivial
                      set h8 := b_lz_end.res.toState hcp
                      have h8_inv : BootInv h8 h0 acc' st2 :=
                        { lenLe := hcp_inv.lenLe, sp := hcp_inv.sp, s0 := hcp_inv.s0, s1 := hcp_inv.s1,
                          bs := { posLe := hcp_inv.bs.posLe, bsEq := hcp_inv.bs.bsEq, bufLt := hcp_inv.bs.bufLt, remLe := hcp_inv.bs.remLe,
                                  s2 := hcp_inv.bs.s2, s3 := hcp_inv.bs.s3, s4 := hcp_inv.bs.s4 },
                          blob := hcp_inv.blob, uops := hcp_inv.uops, zeroTail := hcp_inv.zeroTail, outM := hcp_inv.outM }
                      obtain ⟨hf', ktail, hktail, st_tail, hf'_pc, hf'_inv, hout_len⟩ :=
                        ih (rem + 1 - ln) (by omega) fuel (by omega) hdec h8_inv rfl
                      have st_lz_all : Steps emuKeygenImage h7 (2 + krb + 7 + kset + 7 * ln + 1)
                          (2 + krb + 7 + kset + 7 * ln + 1) h8 :=
                        Steps.of_eq (((((st_dc.trans st_rb).trans st_ptr).trans st_set).trans st_cp).trans st_end)
                          (by dsimp only [b_lz_dist_call.res, b_lz_ptr_bias.res, b_lz_end.res])
                          (by dsimp only [b_lz_dist_call.res, b_lz_ptr_bias.res, b_lz_end.res])
                      exact ⟨hf', (1 + 2 + ktag + 1 + 1 + 1) + (2 + krb + 7 + kset + 7 * ln + 1) + ktail,
                        by omega, (st_pre.trans st_lz_all).trans st_tail, hf'_pc, hf'_inv, hout_len⟩
              · have hlz_0 : (flB.toNat &&& 128) = 0 := by omega
                have hlzb : ((flB.toNat &&& 128) != 0) = false := by simp [hlz_0]
                simp only [hlzb, Bool.false_eq_true, ↓reduceIte] at hdec
                have h7_pc : h7.pc = PC_BOOT_LIT := by
                  simp only [h7, Result.toState_pc, b_bl_lz_chk.res, E.eval, BinOp.eval, CmpOp.eval]
                  simp only [h6_s8, signExtend_byte_bge_zero flB, decide_eq_true hlz_0]; decide
                have h7_s8 : h7.getReg .x24 = BitVec.ofNat 64 flB.toNat :=
                  (show h7.getReg .x24 = flB.signExtend 64 from h6_s8).trans (signExtend_byte_eq_ofNat flB hlz_0)
                have h7_s9 : h7.getReg .x25 = BitVec.ofNat 64 opB.toNat := h6_s9
                have hsplit_lit : ∃ rd8 rs1_8 rs2_8 imm st2 st3 st4 st5,
                    (if flB.toNat &&& 32 != 0 then huffDecReg vmTReg acc st1 else some (0, st1)) = some (rd8, st2) ∧
                    (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
                     else if flB.toNat &&& 1 != 0 then huffDecReg vmTReg acc st2 else some (0, st2)) = some (rs1_8, st3) ∧
                    (if flB.toNat &&& 64 != 0 then huffDecReg vmTReg acc st3 else some (0, st3)) = some (rs2_8, st4) ∧
                    (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                     else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                    vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                      (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some (out, stf) := by
                  have htail3 : ∀ rd8 rs1_8 rs2_8 st4,
                      (do
                        let (immW, st8) ←
                          if flB.toNat &&& 28 == 0 then some (0#64, st4)
                          else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                          (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc)) = some (out, stf) →
                      ∃ imm st5,
                        (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                         else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                          (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some (out, stf) := by
                    intro rd8 rs1_8 rs2_8 st4 ht
                    by_cases h16 : (flB.toNat &&& 28 == 0) = true
                    · simp only [h16, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                      exact ⟨0#64, st4, rfl, ht⟩
                    · simp only [h16, ↓reduceIte] at ht ⊢
                      cases him : vmImmediate vmTImm st4 with
                      | none => simp [him] at ht
                      | some p =>
                        rcases p with ⟨w0, st7⟩
                        simp only [him, Bind.bind, Option.bind_some] at ht ⊢
                        exact ⟨w0 <<< immShiftAmt flB.toNat, st7, rfl, ht⟩
                  have htail2 : ∀ rd8 rs1_8 st3,
                      (do
                        let (rs2_8, st4) ← if flB.toNat &&& 64 != 0 then huffDecReg vmTReg acc st3 else some (0, st3)
                        let (immW, st8) ←
                          if flB.toNat &&& 28 == 0 then some (0#64, st4)
                          else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                          (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc)) = some (out, stf) →
                      ∃ rs2_8 imm st4 st5,
                        (if flB.toNat &&& 64 != 0 then huffDecReg vmTReg acc st3 else some (0, st3)) = some (rs2_8, st4) ∧
                        (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                         else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                          (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some (out, stf) := by
                    intro rd8 rs1_8 st3 ht
                    by_cases h8 : (flB.toNat &&& 64 != 0) = true
                    · simp only [h8, ↓reduceIte] at ht ⊢
                      cases hr : huffDecReg vmTReg acc st3 with
                      | none => simp [hr] at ht
                      | some p =>
                        rcases p with ⟨rs2_8, st4⟩
                        simp only [hr, Bind.bind, Option.bind_some] at ht
                        obtain ⟨imm, st5, hi, hd⟩ := htail3 rd8 rs1_8 rs2_8 st4 ht
                        exact ⟨rs2_8, imm, st4, st5, rfl, hi, hd⟩
                    · simp only [h8, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                      obtain ⟨imm, st5, hi, hd⟩ := htail3 rd8 rs1_8 0 st3 ht
                      exact ⟨0, imm, st3, st5, rfl, hi, hd⟩
                  have htail1 : ∀ rd8 st2,
                      (do
                        let (rs1_8, st3) ←
                          if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
                          else if flB.toNat &&& 1 != 0 then huffDecReg vmTReg acc st2 else some (0, st2)
                        let (rs2_8, st4) ← if flB.toNat &&& 64 != 0 then huffDecReg vmTReg acc st3 else some (0, st3)
                        let (immW, st8) ←
                          if flB.toNat &&& 28 == 0 then some (0#64, st4)
                          else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st8
                          (packUop opB.toNat rd8 rs1_8 rs2_8 immW :: acc)) = some (out, stf) →
                      ∃ rs1_8 rs2_8 imm st3 st4 st5,
                        (if flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0 then some (rd8, st2)
                         else if flB.toNat &&& 1 != 0 then huffDecReg vmTReg acc st2 else some (0, st2)) = some (rs1_8, st3) ∧
                        (if flB.toNat &&& 64 != 0 then huffDecReg vmTReg acc st3 else some (0, st3)) = some (rs2_8, st4) ∧
                        (if flB.toNat &&& 28 == 0 then some (0#64, st4)
                         else do let (w0, st7) ← vmImmediate vmTImm st4; some (w0 <<< immShiftAmt flB.toNat, st7)) = some (imm, st5) ∧
                        vmDecodeAux vmTTag vmTReg vmTImm vmTagInfo fuel rem st5
                          (packUop opB.toNat rd8 rs1_8 rs2_8 imm :: acc) = some (out, stf) := by
                    intro rd8 st2 ht
                    by_cases h14 : (flB.toNat &&& 32 != 0 && flB.toNat &&& 2 != 0) = true
                    · simp only [h14, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                      obtain ⟨rs2_8, imm, st4, st5, hr2, hi, hd⟩ := htail2 rd8 rd8 st2 ht
                      exact ⟨rd8, rs2_8, imm, st2, st4, st5, rfl, hr2, hi, hd⟩
                    · simp only [h14, ↓reduceIte] at ht ⊢
                      by_cases h2 : (flB.toNat &&& 1 != 0) = true
                      · simp only [h2, ↓reduceIte] at ht ⊢
                        cases hr : huffDecReg vmTReg acc st2 with
                        | none => simp [hr] at ht
                        | some p =>
                          rcases p with ⟨rs1_8, st3⟩
                          simp only [hr, Bind.bind, Option.bind_some] at ht
                          obtain ⟨rs2_8, imm, st4, st5, hr2, hi, hd⟩ := htail2 rd8 rs1_8 st3 ht
                          exact ⟨rs1_8, rs2_8, imm, st3, st4, st5, rfl, hr2, hi, hd⟩
                      · simp only [h2, ↓reduceIte, Bind.bind, Option.bind_some] at ht ⊢
                        obtain ⟨rs2_8, imm, st4, st5, hr2, hi, hd⟩ := htail2 rd8 0 st2 ht
                        exact ⟨0, rs2_8, imm, st2, st4, st5, rfl, hr2, hi, hd⟩
                  by_cases h1 : (flB.toNat &&& 32 != 0) = true
                  · rw [if_pos h1] at hdec
                    cases hr : huffDecReg vmTReg acc st1 with
                    | none => simp [hr] at hdec
                    | some p =>
                      rcases p with ⟨rd8, st2⟩
                      rw [hr] at hdec; simp only [Bind.bind, Option.bind_some] at hdec
                      obtain ⟨rs1_8, rs2_8, imm, st3, st4, st5, hr1, hr2, hi, hd⟩ := htail1 rd8 st2 hdec
                      exact ⟨rd8, rs1_8, rs2_8, imm, st2, st3, st4, st5, (by rw [if_pos h1]), hr1, hr2, hi, hd⟩
                  · rw [if_neg h1] at hdec
                    obtain ⟨rs1_8, rs2_8, imm, st3, st4, st5, hr1, hr2, hi, hd⟩ := htail1 0 st1 hdec
                    exact ⟨0, rs1_8, rs2_8, imm, st1, st3, st4, st5, by rw [if_neg h1], hr1, hr2, hi, hd⟩
                obtain ⟨rd8, rs1_8, rs2_8, imm, st2, st3, st4, st5, hrd, hrs1, hrs2, himm, hdec4⟩ := hsplit_lit
                have hflags : flB.toNat &&& 32 = 0 → flB.toNat &&& 2 = 0 := by
                  have hget : vmTagInfo.getD (2*tid+1) 0#8 = flB := by
                    simp [List.getD, hflB]
                  have ha := literal_flags ⟨tid,tidlt⟩
                  simp only [hget,hlz_0,true_implies] at ha
                  exact ha
                obtain ⟨hl8, klit, hklit, st_lit, hl8_pc, hl8_inv⟩ :=
                  step_boot_lit hacc_lt h7_inv h7_pc h7_s8 h7_s9 hflags hrd hrs1 hrs2 himm
                obtain ⟨hf', ktail, hktail, st_tail, hf'_pc, hf'_inv, hout_len⟩ :=
                  ih rem (by omega) fuel (by simp; omega) hdec4 hl8_inv hl8_pc
                exact ⟨hf', (1 + 2 + ktag + 1 + 1 + 1) + klit + ktail, by omega,
                  (st_pre.trans st_lit).trans st_tail, hf'_pc, hf'_inv, hout_len⟩

theorem step_zero_blob :
    ∀ n k (_hn : 0 < n) (_hk : k + n = KG_BLOB_DWORDS) {h : MachineState},
      h.pc = PC_ZERO_BLOB →
      h.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) →
      h.getReg .x18 = 0xfffff0#64 →
      ∃ h', Steps emuKeygenImage h (3 * n) (3 * n) h' ∧
        h'.pc = PV 94 ∧
        (∀ r : Reg, r ≠ .x2 → h'.getReg r = h.getReg r) ∧
        (∀ a : Word, h'.getMem a =
          if ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + j)) then 0#64 else h.getMem a) := by
  intro n
  induction n with
  | zero => intro _ hn; omega
  | succ n ih =>
    intro k _ hk h hpc hsp ht0
    have hv : accessValid (BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)) 8 = true := by
      apply accessValid_of_nat _ 8
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS, MEMORY_BYTES] at hk ⊢; omega
      · simp only [BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hk ⊢; omega
    have hobl : b_zero_blob.res.obligs h := by
      simp only [Result.obligs, b_zero_blob.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
      exact hv
    have st1 := vmBlk b_zero_blob (by decide) h hpc hobl
    set h1 := b_zero_blob.res.toState h
    have h1_sp : h1.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) := by
      change h.getReg .x2 + 8#64 = _
      rw [hsp]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hk ⊢; omega
    have h1_mem : ∀ a, h1.getMem a =
        if a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k) then 0#64 else h.getMem a := by
      intro a
      simp only [h1, Result.toState_getMem, b_zero_blob.res, memEval, Addr.eval, E.eval,
        hsp, BitVec.add_zero]
    have h1_reg : ∀ r : Reg, r ≠ .x2 → h1.getReg r = h.getReg r := fun r hr => by
      cases r <;> first | exact absurd rfl hr | rfl
    by_cases hn0 : n = 0
    · rw [hn0] at hk ⊢
      have hk_last : k = 273 := by unfold KG_BLOB_DWORDS at hk; omega
      have h1_pc : h1.pc = PV 94 := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            hk_last, ht0]; decide
      refine ⟨h1, Steps.of_eq st1 (by dsimp only [b_zero_blob.res]) (by dsimp only [b_zero_blob.res]),
        h1_pc, h1_reg, fun a => ?_⟩
      rw [h1_mem]
      by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
      · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
      · rw [if_neg heq, if_neg (by rintro ⟨j, hj, rfl⟩; exact heq (by congr 2; omega))]
    · have hult : BitVec.ult (BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1))) 0xfffff0#64 = true := by
        simp only [BitVec.ult, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS, decide_eq_true_eq] at hk ⊢; omega
      have h1_pc : h1.pc = PC_ZERO_BLOB := by
        simp only [h1, Result.toState_pc, b_zero_blob.res, E.eval, BinOp.eval, CmpOp.eval]
        simp only [show h.getReg .x2 + 8#64 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1)) from h1_sp,
            ht0, hult]; decide
      obtain ⟨h2, st2, h2_pc, h2_reg, h2_mem⟩ :=
        ih (k + 1) (by omega) (by omega) h1_pc h1_sp ((h1_reg .x18 (by decide)).trans ht0)
      refine ⟨h2, Steps.of_eq (st1.trans st2) (by dsimp only [b_zero_blob.res]; omega) (by dsimp only [b_zero_blob.res]; omega),
        h2_pc, fun r hr => (h2_reg r hr).trans (h1_reg r hr), fun a => ?_⟩
      rw [h2_mem a, h1_mem a]
      by_cases hex : ∃ j < n, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (k + 1 + j))
      · obtain ⟨j, hj, rfl⟩ := hex
        rw [if_pos ⟨j, hj, rfl⟩, if_pos ⟨j + 1, by omega, by congr 2; omega⟩]
      · rw [if_neg hex]
        by_cases heq : a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * k)
        · rw [if_pos heq, if_pos ⟨0, by omega, by simpa using heq⟩]
        · rw [if_neg heq, if_neg]
          rintro ⟨j, hj, rfl⟩
          cases j with
          | zero => exact heq (by simp)
          | succ j' => exact hex ⟨j', by omega, by congr 2; omega⟩

/-! ### 7. End-to-end boot theorem `boot_unpack` -/

private theorem writeBytesAsWords_nil (s : MachineState) (base : Word) :
    s.writeBytesAsWords base [] = s := by
  unfold MachineState.writeBytesAsWords; rfl

private theorem writeBytesAsWords_append_mul8 :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs ys : List Byte),
      xs.length = 8 * n →
      s.writeBytesAsWords base (xs ++ ys) =
        (s.writeBytesAsWords base xs).writeBytesAsWords (base + BitVec.ofNat 64 (8 * n)) ys := by
  intro n
  induction n with
  | zero =>
    intro s base xs ys hx
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; simp [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs ys hx
    have hne : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, rfl⟩
    have htake : ((b :: bs) ++ ys).take 8 = (b :: bs).take 8 := by
      rw [List.take_append_of_le_length (by omega)]
    have hdrop : ((b :: bs) ++ ys).drop 8 = (b :: bs).drop 8 ++ ys := by
      rw [List.drop_append_of_le_length (by omega)]
    rw [List.cons_append, MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
    rw [← List.cons_append, htake, hdrop]
    have hlen : ((b :: bs).drop 8).length = 8 * n := by
      simp only [List.length_drop, List.length_cons] at hx ⊢; omega
    rw [ih _ (base + 8) _ _ hlen]
    congr 1
    have h8 : (8 : Word) + BitVec.ofNat 64 (8 * n) = BitVec.ofNat 64 (8 * (n + 1)) := by
      rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [BitVec.add_assoc, h8]

private theorem writeBytesAsWords_mem_only :
    ∀ (n : Nat) (s : MachineState) (base : Word) (xs : List Byte) (a : Word),
      xs.length = 8 * n →
      (∀ j < n, a ≠ base + BitVec.ofNat 64 (8 * j)) →
      (s.writeBytesAsWords base xs).getMem a = s.getMem a := by
  intro n
  induction n with
  | zero =>
    intro s base xs a hx _
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    subst this; rw [writeBytesAsWords_nil]
  | succ n ih =>
    intro s base xs a hx hne
    have hne0 : xs ≠ [] := by intro h; subst h; simp at hx
    rcases List.exists_cons_of_ne_nil hne0 with ⟨b, bs, rfl⟩
    rw [MachineState.writeBytesAsWords]
    rw [ih _ (base + 8) _ a (by simp only [List.length_drop, List.length_cons] at hx ⊢; omega) (fun j hj => by
      have := hne (j + 1) (by omega)
      have heq : base + 8 + BitVec.ofNat 64 (8 * j) = base + BitVec.ofNat 64 (8 * (j + 1)) := by
        have h8 : (8 : Word) + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (8 * (j + 1)) := by
          rw [show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]; congr 1; omega
        rw [BitVec.add_assoc, h8]
      rw [heq]; exact this)]
    exact setMem_getMem_ne s _ (by simpa using hne 0 (by omega))

private theorem writeBytesAsWords_kgData_mem_only (s : MachineState) (a : Word)
    (hne : ∀ j < 2, a ≠ 0xfffff0#64 + BitVec.ofNat 64 (8 * j)) :
    (s.writeBytesAsWords 0xfffff0#64 kgData).getMem a = s.getMem a := by
  have hlen : kgData.length = 16 := by decide +kernel
  exact writeBytesAsWords_mem_only 2 s 0xfffff0#64 kgData a (by simp [hlen]) hne

private theorem writeBytesAsWords_congr_mem (s1 s2 : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (heq : s1.getMem a = s2.getMem a) :
    (s1.writeBytesAsWords base bs).getMem a = (s2.writeBytesAsWords base bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s1 s2 base with
  | h bs ih =>
    cases bs with
    | nil => rw [writeBytesAsWords_nil, writeBytesAsWords_nil]; exact heq
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords, MachineState.writeBytesAsWords]
      apply ih ((b :: bs').drop 8) (by show ((b :: bs').drop 8).length < (b :: bs').length; simp)
      by_cases hhit : a = base
      · subst hhit; simp [MachineState.setMem, MachineState.getMem]
      · rw [setMem_getMem_ne s1 _ hhit, setMem_getMem_ne s2 _ hhit, heq]

private theorem getMem_emuKgInit_vs_natKgInit (sk : SecretKey) (a : Word)
    (hnotblob : ∀ j < KG_BLOB_DWORDS, a ≠ BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) :
    (emuKgInit sk).getMem a = (natKgInit sk).getMem a := by
  unfold emuKgInit natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a =
    ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a
  apply writeBytesAsWords_congr_mem
  rw [emuKeygen_dataBase, dataBase_keygen]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a =
    (initialMachine.writeBytesAsWords 0xfffff0#64 kgData).getMem a
  have hsplit : vmKgData = vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD := (List.take_append_drop KG_BLOB_PAD vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * KG_BLOB_DWORDS) = 0xfffff0#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  apply writeBytesAsWords_congr_mem
  apply writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
    (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])
  intro j hj
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * j) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj ⊢; omega
  rw [heq]; exact hnotblob j hj

private theorem getMem_natKgInit_blob_zero (sk : SecretKey) (j : Nat) (hj : j < KG_BLOB_DWORDS) :
    (natKgInit sk).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64 := by
  unfold natKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [dataBase_keygen]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj hto; omega)]
  change (initialMachine.writeBytesAsWords 0xfffff0#64 kgData).getMem (BitVec.ofNat 64 (VM_DATA_BASE + 8 * j)) = 0#64
  rw [writeBytesAsWords_kgData_mem_only initialMachine _ (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, KG_BLOB_DWORDS] at hj hto; omega)]
  rfl

private theorem getMem_emuKgInit_vm_zero (sk : SecretKey) (a : Word)
    (ha : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) :
    (emuKgInit sk).getMem a = 0#64 := by
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getMem a = 0#64
  rw [emuKeygen_dataBase]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  change (initialMachine.writeBytesAsWords (BitVec.ofNat 64 VM_DATA_BASE) vmKgData).getMem a = 0#64
  have hsplit : vmKgData = vmKgData.take KG_BLOB_PAD ++ vmKgData.drop KG_BLOB_PAD := (List.take_append_drop KG_BLOB_PAD vmKgData).symm
  rw [hsplit, writeBytesAsWords_append_mul8 KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE)
      (vmKgData.take KG_BLOB_PAD) (vmKgData.drop KG_BLOB_PAD) (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS])]
  have hbase_eq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 (8 * KG_BLOB_DWORDS) = 0xfffff0#64 := by decide
  rw [hbase_eq, vmKgData_tail]
  rw [writeBytesAsWords_kgData_mem_only _ a (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI] at ha hto; omega)]
  rw [writeBytesAsWords_mem_only KG_BLOB_DWORDS initialMachine (BitVec.ofNat 64 VM_DATA_BASE) (vmKgData.take KG_BLOB_PAD) a
      (by simp [vmKgData_len, KG_BLOB_PAD, KG_BLOB_DWORDS]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE, VM_LO, VM_HI, KG_BLOB_DWORDS] at hi ha hto; omega)]
  rfl

private theorem blobAt_emuKgInit (sk : SecretKey) : BlobAt (emuKgInit sk) := by
  intro k hk
  unfold emuKgInit
  change ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase emuKeygenImage)) emuKeygenImage.data).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).getByte (BitVec.ofNat 64 (VM_DATA_BASE + k)) = vmKgData[k]'hk
  rw [emuKeygen_dataBase]
  simp only [MachineState.getByte]
  rw [writeBytesAsWords_mem_only 4 _ (BitVec.ofNat 64 0) (bytes sk) _ (by simp [bytes]) (fun i hi => by
    intro heq; have hto := congrArg BitVec.toNat heq
    rw [alignToDword_toNat] at hto
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE] at hto
    rw [vmKgData_len] at hk; omega)]
  have hb := getByte_writeBytesAsWords_eq initialMachine (BitVec.ofNat 64 VM_DATA_BASE) vmKgData
    (by decide) (by rw [vmKgData_len]; decide) k hk
  have heq : BitVec.ofNat 64 VM_DATA_BASE + BitVec.ofNat 64 k = BitVec.ofNat 64 (VM_DATA_BASE + k) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_DATA_BASE]
    rw [vmKgData_len] at hk; omega
  rw [heq] at hb
  exact hb

/-- Full boot unpack theorem: `emuKeygenImage` starting from `emuKgInit sk` reaches `PC_VM_FETCH`
in at most `1,900,000` steps (with `cycles = steps`) satisfying `HostMatches kgUops64 h' (natKgInit sk)`. -/
theorem boot_unpack (sk : SecretKey) :
    ∃ h' k, k ≤ 1900000 ∧ Steps emuKeygenImage (emuKgInit sk) k k h' ∧
      HostMatches kgUops64 h' (natKgInit sk) := by
  set h0 := emuKgInit sk
  have h0_pc : h0.pc = PV 0 := by
    simp only [h0, emuKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have h0_sp : h0.getReg .x2 = BitVec.ofNat 64 VM_DATA_BASE := by
    simp only [h0, emuKgInit, emuKeygen_dataBase]
    exact MachineState.getReg_setReg_eq (by decide)
  have h0_reg0 : ∀ r : Reg, r ≠ .x2 → h0.getReg r = 0#64 := by
    intro r hr
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    simp only [h0, emuKgInit, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), hwb]
    cases r <;> rfl
  -- Step 1: `b_boot_init` (`PV 0 .. PV 3`)
  have st_init := vmBlk b_boot_init (by decide) h0 h0_pc trivial
  set h1 := b_boot_init.res.toState h0
  have h1_s2 : h1.getReg .x18 = BitVec.ofNat 64 (VM_DATA_BASE + OFF_BS) := by
    change h0.getReg .x2 + BitVec.ofNat 64 OFF_BS = _
    rw [h0_sp]; decide
  have h1_inv : BootInv h1 h0 [] ⟨OFF_BS, vmKgData.drop OFF_BS, 0, 0⟩ :=
    { lenLe := by simp, sp := h0_sp,
      s0 := by change (0xfd0000#64 : Word) = VM_UOPS + BitVec.ofNat 64 (8 * [].length); decide,
      s1 := by change (0xfd2000#64 + 792#64 : Word) = VM_UOPS + BitVec.ofNat 64 (8 * N_UOPS); decide,
      bs := { posLe := by rw [vmKgData_len]; decide, bsEq := rfl, bufLt := by decide, remLe := by decide,
              s2 := h1_s2, s3 := h0_reg0 .x19 (by decide), s4 := h0_reg0 .x20 (by decide) },
      blob := (blobAt_emuKgInit sk).of_mem_eq (h' := h1) (fun _ => rfl),
      uops := fun i hi => by simp at hi,
      zeroTail := fun i _ hilt => getMem_emuKgInit_vm_zero sk _ (by
        simp only [VM_UOPS, VM_LO, VM_HI, N_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hilt ⊢; omega),
      outM := fun _ _ => rfl }
  -- Step 2: `step_boot_loop`
  have hdec_ex : ∃ stf : BitSt, vmDecodeKgRes = some (kgUops64, stf) ∧ stf.pos = KG_BLOB_PAD := by
    have h := vmDecodeKg_eq
    cases hres : vmDecodeKgRes with
    | none => rw [hres] at h; cases h
    | some p =>
      rw [hres] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨p.2, by rw [← h.1], h.2⟩
  obtain ⟨stf, hdec_kg, hstf_pos⟩ := hdec_ex
  obtain ⟨h2, klp, hklp, st_lp, h2_pc, h2_inv, _⟩ :=
    step_boot_loop N_UOPS N_UOPS (by simp) hdec_kg h1_inv rfl
  have h2_s2 : h2.getReg .x18 = 0xfffff0#64 := by
    rw [h2_inv.bs.s2, hstf_pos]; decide
  -- Step 3: `b_boot_done` (`PV 88 .. PV 90`)
  have hobl_done : b_boot_done.res.obligs h2 := by
    simp only [Result.obligs, b_boot_done.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have st_done := vmBlk b_boot_done (by decide) h2 h2_pc hobl_done
  set h3 := b_boot_done.res.toState h2
  have h3_s2 : h3.getReg .x18 = 0xfffff0#64 := h2_s2
  have h3_sp : h3.getReg .x2 = BitVec.ofNat 64 (VM_DATA_BASE + 8 * 0) := by
    change h2.getReg .x2 = _; simpa using h2_inv.sp
  have h3_mem : ∀ a, h3.getMem a = if a = 0xfd8010#64 then 0xfffff0#64 else h2.getMem a := by
    intro a
    simp only [h3, Result.toState_getMem, b_boot_done.res, memEval, Addr.eval, E.eval, BinOp.eval,
      h2_s2]
  -- Step 4: `step_zero_blob` (`PV 91 .. PV 93`)
  obtain ⟨h4, st_zb, h4_pc, h4_reg, h4_mem⟩ :=
    step_zero_blob KG_BLOB_DWORDS 0 (by decide) (by decide) rfl h3_sp h3_s2
  -- Step 5: `b_boot_fin` (`PV 98 .. PV 99`)
  have st_fin := vmBlk b_boot_fin (by decide) h4 h4_pc trivial
  set h5 := b_boot_fin.res.toState h4
  have h5_mem : ∀ a, h5.getMem a = h4.getMem a := fun _ => rfl
  -- Verify `HostMatches kgUops64 h5 (natKgInit sk)`
  have hnat_pc : (natKgInit sk).pc = 0x1000#64 := by
    simp only [natKgInit, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl
  have hnat_reg : ∀ r : Reg, (natKgInit sk).getReg r = if r = .x2 then 0xfffff0#64 else 0#64 := by
    intro r
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg r = s.getReg r := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [writeBytesAsWords_nil]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          rw [ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp)]
          rfl
    unfold natKgInit
    by_cases hr2 : r = .x2
    · subst hr2; rw [if_pos rfl, dataBase_keygen]; exact MachineState.getReg_setReg_eq (by decide)
    · rw [if_neg hr2, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr2), hwb, hwb]; cases r <;> rfl
  refine ⟨h5, 4 + klp + 3 + 3 * KG_BLOB_DWORDS + 2, by simp only [N_UOPS, KG_BLOB_DWORDS] at hklp ⊢; omega,
    Steps.of_eq ((((st_init.trans st_lp).trans st_done).trans st_zb).trans st_fin)
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res])
      (by dsimp only [b_boot_init.res, b_boot_done.res, b_boot_fin.res]),
    { pcH := rfl,
      s0H := (h4_reg .x8 (by decide)).trans rfl,
      s1H := (h4_reg .x9 (by decide)).trans rfl,
      s2H := hnat_pc.symm,
      s4H := by change 0x11c8#64 = PC_HANDLERS_BASE; decide,
      uopsH := fun idx hi => by
        rw [h5_mem, h4_mem]
        have hnotz : ¬ ∃ j < KG_BLOB_DWORDS, VM_UOPS + BitVec.ofNat 64 (8 * idx) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          have hlen : kgUops64.length = N_UOPS := kgUops_len
          simp only [VM_UOPS, VM_DATA_BASE, N_UOPS, KG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hlen hj ⊢; omega
        rw [if_neg hnotz, h3_mem]
        have hlt : idx < 1123 := by have : kgUops64.length = N_UOPS := kgUops_len; unfold N_UOPS at this; omega
        have hne_sp : VM_UOPS + BitVec.ofNat 64 (8 * idx) ≠ 0xfd8010#64 := by
          intro heq; have hto := congrArg BitVec.toNat heq; simp only [VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto; omega
        rw [if_neg hne_sp]
        have hu := h2_inv.uops idx (by simp [hi])
        simpa [List.reverse_reverse] using hu,
      regsH := fun r => by
        rw [h5_mem, h4_mem, hnat_reg r]
        have hr : r.toNat < 32 := by cases r <;> decide
        have hnotz : ¬ ∃ j < KG_BLOB_DWORDS, VM_REGS + BitVec.ofNat 64 (8 * r.toNat) = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j)) := by
          rintro ⟨j, hj, heq⟩; have hto := congrArg BitVec.toNat heq
          simp only [VM_REGS, VM_DATA_BASE, KG_BLOB_DWORDS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto hj; omega
        rw [if_neg hnotz, h3_mem]
        by_cases hr2 : r = .x2
        · subst hr2
          rw [if_pos (by decide : VM_REGS + BitVec.ofNat 64 (8 * Reg.x2.toNat) = 0xfd8010#64), if_pos rfl]
        · have hne2 : VM_REGS + BitVec.ofNat 64 (8 * r.toNat) ≠ 0xfd8010#64 := by
            intro heq; have hto := congrArg BitVec.toNat heq
            simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at hto
            have h2 : r.toNat = 2 := by omega
            cases r <;> first | exact hr2 rfl | (simp [Reg.toNat] at h2)
          rw [if_neg hne2, if_neg hr2]
          rw [h2_inv.outM _ (Or.inr (by simp only [VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
          exact getMem_emuKgInit_vm_zero sk _ (by simp only [VM_REGS, VM_LO, VM_HI, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
      memH := fun a ha => by
        rw [h5_mem, h4_mem]
        by_cases hz : ∃ j < KG_BLOB_DWORDS, a = BitVec.ofNat 64 (VM_DATA_BASE + 8 * (0 + j))
        · rw [if_pos hz]
          obtain ⟨j, hj, rfl⟩ := hz
          simpa [Nat.zero_add] using (getMem_natKgInit_blob_zero sk j hj).symm
        · rw [if_neg hz, h3_mem]
          have hne_sp : a ≠ 0xfd8010#64 := by
            unfold SafeWord VM_LO VM_HI at ha; rintro rfl; simp at ha
          rw [if_neg hne_sp]
          have hout : a.toNat < VM_LO ∨ 0xfd2318 ≤ a.toNat := by
            unfold SafeWord VM_LO VM_HI at ha; unfold VM_LO; omega
          rw [h2_inv.outM a hout]
          exact getMem_emuKgInit_vs_natKgInit sk a (fun j hj heq => hz ⟨j, hj, by simpa using heq⟩) }⟩

end ShrincsGolfCandidate.S2769.Machine.Vm
end -- VmBoot


section -- VmKeygenOk
/-! # End-to-End Black-Box VM Correctness for Keygen (`emu_keygen_ok`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Vm

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Top

set_option maxRecDepth 8000

/-- Multi-step lift of `SafeSteps keygenImage` into `Steps emuKeygenImage`. -/
theorem emu_steps {g g' : MachineState} {k c : Nat}
    (hst : SafeSteps keygenImage g k c g') :
    ∀ {h : MachineState}, HostMatches kgUops64 h g →
      ∃ h' hk hc, hk ≤ 30 * k ∧ hc ≤ 30 * k ∧
        Steps emuKeygenImage h hk hc h' ∧
        HostMatches kgUops64 h' g' := by
  induction hst with
  | refl s =>
    intro h hm
    exact ⟨h, 0, 0, by omega, by omega, Steps.refl h, hm⟩
  | @step s t u i k' c' hf hs hsafe _ ih =>
    intro h hm
    obtain ⟨h1, hk1, hc1, hle1, hce1, st1, hm1⟩ := emu_ordinary_step hm hf hs hsafe
    obtain ⟨h2, hk2, hc2, hle2, hce2, st2, hm2⟩ := ih hm1
    exact ⟨h2, hk1 + hk2, hc1 + hc2, by omega, by omega, st1.trans st2, hm2⟩

/-- Black-box emulation theorem: ANY `SafeSimRun0 keygenImage` proof lifts directly to `emuKeygenImage`
with at most `30` host steps and `30` non-oracle host cycles per guest step, identical oracle
queries, and identical compression counts. -/
theorem SafeSimRun0.emulate {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hrun : SafeSimRun0 keygenImage g ideal m P) :
    ∀ {h : MachineState}, HostMatches kgUops64 h g →
      ∀ (fuel : Nat), 30 * m ≤ fuel →
        ∀ {β : Type} (cont : α → OracleComp HashSpec β) (R : Execution → β → Nat → Nat → Prop),
          (∀ t a c h' hk hc, P t a c → c.steps ≤ m →
            hk ≤ 30 * c.steps → hc ≤ 30 * c.steps →
            HostMatches kgUops64 h' t →
            ExecSim (fun e b tailBlks tailCalls =>
              R (e.charge (hc + ORACLE_QUERY_RISCV_CYCLES * c.blocks) c.blocks)
                b (c.blocks + tailBlks) (c.calls + tailCalls))
              (Riscv.execute emuKeygenImage (fuel - hk) h') (cont a)) →
          ExecSim R (Riscv.execute emuKeygenImage fuel h) (ideal >>= cont) := by
  induction hrun with
  | @of_steps_val s t k cyc α val hst =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨h', hk, hc, hle, hce, rst, hm'⟩ := emu_steps hst hm
    have hfk : fuel - hk + hk = fuel := by omega
    rw [← hfk, rst.execute (fuel - hk), pure_bind]
    apply ExecSim.map_left (fun r => r.charge hc 0)
    have hres := hcont t val ⟨k, cyc, 0, 0⟩ h' hk hc ⟨rfl, rfl, rfl⟩ le_rfl hle hce hm'
    simpa [Nat.mul_zero, Nat.add_zero] using hres
  | @of_hash s q hf ht0 hv hsafe hq =>
    intro h hm fuel hfuel β cont R hcont
    obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, h5, h10, h11, h12, hmem⟩ :=
      emu_ecall_pre hm hf
    obtain ⟨hv_he, hq_he⟩ := emu_hash_input_eq hm h10 h11 h12 hmem hv hsafe
    have hke_fuel : (fuel - ke) + ke = fuel := by omega
    rw [← hke_fuel, ste.execute (fuel - ke)]
    apply ExecSim.map_left (fun r => r.charge ke 0)
    have h1_fuel : (fuel - ke - 1) + 1 = fuel - ke := by omega
    rw [← h1_fuel, execute_hash (fuel - ke - 1) hfe (h5.trans ht0) hv_he, hq_he, hq]
    apply ExecSim.query_bind
    intro a
    apply ExecSim.map_left (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks)
    obtain ⟨h', stpost, hm'⟩ := emu_hash_post a hm hpe hs0 hs1 hs2 hs4 h12 hmem hv hsafe
    have hpost_fuel : (fuel - ke - 1 - 1) + 1 = fuel - ke - 1 := by omega
    rw [← hpost_fuel, stpost.execute (fuel - ke - 1 - 1)]
    apply ExecSim.map_left (fun r => r.charge 1 0)
    have hsub : fuel - ke - 1 - 1 = fuel - (ke + 2) := by omega
    rw [hsub]
    have hres := hcont (writeHash s a) a ⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩
      h' (ke + 2) (ke + 1) ⟨rfl, rfl⟩ le_rfl (by dsimp only; omega) (by dsimp only; omega) hm'
    refine hres.conseq ?_
    intro e b tailBlks tailCalls hr
    have hchg : ((e.charge 1 0).charge (ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks).charge ke 0 =
        e.charge (ke + 1 + ORACLE_QUERY_RISCV_CYCLES * q.blocks) q.blocks := by
      simp only [charge_charge, Nat.zero_add, Nat.add_zero]
      congr 1; omega
    rw [hchg]; exact hr
  | @bind_var s α β ideal₁ ideal₂ m₁ M m₂ P₁ P₂ _ hm' hbound _ ih₁ ih₂ =>
    intro h hm fuel hfuel γ cont R hcont
    rw [bind_assoc]
    apply ih₁ hm fuel (by omega) (fun a => ideal₂ a >>= cont) R
    intro t a c₁ h1 hk₁ hc₁ hp₁ hst₁ hle₁ hce₁ hm₁
    have hbd := hbound t a c₁ hp₁ hst₁
    apply ih₂ t a c₁ hp₁ hst₁ hm₁ (fuel - hk₁) (by omega) cont
      (fun e b tailBlks tailCalls =>
        R (e.charge (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks)
          b (c₁.blocks + tailBlks) (c₁.calls + tailCalls))
    intro u b c₂ h2 hk₂ hc₂ hp₂ hst₂ hle₂ hce₂ hm₂
    have hsub : fuel - hk₁ - hk₂ = fuel - (hk₁ + hk₂) := by omega
    rw [hsub]
    have hres := hcont u b (c₁.add c₂) h2 (hk₁ + hk₂) (hc₁ + hc₂)
      ⟨t, a, c₁, c₂, hp₁, hst₁, hp₂, hst₂, rfl⟩
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add]; omega) hm₂
    refine hres.conseq ?_
    intro e g tailBlks tailCalls hr
    have hchg : (e.charge (hc₂ + ORACLE_QUERY_RISCV_CYCLES * c₂.blocks) c₂.blocks).charge
          (hc₁ + ORACLE_QUERY_RISCV_CYCLES * c₁.blocks) c₁.blocks =
        e.charge (hc₁ + hc₂ + ORACLE_QUERY_RISCV_CYCLES * (c₁.add c₂).blocks) (c₁.add c₂).blocks := by
      simp only [charge_charge, ExecCost.add]
      congr 1; ring
    rw [hchg]
    simpa [ExecCost.add, Nat.add_assoc] using hr
  | @ghost s α γ g0 y m P _ ih =>
    intro h hm fuel hfuel β cont R hcont
    classical
    have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
      rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
    obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
      ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
        dsimp only; split_ifs with h1 h2
        · exact h1
        · exact h2.choose_spec
        · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
    rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
    exact execSim_ghost_base g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
      ih hm fuel hfuel (fun a => cont (a, f a g)) R fun t a c h' hk hc hp hst hle hce hm' =>
        hcont t (a, f a g) c h' hk hc ⟨hp.1, hf1 a g hp.2⟩ hst hle hce hm'
  | @conseq s α ideal m₁ m₂ P₁ P₂ _ hm' himp ih =>
    intro h hm fuel hfuel β cont R hcont
    apply ih hm fuel (by omega) cont R
    intro t a c h' hk hc hp hst hle hce hm''
    exact hcont t a c h' hk hc (himp t a c hp hst) (Nat.le_trans hst hm') hle hce hm''

theorem emu_kg_limit :
    1900000 + 30 * KeygenTopP.KG_STEPS + ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 3) + 100 < CYCLE_LIMIT := by
  decide +kernel

/-- Emulated submission bundle (compressed VM v2.5 keygen + PR #841 sign + verify). -/
def emuImages69 : Program → Image
  | .keygen => emuKeygenImage
  | .verify => images69 .verify
  | .sign   => images69 .sign

def emuSubmission69 : Submission :=
  { sizes := { signature := S_BYTES }, layout := layout69, image := emuImages69 }

theorem emuAdmission69 : emuSubmission69.Admission := by decide +kernel

private theorem readBuffer_of_mem_eq {s1 s2 : MachineState} (hm : ∀ a, s1.getMem a = s2.getMem a)
    (addr n : Nat) : readBuffer s1 addr n = readBuffer s2 addr n := by
  unfold readBuffer; congr 1; apply Finset.sum_congr rfl
  intro i _; simp only [MachineState.getByte, hm]

/-- Emulated keygen simulation: output, exact compressions, and cycle bound `< 2^36`. -/
theorem emu_keygen_sim (sk : SecretKey) :
    ExecSim
      (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧
        e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute emuKeygenImage CYCLE_LIMIT (initialState emuSubmission69 .keygen sk))
      (keygenIdealS searchP sk) := by
  have hinit : initialState emuSubmission69 .keygen sk = emuKgInit sk := by
    simp only [initialState, emuKgInit, emuSubmission69, emuImages69, inputBuffers, layout69, List.foldl]
  have hnat : initialState submission69 .keygen sk = natKgInit sk := by
    simp only [initialState, natKgInit, submission69, images69, inputBuffers, layout69, List.foldl]
  rw [hinit]
  obtain ⟨h0, kboot, hkboot, stboot, hm0⟩ := boot_unpack sk
  rw [← hnat] at hm0
  have hlim := emu_kg_limit
  have hboot_fuel : (CYCLE_LIMIT - kboot) + kboot = CYCLE_LIMIT := by omega
  rw [← hboot_fuel, stboot.execute (CYCLE_LIMIT - kboot)]
  apply ExecSim.map_left (fun r => r.charge kboot 0)
  have hbind : keygenIdealS searchP sk >>= pure = keygenIdealS searchP sk := bind_pure _
  rw [← hbind]
  apply SafeSimRun0.emulate (KeygenTopP.all_run_safe sk) hm0 (CYCLE_LIMIT - kboot) (by omega) pure
  intro t pk c h' hk hc ⟨⟨hfe, h5, h10, hpk, hcost⟩, _⟩ hst hle hce hm'
  obtain ⟨he, ke, hke, ste, hfe_he, _, _, _, _, _, h5_he, h10_he, _, _, hmem_he⟩ :=
    emu_ecall_pre hm' hfe
  have hke_fuel : (CYCLE_LIMIT - kboot - hk - ke) + ke = CYCLE_LIMIT - kboot - hk := by omega
  rw [← hke_fuel, ste.execute (CYCLE_LIMIT - kboot - hk - ke)]
  apply ExecSim.map_left (fun r => r.charge ke 0)
  have h1_fuel : (CYCLE_LIMIT - kboot - hk - ke - 1) + 1 = CYCLE_LIMIT - kboot - hk - ke := by omega
  rw [← h1_fuel, execute_halt (CYCLE_LIMIT - kboot - hk - ke - 1) hfe_he (h5_he.trans h5)]
  apply ExecSim.pure
  have hrb_he : readBuffer he 32 16 = readBuffer h' 32 16 := readBuffer_of_mem_eq hmem_he 32 16
  have hrb_t : readBuffer h' 32 16 = readBuffer t 32 16 :=
    hm'.readBuffer_eq (Or.inl (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Execution.charge, h10_he, h10]
  · simp only [Execution.charge]; rw [hrb_he, hrb_t, hpk]
  · simp [Execution.charge]
  · simp only [Execution.charge]
    have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hcost.2
    omega

/-- **`ProgOkP` for the 3,107 B compressed-code VM v2.5 keygen binary (`-3,089 B` vs PR #841).** -/
theorem emu_keygen_ok : ProgOkP layout69 emuImages69 .keygen := by
  intro h sk
  have ho := eval_run_output emuSubmission69 .keygen sk h
  have hb := eval_run_compressions emuSubmission69 .keygen sk h
  have hy := eval_run_cycles emuSubmission69 .keygen sk h
  have hc := hashCalls_run emuSubmission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (emu_keygen_sim sk).eval h
  refine ⟨?_, (hb.trans h3).trans (compBlocks_map h _ _).symm,
    (hc.trans ((emu_keygen_sim sk).hashCalls_eq h)).trans (hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end ShrincsGolfCandidate.S2769.Machine.Vm
end -- VmKeygenOk
