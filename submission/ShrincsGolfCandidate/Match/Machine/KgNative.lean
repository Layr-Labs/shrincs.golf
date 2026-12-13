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

-- Keygen uses the original fold loop, with no call to the shared signing worker.
private def kgRate (l c r a b : Nat) : Prop := (c < foldA l ∧ r = 33 ∧ a = 19 ∧ b = 21) ∨ (c = foldA l ∧ r = 221 ∧ a = 23 ∧ b = 25) ∨ (foldA l < c ∧ r = 45 ∧ a = 23 ∧ b = 25)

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

private theorem decode_jal_x0_m224 : decodeInstruction 0xf21ff06f#32 = some (.base (.JAL .x0 (BitVec.ofInt 21 (-224)))) := rfl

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
shrincs_block kgCfBodySym := symRun { noAlias := true } ((CODE_KG_coefs.drop 10).take 20) (KCF 10) 40
shrincs_block kgPrfP1Sym := symRun {} ((CODE_KG_coefs.drop 30).take 1) (KCF 30) 10
shrincs_block kgPrfP2Sym := symRun {} ((CODE_KG_coefs.drop 32).take 3) (KCF 32) 10
shrincs_block kgDivInitSym := symRun {} ((CODE_KG_coefs.drop 35).take 8) (KCF 35) 30
shrincs_block kgDivStoreSym := symRun {} ((CODE_KG_coefs.drop 48).take 5) (KCF 48) 30

private theorem divBody_KG : DivBodyKg keygenImage KG_PC_mulmod (KCF 35) :=
  ⟨by decide,
   by have h := CodeAt.sub codeAt_KG_coefs 43 1 (by decide +kernel); rwa [show KCF 35 + BitVec.ofNat 64 (4 * 8) = KCF 43 from rfl],
   ⟨0xe45ff0ef#32, _, by have h := CodeAt.sub codeAt_KG_coefs 44 1 (by decide +kernel); rwa [show KCF 35 + BitVec.ofNat 64 (4 * 9) = KCF 44 from rfl], rfl, by decide⟩,
   by have h := CodeAt.sub codeAt_KG_coefs 45 3 (by decide +kernel); rwa [show KCF 35 + BitVec.ofNat 64 (4 * 10) = KCF 45 from rfl],
   by have h := CodeAt.sub codeAt_KG_coefs 48 5 (by decide +kernel); rwa [show KCF 35 + BitVec.ofNat 64 (4 * 13) = KCF 48 from rfl]⟩

private theorem kg_cf_turn (seed : BitVec 128) (g ncalls c : Nat) (hnc : ncalls ≤ 13) (hc : c < ncalls)
    (s : MachineState) (hpc : s.pc = KCF 30) (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 3 g c 0 0)
    (hR : KgPrfRegs s) (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (hB : PrfBuf s seed 0) :
    SafeSimRun keygenImage s (hQuery (wirePrfHt 3 0 g c seed)) 5 (fun t a k =>
      t.pc = (if c + 1 < ncalls then KCF 30 else KCF 35) ∧ RegsPreserved [.x6, .x12] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 3 g (c + 1) 0 0 ∧ t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧ k = ⟨5, 4 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨h5, h7, h10, h11, h3⟩ := hR
  have s1 := symRun_safe_sound kgPrfP1Sym (CodeAt.sub codeAt_KG_coefs 30 1 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, kgPrfP1Sym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h3]; decide)
  set t1 := kgPrfP1Sym.res.toState s with ht1
  have r1 : ∀ r, t1.getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : t1.getMem 0x1000#64 = packHdr0 TAG_PRF 0 3 g c 0 0 := by
    have := read_reg kgPrfP1Sym.res.st s (KCF 31) .x3 0#64 (v := .reg .x6) rfl
    rw [h3] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → t1.getMem m = s.getMem m := fun m hm => by
    rw [ht1, Result.toState, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [kgPrfP1Sym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; simpa only [Addr.eval, E.eval, h3, BitVec.add_zero] using hm
  have p1 : t1.pc = KCF 31 := rfl
  have hf : fetch keygenImage t1 = some (.base .ECALL) := (CodeAt.fetch_at codeAt_KG_coefs 31 0x00000073#32 rfl t1 p1).trans decode_ecall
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
  have pz : (writeHash t1 a).pc = KCF 32 := by rw [writeHash_pc, p1]; decide
  generalize writeHash t1 a = z at *
  have s3 := symRun_safe_sound kgPrfP2Sym (CodeAt.sub codeAt_KG_coefs 32 3 (by decide +kernel)) z pz (by simp [Result.obligsSafe, kgPrfP2Sym.res, Oblig.allSafe])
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
    ∀ n c, 0 < n → c + n = ncalls → ∀ s : MachineState, s.pc = KCF 30 → s.getReg .x6 = packHdr0 TAG_PRF 0 3 g c 0 0 →
      KgPrfRegs s → s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → PrfBuf s seed 0 →
      SafeSimRun keygenImage s (seqM (fun i => hQuery (wirePrfHt 3 0 g i seed)) n c) (5 * n) (fun t as k =>
        t.pc = KCF 35 ∧ RegsPreserved [.x6, .x12] s t ∧ as.length = n ∧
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
    (s : MachineState) (hpc : s.pc = KCF 35)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls)) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs))
    (hX : X < 2 ^ (64 * (4 * ncalls))) (hL : Lims s (4 * ncalls) X) :
    ∃ t, SafeSteps keygenImage s (110 * (4 * ncalls) + 13) (158 * (4 * ncalls) + 13) t ∧
      t.pc = (if k + 1 = ncoefs then KCF 53 else KCF 35) ∧ RegsPreserved kgDigClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * (k + 1)) ∧ Lims t (4 * ncalls) (X / P_F) ∧
      NodeAt t (BitVec.ofNat 64 (0x4200 + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x4000 + 32 * ncalls), (0x4200 + 32 * k, 0x4200 + 32 * (k + 1))] s t := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_safe_sound kgDivInitSym (CodeAt.sub codeAt_KG_coefs 35 8 (by decide +kernel)) s hpc (by simp [Result.obligsSafe, kgDivInitSym.res, Oblig.allSafe]) (by decide +kernel)
  set t1 := kgDivInitSym.res.toState s with ht1
  have r1 : RegsPreserved kgDigClob s t1 := SymState.regsPreserved rfl s _
  have m1 : ∀ m, t1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have p1 : t1.pc = KCF 35 + BitVec.ofNat 64 (4 * 8) := by change KCF 43 = _; decide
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
  have p2' : t2.pc = KCF 48 := p2.trans (by decide)
  have s3 := symRun_safe_sound kgDivStoreSym (CodeAt.sub codeAt_KG_coefs 48 5 (by decide +kernel)) t2 p2' (by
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
    ∀ d k X, k + d + 1 = ncoefs → ∀ s : MachineState, s.pc = KCF 35 →
      s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * ncalls) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (0x4200 + 32 * k) →
      s.getReg .x20 = BitVec.ofNat 64 (0x4200 + 32 * ncoefs) →
      X < 2 ^ (64 * (4 * ncalls)) → Lims s (4 * ncalls) X →
      ∃ t, SafeSteps keygenImage s ((110 * (4 * ncalls) + 13) * (d + 1)) ((158 * (4 * ncalls) + 13) * (d + 1)) t ∧
        t.pc = KCF 53 ∧ RegsPreserved kgDigClob s t ∧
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
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 g) (ha4 : s.getReg .x14 = KG_COEF_A) :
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
  have ha4' : t1.getReg .x14 = KG_COEF_A := (r1 .x14 (by decide)).trans ha4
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
          rH .x14 (by decide), ha4', hnco_eq]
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
  have ha4'' : t1'.getReg .x14 = KG_COEF_A := (r1' .x14 (by decide)).trans ha4'
  have s2 := symRun_safe_sound kgCfBodySym (CodeAt.sub codeAt_KG_coefs 10 20 (by decide +kernel)) t1' p1' (by
    simp only [Result.obligsSafe, kgCfBodySym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp1', ha4'']; decide)
  set t2 := kgCfBodySym.res.toState t1' with ht2
  have p2 : t2.pc = KCF 30 := rfl
  have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x20] t1' t2 := SymState.regsPreserved rfl t1' _
  have f6 : t2.getReg .x6 = packHdr0 TAG_PRF 0 3 g 0 0 0 := by
    rw [← packHdr0_prfHt 3 g 0 (by decide) (by omega) (by decide)]
    simp only [ht2, Result.toState, SymState.toState_getReg, kgCfBodySym.res, RegFile.get, E.eval, BinOp.eval, ha2'']
    rw [show (16#64 : Word).toNat % 64 = 16 from rfl, show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero]
    rw [show (12288#64 ||| BitVec.ofNat 64 g <<< 16) ||| 1#64 = (1#64 ||| (BitVec.ofNat 64 3 <<< 12)) ||| BitVec.ofNat 64 g <<< 16 by
      rw [BitVec.or_comm 12288#64, BitVec.or_assoc, show (12288#64 ||| 1#64 : Word) = 1#64 ||| (BitVec.ofNat 64 3 <<< 12) by decide, BitVec.or_comm]]
  have fR : KgPrfRegs t2 := ⟨rfl, rfl, hgp1', rfl, hgp1'⟩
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
    have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 800#64⟩) (ws := kgCfBodySym.res.st.mem) rfl t1' (by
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
    obtain ⟨t5, s5, p5, r5, _, e2_5, m5⟩ := tail_rest1_spec (CodeAt.sub codeAt_KG_coefs 53 1 (by decide +kernel)) decode_jal_x0_m224 (by decide) t4 p4 F (by omega) (by omega) (by omega) e2_4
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
    have hkbs : kgCfBodySym.res.steps = 20 := rfl
    have hnc13 : ncalls ≤ 13 := hnc_bd.2
    clear * - hkbr hkbs hnc13; omega
  refine hR2.conseq hst_tot ?_
  rintro t cs c ⟨c', ⟨h1, h2, h3, h4⟩, -, rfl⟩ -
  refine ⟨h1, h2, h3, ?_⟩
  obtain ⟨hc1, hc2⟩ := h4
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc1 hc2 ⊢
  have hkbc : kgCfBodySym.res.cycles = 20 := rfl
  clear * - hkbr hkbc hc1 hc2; constructor <;> omega

/-! ### 3. Inlined leaf body + `KG_ht_tree` (`l = 3, tree = 0`, PRF-12, tail-calling `KG_ms_search`) -/

def kgLfClob : List Reg := [.x8, .x9, .x21, .x24, .x26, .x27] ++ callerClob
private abbrev KTR (k : Nat) : Word := KG_PC_ht_tree + BitVec.ofNat 64 (4 * k)

shrincs_block kgTrProSym := symRun {} ((CODE_KG_ht_tree.drop 2).take 4) (KTR 2) 15
shrincs_block kgTrChkSym := symRun {} ((CODE_KG_ht_tree.drop 6).take 3) (KTR 6) 15
shrincs_block kgTrCfSym := symRun {} ((CODE_KG_ht_tree.drop 9).take 2) (KTR 9) 15
shrincs_block kgTrS10Sym := symRun {} ((CODE_KG_ht_tree.drop 12).take 1) (KTR 12) 10
shrincs_block kgLfInitSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 13).take 7) (KTR 13) 15
shrincs_block kgLfASym := symRun {} ((CODE_KG_ht_tree.drop 20).take 3) (KTR 20) 10
shrincs_block kgLfBSym := symRun {} ((CODE_KG_ht_tree.drop 24).take 6) (KTR 24) 20
shrincs_block kgLfCSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 31).take 9) (KTR 31) 20
shrincs_block kgLfDSym := symRun {} ((CODE_KG_ht_tree.drop 40).take 1) (KTR 40) 10
shrincs_block kgLfESym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 42).take 8) (KTR 42) 30
shrincs_block kgTrSlotLtSym := symRun {} ((CODE_KG_ht_tree.drop 52).take 3) (KTR 52) 10
shrincs_block kgTrSlotGeSym := symRun {} ((CODE_KG_ht_tree.drop 55).take 1) (KTR 55) 10
shrincs_block kgTrStSym := symRun { noAlias := true } ((CODE_KG_ht_tree.drop 56).take 7) (KTR 56) 20
shrincs_block kgTrTailSym := symRun {} ((CODE_KG_ht_tree.drop 63).take 3) (KTR 63) 15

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
  pc : t.pc = if c < 22 then KTR 20 else KTR 40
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
    (es : List Node) (hes : 19 ≤ c → es = (xs.take 19).map Prod.fst) {r a b : Nat} (hR : kgRate 3 c r a b) :
    SafeSimRun keygenImage t (S2769.Machine.TreeT.oneChainM 3 0 lf cs [] es c) (1440 + r + 42 * a) (fun u y k =>
      KgLeafInv F lf s (c + 1) (xs ++ [y]) u ∧ Cost k (2050 + r + 42 * b) 42) := by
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
  have sA := symRun_safe_sound kgLfASym (CodeAt.sub codeAt_KG_ht_tree 20 3 (by decide +kernel)) t (by rw [I.pc, if_pos hc]) trivial
  set t1 := kgLfASym.res.toState t
  have rA : RegsPreserved [.x10, .x11, .x26] t t1 := SymState.regsPreserved rfl t _
  have mA : ∀ a, t1.getMem a = t.getMem a := SymState.memEq_of_nil rfl t _
  have x10_1 : t1.getReg .x10 = BitVec.ofNat 64 ((lf % 12) * 22 + c + 1) := I.r26
  have x11_1 : t1.getReg .x11 = KG_COEF_A := I.r25
  have x26_1 : t1.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + (c + 1) + 1) := by
    simp only [t1, Result.toState, SymState.toState_getReg, kgLfASym.res, RegFile.get, E.eval, BinOp.eval, I.r26]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]; congr 1
  -- call poly_at at idx 23
  have hcallP : CallAt keygenImage (KTR 23) KG_PC_poly_at := ⟨0xe89ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 23 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t2, sC1, pC1, ra1, rC1, mC1⟩ := call_step_safe hcallP t1 rfl
  have sp2 : (t2.getReg .x2).toNat = F := by rw [rC1 .x2 (by decide), rA .x2 (by decide), I.r2, bv_ofNat_toNat_of_lt (by omega)]
  have hcs2 : CoefAt t2 KG_COEF_A cs := ⟨hcsT.pos, hcsT.len, hcsT.lt, fun j hj => by
    obtain ⟨h0, h1, h2⟩ := hcsT.mem j hj; exact ⟨(mC1 _).trans ((mA _).trans h0), (mC1 _).trans ((mA _).trans h1), (mC1 _).trans ((mA _).trans h2)⟩,
    (mC1 _).trans ((mA _).trans hcsT.last)⟩
  obtain ⟨t3, kp, cycp, hkp, hcycp, sP, vP, pP, rP, mP⟩ := kg_polyAt_spec t2 pC1 ((lf % 12) * 22 + c + 1) cs (by omega) hcs2
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; omega⟩ ((rC1 .x10 (by decide)).trans x10_1) ((rC1 .x11 (by decide)).trans x11_1)
  have p3 : t3.pc = KTR 24 := by rw [pP, ra1]; decide
  have r3 : RegsPreserved (.x8 :: .x9 :: .x26 :: callerClob) t t3 :=
    (rA.trans rC1 (c := .x8 :: .x9 :: .x26 :: callerClob) (by decide) (by decide)).trans rP (fun _ h => h) (by decide)
  have x26_3 : t3.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + (c + 1) + 1) := (rP .x26 (by decide)).trans ((rC1 .x26 (by decide)).trans x26_1)
  have m3 : MemEqOutside [(F - 16, F)] t t3 := fun a ha => by
    rw [mP a (by simp only [List.forall_mem_singleton, stk, sp2] at ha ⊢; exact ha), mC1, mA]
  -- B: 24..29
  have sB := symRun_safe_sound kgLfBSym (CodeAt.sub codeAt_KG_ht_tree 24 6 (by decide +kernel)) t3 p3 trivial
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
  have hcallF : CallAt keygenImage (KTR 30) KG_PC_run_fold := ⟨0x090000ef#32, _, CodeAt.sub codeAt_KG_ht_tree 30 1 (by decide +kernel), rfl, by decide⟩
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
  have hrun : SafeSimRun keygenImage t5 (S2769.Machine.TreeT.runM 3 0 lf c es 0 42 (S2769.startOf cs lf c)) (r + 42 * a) (fun u y k =>
      u.pc = KTR 31 ∧ NodeRegs u .x10 .x11 .x12 y ∧ RegsPreserved callerClob t5 u ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] t5 u ∧ (19 ≤ c → PairBlk u 3 0 es) ∧ Cost k (r + 42 * b) 42) := by
    by_cases h15 : c < 19
    · simp only [S2769.Machine.TreeT.runM, foldA, htL, if_pos h15]
      obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
      · refine (runFoldLow_KG_safe t5 3 0 lf c 0 42 (S2769.startOf cs lf c) pC2 (by decide) h15 (by decide) arg5).conseq (by omega) ?_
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
        unfold kgRate at hR
        unfold foldC
        rw [hFA] at hR ⊢
        rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
        · omega
        · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hC
      refine (runFoldHigh_KG_safe t5 3 0 lf c 0 42 (S2769.startOf cs lf c) es pC2 (by decide) (by rw [hFA]; omega) (by show c < 22; omega) (by show 0 + 42 ≤ htW 3 - 1; decide) helen arg5 hFP).conseq (by omega) ?_
      rintro u y k ⟨hnd, hpb, ⟨hu1, hu2, hu3⟩, hkc⟩ _
      exact ⟨by rw [hu1, ra2]; decide, hnd, fun r hr => hu2 r (by revert hr; cases r <;> decide), hu3, fun _ => hpb, cost_mono hkc (by omega) (by omega)⟩
  rw [oneChainM_nil]
  refine SafeSimRun.steps_then sPre ((hrun.map (fun x => (x, x))).then_steps_var (M := 9)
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
    have sC := symRun_safe_sound kgLfCSym (CodeAt.sub codeAt_KG_ht_tree 31 9 (by decide +kernel)) t6 p6 (by
      simp only [Result.obligsSafe, kgLfCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, r3_6, r27_6, haddr, haddr0, haddr8]
      constructor <;> (apply safeAccessValid_of_nat; (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (left; rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)))
    set t7 := kgLfCSym.res.toState t6 with ht7
    have rC : RegsPreserved [.x5, .x6, .x24, .x27] t6 t7 := SymState.regsPreserved rfl t6 _
    have p7 : t7.pc = if c + 1 < 22 then KTR 20 else KTR 40 := by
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
shrincs_block kgDblPreSym := symRun { noAlias := true } (CODE_KG_dbl.take 19) KG_PC_dbl 25
shrincs_block kgDblSavSym := symRun {} ((CODE_KG_dbl.drop 20).take 1) (KG_PC_dbl + 80#64) 4
shrincs_block kgDblShfSym := symRun {} ((CODE_KG_dbl.drop 22).take 5) (KG_PC_dbl + 88#64) 8

private theorem kg_dbl_safe {s : MachineState} {lf : Nat} {ans : BitVec 256} (hlf : lf < 412)
    (hpc : s.pc = KG_PC_dbl) (hra : s.getReg .x1 &&& ~~~1#64 = KTR 52) (hgp : s.getReg .x3 = 0x1000#64)
    (h10 : s.getReg .x10 = 0x1730#64) (h23 : s.getReg .x23 = BitVec.ofNat 64 lf)
    (hwo : s.getMem 0x1040#64 = ans.extractLsb' 0 64 ∧ s.getMem 0x1048#64 = ans.extractLsb' 64 64 ∧
      s.getMem 0x1050#64 = ans.extractLsb' 128 64 ∧ s.getMem 0x1058#64 = ans.extractLsb' 192 64) :
    SafeSimRun keygenImage s (ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM 3 0 lf ans) 50 (fun t nd c =>
      t.pc = KTR 52 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf 3 nd ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s t ∧
      MemEqOutside [(0x1040, 0x1060), (0x1730, 0x1770)] s t ∧ Cost c 50 1) := by
  have sPre := symRun_safe_sound kgDblPreSym (CodeAt.sub codeAt_KG_dbl 0 19 (by decide +kernel)) s hpc (by
    simp only [Result.obligsSafe, kgDblPreSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp, h10]; decide)
  set t1 := kgDblPreSym.res.toState s with ht1
  have rPre : RegsPreserved [.x5, .x6, .x7, .x11, .x12] s t1 := SymState.regsPreserved rfl s _
  have mPre : MemEqOutside [(0x1730, 0x1770)] s t1 := by
    refine SymState.memEqOutside s _ fun kv hkv a ha => ?_
    simp only [List.forall_mem_singleton] at ha
    simp only [kgDblPreSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, h10] <;> rintro rfl <;> revert ha <;> decide
  have hf : fetch keygenImage t1 = some (.base .ECALL) :=
    (CodeAt.fetch_at codeAt_KG_dbl 19 0x00000073#32 rfl t1 rfl).trans decode_ecall
  have x5_1 : t1.getReg .x5 = 0#64 := rfl
  have x10_1 : t1.getReg .x10 = 0x1730#64 := (rPre .x10 (by decide)).trans h10
  have x11_1 : t1.getReg .x11 = 64#64 := rfl
  have x12_1 : t1.getReg .x12 = ADDR_HOUT := by
    simp only [ht1, Result.toState, SymState.toState_getReg, kgDblPreSym.res, RegFile.get, E.eval, BinOp.eval, hgp]; decide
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
    · have hm1 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 8#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10] at hm1 ⊢; exact hm1
    · have hm2 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 16#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, hgp] at hm2 ⊢; exact hm2.trans hwo.1
    · have hm3 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 24#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, hgp] at hm3 ⊢; exact hm3.trans hwo.2.1
    · have hm4 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 32#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, hgp] at hm4 ⊢; exact hm4.trans hwo.2.2.1
    · have hm5 := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x10), 40#64⟩) (ws := kgDblPreSym.res.st.mem) rfl s (by simp)
      rw [ht1, Result.toState, SymState.toState_getMem]; simp only [Addr.eval, E.eval, h10, hgp] at hm5 ⊢; exact hm5.trans hwo.2.2.2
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
      t.pc = KTR 52 ∧ NodeRegs t .x10 .x11 .x12 nd ∧ InLeaf 3 nd ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28] s t ∧
      MemEqOutside [(0x1040, 0x1060), (0x1730, 0x1770)] s t ∧ Cost c 50 1) (by
    rintro u nd c ⟨a2, ⟨c', ⟨rfl, rfl⟩, -, rfl⟩, rfl⟩ -
    have hwo2 := writeHash_getMem_words t1 a2; rw [x12_1] at hwo2
    have mWH : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 a2) := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      apply writeHash_getMem_ne <;> rw [x12_1] <;> rintro rfl <;> revert ha <;> decide
    have sSav := symRun_safe_sound kgDblSavSym (CodeAt.sub codeAt_KG_dbl 20 1 (by decide +kernel)) (writeHash t1 a2) (by rw [writeHash_pc, ht1, Result.toState_pc]; simp only [kgDblPreSym.res, E.eval]; decide) trivial
    set t2 := kgDblSavSym.res.toState (writeHash t1 a2)
    have rSav : RegsPreserved [.x28] (writeHash t1 a2) t2 := SymState.regsPreserved rfl _ _
    have mSav : ∀ a, t2.getMem a = (writeHash t1 a2).getMem a := SymState.memEq_of_nil rfl _ _
    have x28_2 : t2.getReg .x28 = s.getReg .x1 := by
      change (writeHash t1 a2).getReg .x1 = s.getReg .x1
      rw [writeHash_getReg, rPre .x1 (by decide)]
    have hcallH : CallAt keygenImage (KG_PC_dbl + 84#64) KG_PC_hout_nodem :=
      ⟨0x1b9000ef#32, _, CodeAt.sub codeAt_KG_dbl 21 1 (by decide +kernel), rfl, by decide⟩
    obtain ⟨t3, sCH, pCH, raH, rCH, mCH⟩ := call_step_safe hcallH t2 rfl
    obtain ⟨t4, sHN, pHN, v0, v1, v2, rHN, mHN⟩ := houtNodeM_spec_safe codeAt_KG_hout_nodem t3 pCH a2
      ((mCH _).trans ((mSav _).trans hwo2.1)) ((mCH _).trans ((mSav _).trans hwo2.2.1)) ((mCH _).trans ((mSav _).trans hwo2.2.2.1))
    have sShf := symRun_safe_sound kgDblShfSym (CodeAt.sub codeAt_KG_dbl 22 5 (by decide +kernel)) t4 (by rw [pHN, raH]; decide) trivial
    set t5 := kgDblShfSym.res.toState t4
    have rShf : RegsPreserved [.x6, .x11] t4 t5 := SymState.regsPreserved rfl t4 _
    have mShf : ∀ a, t5.getMem a = t4.getMem a := SymState.memEq_of_nil rfl t4 _
    have hfRet : fetch keygenImage t5 = some (.base (.JALR .x0 .x28 0#12)) := by
      rw [CodeAt.fetch_at codeAt_KG_dbl 27 0x000e0067#32 rfl t5 rfl]; rfl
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
      by show t5.getReg .x28 &&& ~~~1#64 = KTR 52; rw [x28_5]; exact hra,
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
    (hpc : s.pc = KTR 13) (hcs : CoefAt s KG_COEF_A cs) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hgp : s.getReg .x3 = 0x1000#64) (h23 : s.getReg .x23 = BitVec.ofNat 64 lf)
    (h25 : s.getReg .x25 = KG_COEF_A) (h26 : s.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + 1)) :
    SafeSimRun keygenImage s (htLeafM 3 0 lf cs []) 52800 (fun t r c =>
      t.pc = KTR 52 ∧ RegsPreserved kgLfClob s t ∧ t.getReg .x26 = BitVec.ofNat 64 ((lf % 12) * 22 + 23) ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (F - 16, F)] s t ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf 3 r.1 ∧ Cost c 68100 (22 * 42 + 2)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have sInit := symRun_safe_sound kgLfInitSym (CodeAt.sub codeAt_KG_ht_tree 13 7 (by decide +kernel)) s hpc (by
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
  have loop1 := seqM_run_safe (image := keygenImage) (f := f1) (I := KgLeafInv F lf s) (n := 19) (m := 1440 + 33 + 42 * 19) (K := 2050 + 33 + 42 * 21) (B := 42)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) 19 0 [] t4 (by omega) I0
  have e : htLeafM 3 0 lf cs [] = seqM f1 19 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 19 >>= fun ys =>
      hQuery (wireFoldLeaf 3 0 lf (ys.map Prod.fst)) >>= fun ans =>
      ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM 3 0 lf ans >>= fun nd =>
      pure (nd, (xs ++ ys).map Prod.snd) := by
    unfold htLeafM; simp only [foldA, htL, htW, List.getD_nil, Nat.sub_zero]; rfl
  rw [e]
  refine SafeSimRun.steps_run (m := 19 * (1440 + 33 + 42 * 19) + ((1440 + 221 + 42 * 23 + 2 * (1440 + 45 + 42 * 23)) + 100)) sInit ?_ (by simp only [kgLfInitSym.res]; decide)
  refine SafeSimRun.bind_flat loop1 ?_
  rintro t5 ws c1 ⟨I1, hc1⟩ _
  rw [List.nil_append] at I1
  have hes : (ws.map Prod.fst).take 19 = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
  have step2 : ∀ {r a b : Nat} i xs t, i < 22 → KgLeafInv F lf s i xs t ∧ 19 ≤ i ∧ (xs.map Prod.fst).take 19 = ws.map Prod.fst → kgRate 3 i r a b →
      SafeSimRun keygenImage t (f2 (ws.map Prod.fst) i) (1440 + r + 42 * a) (fun u y c =>
        (KgLeafInv F lf s (i + 1) (xs ++ [y]) u ∧ 19 ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take 19 = ws.map Prod.fst) ∧ Cost c (2050 + r + 42 * b) 42) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
    rw [e2 _ i h1]
    refine (step i xs t hi I _ (fun _ => h2.symm.trans (List.map_take ..).symm) hR).conseq le_rfl ?_
    rintro u y c ⟨J, hc⟩ _
    exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
  have loop2 := seqM_run_first_safe (image := keygenImage) (f := f2 (ws.map Prod.fst)) (n := 22)
    (I := fun i xs t => 19 < i ∧ KgLeafInv F lf s i xs t ∧ 19 ≤ i ∧ (xs.map Prod.fst).take 19 = ws.map Prod.fst)
    (m := 1440 + 45 + 42 * 23) (K := 2050 + 45 + 42 * 25) (B := 42) (m0 := 1440 + 221 + 42 * 23) (K0 := 2050 + 221 + 42 * 25)
    (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨by simp only [foldA, htL]; omega, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 2 19 ws t5 (by decide)
    ((step2 19 ws t5 (by decide) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
  refine SafeSimRun.bind_flat loop2 ?_
  rintro t6 ys c2 ⟨⟨-, I2, -, -⟩, hc2⟩ _
  -- tail: 40..51 -> KTR 52
  have sD := symRun_safe_sound kgLfDSym (CodeAt.sub codeAt_KG_ht_tree 40 1 (by decide +kernel)) t6 (by rw [I2.pc]; decide) trivial
  set t7 := kgLfDSym.res.toState t6
  have rD : RegsPreserved [.x10] t6 t7 := SymState.regsPreserved rfl t6 _
  have mD : ∀ a, t7.getMem a = t6.getMem a := SymState.memEq_of_nil rfl t6 _
  have hcallB : CallAt keygenImage (KTR 41) KG_PC_fold_buf := ⟨0x815ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 41 1 (by decide +kernel), rfl, by decide⟩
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
  have sE := symRun_safe_sound kgLfESym (CodeAt.sub codeAt_KG_ht_tree 42 8 (by decide +kernel)) t9 (by rw [pFB, raB]; decide) (by
    simp only [Result.obligsSafe, kgLfESym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x10_9']; decide)
  set t10 := kgLfESym.res.toState t9 with ht10
  have rE : RegsPreserved [.x5, .x6, .x7, .x11, .x12] t9 t10 := SymState.regsPreserved rfl t9 _
  have hf : fetch keygenImage t10 = some (.base .ECALL) := (CodeAt.fetch_at codeAt_KG_ht_tree 50 0x00000073#32 rfl t10 rfl).trans decode_ecall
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
  have hcallH : CallAt keygenImage (KTR 51) KG_PC_dbl := ⟨0xa78ff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 51 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨t11, sCH, pCH, raH, rCH, mCH⟩ := call_step_safe hcallH (writeHash t10 ans) (by rw [writeHash_pc]; exact show KTR 50 + 4#64 = KTR 51 by decide)
  have x3_11 : t11.getReg .x3 = 0x1000#64 := (rCH .x3 (by decide)).trans ((writeHash_getReg t10 ans .x3).trans ((rE .x3 (by decide)).trans x3_9))
  have x10_11 : t11.getReg .x10 = 0x1730#64 := (rCH .x10 (by decide)).trans ((writeHash_getReg t10 ans .x10).trans x10_10)
  have x23_11 : t11.getReg .x23 = BitVec.ofNat 64 lf := (rCH .x23 (by decide)).trans ((writeHash_getReg t10 ans .x23).trans ((rE .x23 (by decide)).trans ((r9 .x23 (by decide)).trans I2.r23)))
  have hDbl := SafeSimRun.steps_then sCH (kg_dbl_safe hlf pCH (raH.trans (by decide)) x3_11 x10_11 x23_11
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
    (hpc : t.pc = KTR 13) (h26 : t.getReg .x26 = BitVec.ofNat 64 ((i % 12) * 22 + 1)) (hco : CoefAt t KG_COEF_A co) :
    SafeSimRun keygenImage t (htLeafM 3 0 i co []) 52820 (fun u a c =>
      u.pc = (if i + 1 < 412 then KTR 6 else KTR 63) ∧ u.getReg .x26 = BitVec.ofNat 64 ((i % 12) * 22 + 23) ∧
      KgTreeInv F s (i + 1) (xs ++ [a]) u ∧ CoefAt u KG_COEF_A co ∧ Cost c 68120 (22 * 42 + 2)) := by
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have runL := kg_htLeaf_inlined t F i co hi hF8 (by omega) hFhi hpc hco I.r2 I.r3 I.r23 I.r25 h26
  refine runL.then_steps_var (M := 16) (by
    rintro t2 a c ⟨p2, rL, r26_2, mL, vL, ltL, hcL⟩ -
    have r22_2 : t2.getReg .x22 = ADDR_L3_HEAP := (rL .x22 (by decide)).trans I.r22
    have r23_2 : t2.getReg .x23 = BitVec.ofNat 64 i := (rL .x23 (by decide)).trans I.r23
    have r25_2 : t2.getReg .x25 = KG_COEF_A := (rL .x25 (by decide)).trans I.r25
    -- Slot computation: 52..54 (+ 55 if 312 ≤ i) -> KTR 56 with x5 = leafSlot 3 i
    have sLt := symRun_safe_sound kgTrSlotLtSym (CodeAt.sub codeAt_KG_ht_tree 52 3 (by decide +kernel)) t2 p2 trivial
    set t3 := kgTrSlotLtSym.res.toState t2 with ht3
    have rLt : RegsPreserved [.x5, .x6] t2 t3 := SymState.regsPreserved rfl t2 _
    have mLt : ∀ b, t3.getMem b = t2.getMem b := SymState.memEq_of_nil rfl t2 _
    have hslot_formula := leafSlot3_eq i hi
    obtain ⟨t4, ks, hks, sSlot, p4, x5_4, rSlot, mSlot⟩ :
        ∃ t4 ks, ks ≤ 4 ∧ SafeSteps keygenImage t2 ks ks t4 ∧ t4.pc = KTR 56 ∧
          t4.getReg .x5 = BitVec.ofNat 64 (S2769.Machine.TreeT.leafSlot 3 i) ∧ RegsPreserved [.x5, .x6] t2 t4 ∧ ∀ b, t4.getMem b = t2.getMem b := by
      by_cases h312 : i < 312
      · refine ⟨t3, 3, by decide, sLt, ?_, ?_, rLt, mLt⟩
        · simp only [ht3, Result.toState, SymState.toState_pc, kgTrSlotLtSym.res, E.eval, BinOp.eval, CmpOp.eval, r23_2]
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (312#64 : Word).toNat = 312 from rfl, if_pos (decide_eq_true h312)]; decide
        · simp only [ht3, Result.toState, SymState.toState_getReg, kgTrSlotLtSym.res, RegFile.get, E.eval, BinOp.eval, r23_2]
          rw [hslot_formula, if_pos h312, show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_ofNat_add]
      · have p3 : t3.pc = KTR 55 := by
          simp only [ht3, Result.toState, SymState.toState_pc, kgTrSlotLtSym.res, E.eval, BinOp.eval, CmpOp.eval, r23_2]
          rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (312#64 : Word).toNat = 312 from rfl, if_neg (by rw [decide_eq_true_eq]; exact h312)]; decide
        have sGe := symRun_safe_sound kgTrSlotGeSym (CodeAt.sub codeAt_KG_ht_tree 55 1 (by decide +kernel)) t3 p3 trivial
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
    have sSt := symRun_safe_sound kgTrStSym (CodeAt.sub codeAt_KG_ht_tree 56 7 (by decide +kernel)) t4 p4 (by
      simp only [Result.obligsSafe, kgTrStSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, r22_4, x5_4, hslot_eq]
      constructor <;> (apply safeAccessValid_of_nat; ((try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega); ((try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega); (left; unfold VM_LO; (try rw [add_nat (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]); rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
    set t6 := kgTrStSym.res.toState t4 with ht6
    have rSt : RegsPreserved [.x5, .x23] t4 t6 := SymState.regsPreserved rfl t4 _
    have p6 : t6.pc = if i + 1 < 412 then KTR 6 else KTR 63 := by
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
    SafeSimRun keygenImage t (S2769.Scheme.coefsM seed 3 0 g >>= fun co => seqM (fun j => htLeafM 3 0 (12 * g + j) co []) (S2769.grpLeaves 3 g) 0) 780000 (fun u ys c =>
      u.pc = (if grpEnd (g + 1) < 412 then KTR 6 else KTR 63) ∧ KgTreeInv F s (grpEnd (g + 1)) (xs ++ ys) u ∧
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
  have sCf := symRun_safe_sound kgTrCfSym (CodeAt.sub codeAt_KG_ht_tree 9 2 (by decide +kernel)) t1 p1 trivial
  set t2 := kgTrCfSym.res.toState t1
  have r2 : RegsPreserved [.x12, .x14] t1 t2 := SymState.regsPreserved rfl t1 _
  have m2 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil rfl t1 _
  have hcallC : CallAt keygenImage (KTR 11) KG_PC_coefs := ⟨0xefdff0ef#32, _, CodeAt.sub codeAt_KG_ht_tree 11 1 (by decide +kernel), rfl, by decide⟩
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
  have x14_3 : t3.getReg .x14 = KG_COEF_A := (rCC .x14 (by decide)).trans ((r1 .x25 (by decide)).trans I.r25)
  have runC := kg_coefs_spec t3 pCC seed g hg ⟨by rw [sp3]; exact hF8, by rw [sp3]; omega, by rw [sp3]; omega⟩
    ((rCC .x3 (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 .x3 (by decide)).trans I.r3))) hseed3 x12_3 x14_3
  refine SafeSimRun.steps_run (m := 143500 + (1 + m * 52823)) ((sChk0.trans sCf).trans sCC) (SafeSimRun.bind_flat (m₂ := 1 + m * 52823) runC ?_) (by simp only [kgTrChkSym.res, kgTrCfSym.res]; omega)
  rintro t4 co c1 ⟨⟨pC, rC, mC⟩, hco, -, hc1⟩ _
  have p4 : t4.pc = KTR 12 := by rw [pC, raC]; decide
  have sS10 := symRun_safe_sound kgTrS10Sym (CodeAt.sub codeAt_KG_ht_tree 12 1 (by decide +kernel)) t4 p4 trivial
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
  have loopM := seqM_run_safe (image := keygenImage) (f := fun j => htLeafM 3 0 (12 * g + j) co []) (n := m) (m := 52823) (K := 68126) (B := 22 * 42 + 2)
    (I := fun j ys u => (if j < m then u.pc = KTR 13 ∧ u.getReg .x26 = BitVec.ofNat 64 (j * 22 + 1) else u.pc = if 12 * g + j < 412 then KTR 6 else KTR 63) ∧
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
        have pw : w.pc = KTR 13 := by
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
  refine SafeSimRun.steps_run (m := m * 52823) sS10 (loopM.conseq (by omega) ?_) (by simp only [kgTrS10Sym.res]; omega)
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
    (I := fun g xss t => t.pc = (if grpEnd g < 412 then KTR 6 else KTR 63) ∧ KgTreeInv F s (grpEnd g) xss.flatten t) (n := 35) (m := 780000) (K := 1098550) (B := 12 * (22 * 42 + 2 + dblN 3) + 13)
    (fun g xss t hg ⟨pg, Ig⟩ => by
      have hge : grpEnd g = 12 * g := by unfold grpEnd; omega
      rw [hge] at pg Ig
      exact (kg_group_step F s seed (by omega) (by omega) (by omega) hseed g xss.flatten t hg (by rw [pg, if_pos (by omega)]) Ig).conseq le_rfl (by
        rintro u ys c ⟨pu, Iu, hc⟩ _; rw [List.flatten_append, List.flatten_singleton]; exact ⟨⟨pu, Iu⟩, hc⟩)) 35 0 [] t2 (by decide) ⟨rfl, I0⟩
  obtain ⟨H3, hH3⟩ : ∃ H3, H3 = (htShape 3).hard := ⟨_, rfl⟩
  unfold htTreeS
  rw [hLeaves]
  refine SafeSimRun.steps_run (m := 35 * 780000 + (3 + (msCyc 3 + H3))) (s1.trans s2) ?_ (by
    unfold trCyc trBl; rw [← hH3, hng3, hl3, hw3]; simp only [kgTrProSym.res]; omega)
  refine SafeSimRun.bind_flat (loopG.map List.flatten) ?_
  rintro t3 xs c2 ⟨xss, ⟨⟨p3, I3⟩, hc2⟩, hxs⟩ _
  rw [List.nil_append, ← hxs] at I3
  -- Tail: 63..65 -> tail-jumps to KG_PC_ms_search!
  have sTail := symRun_safe_sound kgTrTailSym (CodeAt.sub codeAt_KG_ht_tree 63 3 (by decide +kernel)) t3 (by rw [p3]; decide) (by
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
    (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 108)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligsSafe s)
    (hcs : symRunConstSafe cfg ((CODE_kg_start.drop k).take len) (PK k) fuel SymState.init = true := by decide) :
    SafeSteps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_safe_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho hcs

shrincs_block k2 := symRun {} ((CODE_kg_start.drop 2).take 7) (PK 2) 20
shrincs_block k9 := symRun {} ((CODE_kg_start.drop 9).take 5) (PK 9) 20
shrincs_block k14 := symRun {} ((CODE_kg_start.drop 14).take 4) (PK 14) 20
shrincs_block k101 := symRun { noAlias := true } ((CODE_kg_start.drop 101).take 6) (PK 101) 20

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

theorem finish_safe (s : MachineState) (pk : PublicKey) (hp : s.pc = PK 101)
    (hgp : s.getReg .x3 = 0x1000#64) (hk : PackedAt s pk) :
    ∃ t, SafeSteps keygenImage s 6 6 t ∧ fetch keygenImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk := by
  have st := blk_safe k101 (by decide) s hp (by
    simp only [Result.obligsSafe, k101.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide)
  refine ⟨k101.res.toState s, st,
    (CodeAt.fetch_at codeAt_KG_kg_start 107 0x00000073#32 rfl _ rfl).trans decode_ecall,
    rfl, rfl, read_pk _ _ ?_ ?_⟩
  · simp only [Result.toState, SymState.toState_getMem, k101.res, memEval, Addr.eval, E.eval, hgp]
    exact hk.1
  · simp only [Result.toState, SymState.toState_getMem, k101.res, memEval, Addr.eval, E.eval, hgp]
    exact hk.2

/-- Steps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2100

/-- **The whole native keygen program (VM-safe)**: `kg_rodec` → `KG_ht_tree` → root merge → `CODE_pk_chain` → halt. -/
theorem all_run_safe (sk : SecretKey) :
    SafeSimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2300) (trBl 3 + 3)) := by
  obtain ⟨u, hs0, h1, h2, hgp, h3, h4, h5⟩ := keygen_start sk
  have hcallT : CallAt keygenImage (PK 1) KG_PC_ht_tree :=
    ⟨0x6a9000ef#32, _, CodeAt.sub codeAt_KG_kg_start 1 1 (by decide +kernel), rfl, by decide⟩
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
  have hcallM : CallAt keygenImage (PK 18) KG_PC_hash_merge_m :=
    ⟨0x3e9000ef#32, _, CodeAt.sub codeAt_KG_kg_start 18 1 (by decide +kernel), rfl, by decide⟩
  obtain ⟨v1, sCM, pCM, raM, rCM, _⟩ := call_step_safe hcallM v rfl
  have rv1 : RegsPreserved [.x1, .x10, .x11] t' v1 := rv.trans rCM (by decide) (by decide)
  have hM := hashMergeN_input_safe codeAt_KG_hash_merge_m v1 pCM KIND_H_HT 3 0 0 8 0 p.1 p.2
    (by rw [rCM .x10 (by decide)]; exact show ((0x40002000#64 + (-1792#64)) <<< 1 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide)
    (by rw [rCM .x11 (by decide)]; rfl)
    ((rv1 .x12 (by decide)).trans a2) ((rv1 .x13 (by decide)).trans a3) ((rv1 .x14 (by decide)).trans a4)
    ((rv1 .x15 (by decide)).trans a5) ((rv1 .x16 (by decide)).trans a6) ((rv1 .x17 (by decide)).trans a7)
  refine SafeSimRun.steps_run (m := 120) ((st.trans hs14).trans sCM)
    (SafeSimRun.bind_flat hM (m₂ := 100) (ideal₂ := fun a0 => do
      let a1 ← hQuery (wireHRep 3 0 0 8 0 a0)
      let a2 ← hQuery (wireHRep 3 0 0 8 1 a1)
      pure (pkRootOf p a2)) ?_) (by simp only [k14.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, w4, w5, rw_clob, _, wh, rfl⟩ _
  have pw : w.pc = PC_kg_root := by rw [w1, raM]; decide
  have wgp : w.getReg .x3 = 0x1000#64 := (rw_clob .x3 (by decide)).trans ((rv1 .x3 (by decide)).trans gp')
  have ho : HoutAt w ans := fun i hi => by interval_cases i; exacts [w2, w3, w4, w5]
  have hr := Pk.run_safe codeAt_kg_root w p ans pw wh hh1 hh2 ho
  refine (SafeSimRun.then_steps_var (M := 6) hr ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro y pk c2 ⟨py, _, hy, fy, cy⟩ _
  have py101 : y.pc = PK 101 := py.trans (by decide)
  have ygp : y.getReg .x3 = 0x1000#64 := (fy.1 .x3 (by decide)).trans wgp
  obtain ⟨z, stz, hz⟩ := finish_safe y pk py101 ygp hy
  refine ⟨6, 6, z, le_rfl, stz, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2, ?_⟩
  simp only [Cost, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, k14.res] at hc cy ⊢
  omega

end KeygenTopP
end ShrincsGolfCandidate.S2769.Machine
end E1KeygenTop
