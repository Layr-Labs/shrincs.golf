-- Modified from Yukon 6d5b009a (jackylee0424). Recomputed keygen startup and the final partial word.
import ShrincsGolfCandidate.Match.Machine.BootTrace
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd00

/-- The table loaded at `KG_SP69`: the layer-3 metadata row, then the top search table. -/
theorem kro_row : ∀ i < 16, kroWords.getD i 0 = roWords.getD (48 + i) 0 := by decide +kernel
theorem kro_tab : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel

private theorem kg_stream_len : kgData.length = 252 := by decide +kernel
private theorem kg_stream_words : ∀ i < 32, bytesToWordLE ((kgData.drop (8*i)).take 8) = kgStream.getD i 0 := by decide +kernel

namespace BootTrace
set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

def records (off : Nat) : List Word → SymMem
 | [] => []
 | v :: vs => entry (BitVec.ofNat 64 off) v :: records (off+8) vs

def kseed : SymState :=
  ⟨RegFile.init.set .x2 (.c 0xffff00#64), records 0xffff00 kgStream, []⟩

shrincs_block ktrace := walk CODE_kg_rodec 0x1be4#64 510 0 kseed


private theorem records_eq (s : MachineState) (off : Nat) (ws : List Word) (h : DataAt s off ws ws.length) :
    memEval s (records off ws) = s.getMem := by
  induction ws generalizing off with
  | nil => rfl
  | cons x xs ih =>
    have hh : DataAt s (off + 8) xs xs.length := by
      intro i hi
      have a := h (i+1) (by simp; omega)
      rw [List.getD_cons_succ, show off + 8*(i+1) = off+8+8*i by omega] at a
      exact a
    have a := h 0 (by simp)
    rw [Nat.mul_zero,Nat.add_zero] at a
    funext addr
    change (if addr = BitVec.ofNat 64 off then x else memEval s (records (off+8) xs) addr) = _
    rw [ih _ hh]
    split
    · subst addr; exact a.symm
    · rfl

private theorem entry_eq (s : MachineState) (p : s.pc = 0x1be4#64) (r : s.getReg .x2 = 0xffff00#64)
    (data : DataAt s 0xffff00 kgStream 32) : kseed.toState s 0x1be4#64 = s := by
  apply MachineState.ext' <;> try rfl
  · funext k; cases k <;> first | rfl | exact r.symm
  · exact records_eq s 0xffff00 kgStream data
  · exact p.symm

private theorem memory : ktrace.res.st.mem = outputs 0xfffd00 kroWords := by shrincs_kernel_rfl
private theorem rangeK : fixedRange 0xfffd00 0x1000000 (outputs 0xfffd00 kroWords) = true := by decide +kernel
private theorem matchK : ∀ i < 96, readOut (outputs 0xfffd00 kroWords) (BitVec.ofNat 64 (0xfffd00 + 8*i)) = some (kroWords.getD i 0) := by decide +kernel

theorem key_unpack (s : MachineState) (p : s.pc = 0x1be4#64) (r : s.getReg .x2 = 0xffff00#64)
    (data : DataAt s 0xffff00 kgStream 32) :
    ∃ t, Steps keygenImage s 2036 2036 t ∧ t.pc = 0x1004#64 ∧ t.getReg .x2 = 0xfffd00#64 ∧
      t.getReg .x15 = 0xfffd00#64 ∧ Frames s t 0xfffd00 0x1000000 ∧ DataAt t 0xfffd00 kroWords 96 := by
  have steps := walk_sound codeAt_KG_kg_rodec s _ _ _ _ ktrace
  have e : kseed.toState s (stepPC KG_PC_kg_rodec 0) = s := entry_eq s p r data
  rw [e] at steps
  refine ⟨_, steps, rfl, rfl, rfl, ?_, ?_⟩
  · intro a h
    change memEval s ktrace.res.st.mem a = _
    rw [memory, ← List.append_nil (outputs _ _), outside rangeK s [] a h]
    rfl
  · intro i hi
    change memEval s ktrace.res.st.mem _ = _
    rw [memory, ← List.append_nil (outputs _ _)]
    exact inside s [] _ _ (matchK i hi)
end BootTrace

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt 0xffff00 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffff00) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = BitVec.ofNat 64 0xffff00 ∧ SkSeedInMem s (skSeedOf sk) ∧ BootTrace.DataAt s 0xffff00 kgStream 32 := by
  rw [keygen_fold]
  set d := RodInit.dataSt 0xffff00 kgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xffff00)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hne : ∀ a : Word, 32 ≤ a.toNat → (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a = d.getMem a := fun a h =>
    RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr h)
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, fun i hi => ?_⟩
  rw [m, hne _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  exact (RodInit.load_word kgData i 0xffff00 initialMachine (by rw [kg_stream_len]; decide)
    (by rw [kg_stream_len]; omega)).trans (kg_stream_words i hi)

shrincs_block kgStart0 := symRun {} (CODE_kg_start.take 1) 0x1000#64 4

/-- Expand the keygen metadata and top search table in place, then enter the tree routine. -/
theorem keygen_start (sk : SecretKey) : ∃ u, Steps keygenImage (initialState submission69 .keygen sk) 2037 2037 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem u (skSeedOf sk) ∧ MetaAt u (BitVec.ofNat 64 KG_SP69) 3 ∧
      MsTabAt u (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  obtain ⟨h1, h2, h3, h4⟩ := keygen_init sk
  have hst := symRun_sound kgStart0 (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) (initialState submission69 .keygen sk) h1 trivial
  obtain ⟨t, st, tp, t2, t15, fm, hro⟩ := BootTrace.key_unpack (kgStart0.res.toState (initialState submission69 .keygen sk)) rfl h2 h4
  refine ⟨_, hst.trans st, tp, t2, t15, ⟨(fm _ (by decide)).trans h3.1, (fm _ (by decide)).trans h3.2⟩, ?_, ?_⟩
  · intro i hi
    rw [bv_ofNat_add]
    exact (hro i (by omega)).trans (kro_row i hi)
  · intro i hi
    change i < 80 at hi
    rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = KG_SP69 + 8 * (16 + i) by unfold KG_SP69; omega]
    exact (hro (16+i) (by omega)).trans (kro_tab i hi)
end ShrincsGolfCandidate.S2769.Machine
