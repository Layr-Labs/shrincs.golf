import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.S2795.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-! Generate the top search table (PR 898's rows) from eight packed capacity and column pairs.
The two header constants and seven nontrivial fields of each of rows 1..8 are computed in
the guest. The finish block stores row 9, corrects the boundary words of rows 1, 7 and 8
and overwrites the packed input. All loads and stores have constant addresses on the
concrete boot trace. (Split out of `RodInit.lean` so that it does not depend on `IfaceSign`.) -/

namespace ShrincsGolfCandidate.S2769.Machine.KgDec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000


set_option maxHeartbeats 3000000

theorem kg_len : kgData.length = 16 := by decide +kernel

def startMem : MachineState := initialMachine.writeBytesAsWords 0xfffff0#64 kgData

def TableRegion (s : MachineState) : Prop :=
  ∀ k < 80, let a := BitVec.ofNat 64 (0xfffd80 + 8 * k)
            s.getMem a = startMem.getMem a

def seed : SymState :=
  ⟨RegFile.init.set .x2 (.c 0xfffff0#64),
    [(⟨none, 0xfffff0#64⟩, .c 0x1a08444abbab8b96#64),
     (⟨none, 0xfffff8#64⟩, .c 0x01830e470f0713c8#64)], []⟩

theorem seed_eq (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hsp : s.getReg .x2 = 0xfffff0#64) (h : TableRegion s) :
    seed.toState s 0x1000#64 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hsp.symm
  · funext a
    change memEval s seed.mem a = s.getMem a
    change (if a = 0xfffff0#64 then 0x1a08444abbab8b96#64 else
      if a = 0xfffff8#64 then 0x01830e470f0713c8#64 else s.getMem a) = _
    split
    · subst a; exact (show 0x1a08444abbab8b96#64 = startMem.getMem 0xfffff0#64 by decide +kernel).trans (h 78 (by decide)).symm
    · split
      · subst a; exact (show 0x01830e470f0713c8#64 = startMem.getMem 0xfffff8#64 by decide +kernel).trans (h 79 (by decide)).symm
      · rfl
  · exact hpc.symm

set_option shrincs.compileBlock true

shrincs_block enter := symRunAux {} ((CODE_kg_start.drop 0).take 1) KG_PC_kg_start 40 seed
shrincs_block initRows := symRunAux {} ((CODE_kg_rodec.drop 0).take 18) KG_PC_kg_rodec 40 enter.res.st
shrincs_block row1 := symRunAux {} ((CODE_kg_rows.drop 0).take 34) KG_PC_kg_rows 40 initRows.res.st
shrincs_block row2 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row1.res.st
shrincs_block row3 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row2.res.st
shrincs_block row4 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row3.res.st
shrincs_block row5 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row4.res.st
shrincs_block row6 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row5.res.st
shrincs_block row7 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row6.res.st
shrincs_block row8 := symRunAux {} ((CODE_kg_rows.drop 1).take 33) (KG_PC_kg_rows + 4#64) 40 row7.res.st
shrincs_block finish := symRunAux {} ((CODE_kg_rows.drop 34).take 26) (KG_PC_kg_rows + 136#64) 40 row8.res.st

private theorem checked (s : MachineState) {code : List (BitVec 32)} {pc : Word}
    {fuel : Nat} {σ : SymState} {r : Result}
    (hr : symRunAux {} code pc fuel σ = some r) (hc : CodeAt keygenImage pc code)
    (hs : symRunConstSafe {} code pc fuel σ = true) (ho : r.st.obl = []) :
    SafeSteps keygenImage (σ.toState s pc) r.steps r.cycles (r.toState s) :=
  (symRunAux_safe_sound {} keygenImage s code pc fuel σ r hr hs hc (by simp [ho])).1

private def fixed (ws : SymMem) : Bool :=
  ws.all fun p => match p with
    | (⟨none, a⟩, .c _) => decide (0xfffd80 ≤ a.toNat)
    | _ => false

private theorem mem_fixed (ws : SymMem) (h : fixed ws = true) (s t : MachineState)
    (a : Word) (ha : a.toNat < 0xfffd80 ∨ s.getMem a = t.getMem a) :
    memEval s ws a = if a.toNat < 0xfffd80 then s.getMem a else memEval t ws a := by
  induction ws with
  | nil => rw [memEval_nil, memEval_nil]; split <;> simp_all
  | cons p ps ih =>
    simp only [fixed, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨b, k⟩, e⟩ := p
    cases b <;> cases e <;> try cases h.1
    next v =>
      have hk : 0xfffd80 ≤ k.toNat := of_decide_eq_true h.1
      rw [memEval_cons, memEval_cons, ih h.2]
      change (if a = k then v else _) = if _ then _ else (if a = k then v else _)
      by_cases hl : a.toNat < 0xfffd80
      · simp only [if_pos hl, if_neg (show a ≠ k from by intro he; subst a; omega)]
      · simp only [if_neg hl]

private theorem fixed_end : fixed finish.res.st.mem = true := by decide +kernel
private theorem rows_eq : ∀ k < 80,
    memEval startMem finish.res.st.mem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) =
      kroWords.getD (16 + k) 0 := by decide +kernel

theorem kg_rodec (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hsp : s.getReg .x2 = 0xfffff0#64) (h : TableRegion s) :
    ∃ t, SafeSteps keygenImage s 310 334 t ∧ t.pc = 0x1004#64 ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      (∀ k < 80, t.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) = kroWords.getD (16 + k) 0) ∧
      (∀ a : Word, a.toNat < 0xfffd80 → t.getMem a = s.getMem a) := by
  have h_enter := checked s enter (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) (by decide +kernel) rfl
  have h_initRows := checked s initRows (CodeAt.sub codeAt_KG_kg_rodec 0 18 (by decide)) (by decide +kernel) rfl
  have h_row1 := checked s row1 (CodeAt.sub codeAt_KG_kg_rows 0 34 (by decide)) (by decide +kernel) rfl
  have h_row2 := checked s row2 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_row3 := checked s row3 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_row4 := checked s row4 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_row5 := checked s row5 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_row6 := checked s row6 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_row7 := checked s row7 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_row8 := checked s row8 (CodeAt.sub codeAt_KG_kg_rows 1 33 (by decide)) (by decide +kernel) rfl
  have h_finish := checked s finish (CodeAt.sub codeAt_KG_kg_rows 34 26 (by decide)) (by decide +kernel) rfl
  rw [seed_eq s hpc hsp h] at h_enter
  refine ⟨finish.res.toState s, ((((((((((h_enter.trans h_initRows).trans h_row1).trans h_row2).trans h_row3).trans h_row4).trans h_row5).trans h_row6).trans h_row7).trans h_row8).trans h_finish), rfl, rfl, rfl, ?_, ?_⟩
  · intro k hk
    have hv : ¬ (BitVec.ofNat 64 (0xfffd80 + 8 * k)).toNat < 0xfffd80 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    exact (mem_fixed _ fixed_end s startMem _ (.inr (h k hk))).trans
      ((if_neg hv).trans (rows_eq k hk))
  · intro a ha
    exact (mem_fixed _ fixed_end s s a (.inl ha)).trans (if_pos ha)

end ShrincsGolfCandidate.S2769.Machine.KgDec
