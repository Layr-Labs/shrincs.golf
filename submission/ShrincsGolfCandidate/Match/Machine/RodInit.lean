import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-! Generate the top search table from eight packed capacity and column pairs.
The two header constants and seven nontrivial fields of each row are computed in
the guest. The final stores correct the two boundary rows and clear the input.
All loads and stores have constant addresses on the concrete boot trace. -/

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
    [(⟨none, 0xfffff0#64⟩, .c 0x224943eaba8b81f6#64),
     (⟨none, 0xfffff8#64⟩, .c 0xc30e070e6710c7#64)], []⟩

theorem seed_eq (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hsp : s.getReg .x2 = 0xfffff0#64) (h : TableRegion s) :
    seed.toState s 0x1000#64 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hsp.symm
  · funext a
    change memEval s seed.mem a = s.getMem a
    change (if a = 0xfffff0#64 then 0x224943eaba8b81f6#64 else
      if a = 0xfffff8#64 then 0xc30e070e6710c7#64 else s.getMem a) = _
    split
    · subst a; exact (show 0x224943eaba8b81f6#64 = startMem.getMem 0xfffff0#64 by decide +kernel).trans (h 78 (by decide)).symm
    · split
      · subst a; exact (show 0xc30e070e6710c7#64 = startMem.getMem 0xfffff8#64 by decide +kernel).trans (h 79 (by decide)).symm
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
shrincs_block finish := symRunAux {} ((CODE_kg_rows.drop 34).take 7) (KG_PC_kg_rows + 136#64) 40 row8.res.st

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
    ∃ t, SafeSteps keygenImage s 291 315 t ∧ t.pc = 0x1004#64 ∧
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
  have h_finish := checked s finish (CodeAt.sub codeAt_KG_kg_rows 34 7 (by decide)) (by decide +kernel) rfl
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


/-! # Start state of the keygen program -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2795.Machine.Img ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- Start of the data section and first stack pointer of keygen. -/
abbrev KG_SP69 : Nat := 0xfffd80

/-- The full table generated by the guest, including the zero row. -/
theorem kro_tab : ∀ i < 80, kroWords.getD (16 + i) 0 = msWords.getD (240 + i) 0 := by decide +kernel

theorem keygen_fold (sk : SecretKey) : initialState submission69 .keygen sk =
    ((RodInit.dataSt 0xfffff0 kgData).writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xfffff0) := by
  have h : initialState submission69 .keygen sk = ((initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) kgData).writeBytesAsWords
    (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) := rfl
  rw [h, dataBase_keygen]

/-- [zK] The initial state: the packed rows at `dataBase = 0xfffff0`, the secret key at `0`, `and `[0x50000, 0xdd3000)` is `0`. -/
theorem keygen_init (sk : SecretKey) : let s := initialState submission69 .keygen sk
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffff0#64 ∧ SkSeedInMem s (skSeedOf sk) ∧ KgDec.TableRegion s ∧
      (∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) := by
  rw [keygen_fold]
  set d := RodInit.dataSt 0xfffff0 kgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xfffff0)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide),
    ⟨(m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 2 (by decide)).trans (RodInit.seed_lo sk)),
      (m _).trans ((RodInit.load_bytes _ 0 sk rfl (by decide) 3 (by decide)).trans (RodInit.seed_hi sk))⟩, ?_, ?_⟩
  · intro k hk
    have hl : (BitVec.ofNat 64 (0xfffd80 + 8 * k)).toNat = 0xfffd80 + 8 * k :=
      bv_ofNat_toNat_of_lt (by omega)
    exact (m _).trans (RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide)
      (.inr (by rw [hl]; omega)))
  · intro a h1 h2 _
    have hto : (BitVec.ofNat 64 a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    rw [m, RodInit.load_ne _ 0 32 _ _ (RodInit.len_bytes sk) (by decide) (.inr (by rw [hto]; omega))]
    exact RodInit.load_ne initialMachine 0xfffff0 16 kgData (BitVec.ofNat 64 a) KgDec.kg_len (by decide) (.inl (by rw [hto]; omega))

/-- [zK] The start-up decoder, from `0x1000` to `0x1004`: `sp = KG_SP69`, `gp = 0x1000`, top search table at `KG_SP69`, `[0x50000, 0xdd3000)` zero. -/
theorem keygen_start (sk : SecretKey) : ∃ u, SafeSteps keygenImage (initialState submission69 .keygen sk) 291 315 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x3 = 0x1000#64 ∧ SkSeedInMem u (skSeedOf sk) ∧
      MsTabAt u (BitVec.ofNat 64 KG_SP69) 3 ∧ (∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → u.getMem (BitVec.ofNat 64 a) = 0#64) := by
  obtain ⟨h1, h2, h3, h4, h6⟩ := keygen_init sk
  obtain ⟨u, hst, hpc, hsp, hgp, ro, m⟩ := KgDec.kg_rodec _ h1 h2 h4
  refine ⟨u, hst, hpc, hsp, hgp, ⟨(m _ (by decide)).trans h3.1, (m _ (by decide)).trans h3.2⟩, fun i hi => ?_, fun a ha1 ha2 ha8 => ?_⟩
  · rw [bv_ofNat_add, ro i hi]
    exact kro_tab i hi
  · exact (m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h6 a ha1 ha2 ha8)

end ShrincsGolfCandidate.S2769.Machine
