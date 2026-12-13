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
  ⟨(RegFile.init.set .x2 (.c 0xfffff0#64)).set .x9 (.c 0#64),
    [(⟨none, 0xfffff0#64⟩, .c 0x224943eaba8b81f6#64),
     (⟨none, 0xfffff8#64⟩, .c 0xc30e070e6710c7#64)], []⟩

theorem seed_eq (s : MachineState) (hpc : s.pc = 0x1000#64)
    (hsp : s.getReg .x2 = 0xfffff0#64) (hx9 : s.getReg .x9 = 0#64) (h : TableRegion s) :
    seed.toState s 0x1000#64 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact hsp.symm | exact hx9.symm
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

shrincs_block enter := symRunAux {} ((CODE_kg_start.drop 0).take 1) KG_PC_kg_start 40 seed
shrincs_block initRows := symRunAux {} ((CODE_kg_rodec.drop 0).take 18) KG_PC_kg_rodec 40 enter.res.st
shrincs_block row1a := symRunAux {} ((CODE_kg_rows.drop 0).take 2) KG_PC_kg_rows 10 initRows.res.st
shrincs_block row1b := symRunAux {} ((CODE_kg_rows.drop 2).take 35) (KG_PC_kg_rows + 8#64) 45 row1a.res.st
shrincs_block row2a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row1b.res.st
shrincs_block row2b := symRunAux {} ((CODE_kg_rows.drop 4).take 33) (KG_PC_kg_rows + 16#64) 45 row2a.res.st
shrincs_block row3a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row2b.res.st
shrincs_block row3b := symRunAux {} ((CODE_kg_rows.drop 4).take 33) (KG_PC_kg_rows + 16#64) 45 row3a.res.st
shrincs_block row4a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row3b.res.st
shrincs_block row4b := symRunAux {} ((CODE_kg_rows.drop 4).take 33) (KG_PC_kg_rows + 16#64) 45 row4a.res.st
shrincs_block row5a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row4b.res.st
shrincs_block row5b := symRunAux {} ((CODE_kg_rows.drop 2).take 35) (KG_PC_kg_rows + 8#64) 45 row5a.res.st
shrincs_block row6a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row5b.res.st
shrincs_block row6b := symRunAux {} ((CODE_kg_rows.drop 4).take 33) (KG_PC_kg_rows + 16#64) 45 row6a.res.st
shrincs_block row7a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row6b.res.st
shrincs_block row7b := symRunAux {} ((CODE_kg_rows.drop 4).take 33) (KG_PC_kg_rows + 16#64) 45 row7a.res.st
shrincs_block row8a := symRunAux {} ((CODE_kg_rows.drop 1).take 1) (KG_PC_kg_rows + 4#64) 10 row7b.res.st
shrincs_block row8b := symRunAux {} ((CODE_kg_rows.drop 4).take 33) (KG_PC_kg_rows + 16#64) 45 row8a.res.st
shrincs_block finish := symRunAux {} ((CODE_kg_rows.drop 37).take 7) (KG_PC_kg_rows + 148#64) 40 row8b.res.st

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
    (hsp : s.getReg .x2 = 0xfffff0#64) (hx9 : s.getReg .x9 = 0#64) (h : TableRegion s) :
    ∃ t, SafeSteps keygenImage s 303 327 t ∧ t.pc = 0x1004#64 ∧
      t.getReg .x2 = 0xfffd80#64 ∧ t.getReg .x3 = 0x1000#64 ∧
      (∀ k < 80, t.getMem (BitVec.ofNat 64 (0xfffd80 + 8 * k)) = kroWords.getD (16 + k) 0) ∧
      (∀ a : Word, a.toNat < 0xfffd80 → t.getMem a = s.getMem a) := by
  have h_enter := checked s enter (CodeAt.sub codeAt_KG_kg_start 0 1 (by decide)) (by decide +kernel) rfl
  have h_initRows := checked s initRows (CodeAt.sub codeAt_KG_kg_rodec 0 18 (by decide)) (by decide +kernel) rfl
  have h_row1a := checked s row1a (CodeAt.sub codeAt_KG_kg_rows 0 2 (by decide)) (by decide +kernel) rfl
  have h_row1b := checked s row1b (CodeAt.sub codeAt_KG_kg_rows 2 35 (by decide)) (by decide +kernel) rfl
  have h_row2a := checked s row2a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row2b := checked s row2b (CodeAt.sub codeAt_KG_kg_rows 4 33 (by decide)) (by decide +kernel) rfl
  have h_row3a := checked s row3a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row3b := checked s row3b (CodeAt.sub codeAt_KG_kg_rows 4 33 (by decide)) (by decide +kernel) rfl
  have h_row4a := checked s row4a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row4b := checked s row4b (CodeAt.sub codeAt_KG_kg_rows 4 33 (by decide)) (by decide +kernel) rfl
  have h_row5a := checked s row5a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row5b := checked s row5b (CodeAt.sub codeAt_KG_kg_rows 2 35 (by decide)) (by decide +kernel) rfl
  have h_row6a := checked s row6a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row6b := checked s row6b (CodeAt.sub codeAt_KG_kg_rows 4 33 (by decide)) (by decide +kernel) rfl
  have h_row7a := checked s row7a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row7b := checked s row7b (CodeAt.sub codeAt_KG_kg_rows 4 33 (by decide)) (by decide +kernel) rfl
  have h_row8a := checked s row8a (CodeAt.sub codeAt_KG_kg_rows 1 1 (by decide)) (by decide +kernel) rfl
  have h_row8b := checked s row8b (CodeAt.sub codeAt_KG_kg_rows 4 33 (by decide)) (by decide +kernel) rfl
  have h_finish := checked s finish (CodeAt.sub codeAt_KG_kg_rows 37 7 (by decide)) (by decide +kernel) rfl
  rw [seed_eq s hpc hsp hx9 h] at h_enter
  refine ⟨finish.res.toState s, ((((((((((((((((((h_enter.trans h_initRows).trans h_row1a).trans h_row1b).trans h_row2a).trans h_row2b).trans h_row3a).trans h_row3b).trans h_row4a).trans h_row4b).trans h_row5a).trans h_row5b).trans h_row6a).trans h_row6b).trans h_row7a).trans h_row7b).trans h_row8a).trans h_row8b).trans h_finish), rfl, rfl, rfl, ?_, ?_⟩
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
    s.pc = 0x1000#64 ∧ s.getReg .x2 = 0xfffff0#64 ∧ s.getReg .x9 = 0#64 ∧ SkSeedInMem s (skSeedOf sk) ∧ KgDec.TableRegion s ∧
      (∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64) := by
  rw [keygen_fold]
  set d := RodInit.dataSt 0xfffff0 kgData with hd
  have m : ∀ a, ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xfffff0)).getMem a =
    (d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).getMem a := fun _ => rfl
  have hr9 : ((d.writeBytesAsWords (BitVec.ofNat 64 0) (bytes sk)).setReg .x2 (BitVec.ofNat 64 0xfffff0)).getReg .x9 = 0#64 := by
    have hwb : ∀ (s : MachineState) (b : Word) (bs : List Byte), (s.writeBytesAsWords b bs).getReg .x9 = s.getReg .x9 := by
      intro s b bs
      induction bs using WellFounded.induction (measure List.length).wf generalizing s b with
      | h bs ih =>
        cases bs with
        | nil => rw [MachineState.writeBytesAsWords]
        | cons b' bs' =>
          rw [MachineState.writeBytesAsWords]
          exact ih _ (by show ((b' :: bs').drop 8).length < (b' :: bs').length; simp) _ _
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hwb]; exact hwb _ _ _
  refine ⟨by simp only [hd, MachineState.pc_setReg, MachineState.pc_writeBytesAsWords]; rfl, MachineState.getReg_setReg_eq (by decide), hr9,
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
theorem keygen_start (sk : SecretKey) : ∃ u, SafeSteps keygenImage (initialState submission69 .keygen sk) 303 327 u ∧
    u.pc = 0x1004#64 ∧ u.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ u.getReg .x3 = 0x1000#64 ∧ SkSeedInMem u (skSeedOf sk) ∧
      MsTabAt u (BitVec.ofNat 64 KG_SP69) 3 ∧ (∀ a, 0x50000 ≤ a → a < 0xdd3000 → a % 8 = 0 → u.getMem (BitVec.ofNat 64 a) = 0#64) := by
  obtain ⟨h1, h2, h9, h3, h4, h6⟩ := keygen_init sk
  obtain ⟨u, hst, hpc, hsp, hgp, ro, m⟩ := KgDec.kg_rodec _ h1 h2 h9 h4
  refine ⟨u, hst, hpc, hsp, hgp, ⟨(m _ (by decide)).trans h3.1, (m _ (by decide)).trans h3.2⟩, fun i hi => ?_, fun a ha1 ha2 ha8 => ?_⟩
  · rw [bv_ofNat_add, ro i hi]
    exact kro_tab i hi
  · exact (m _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (h6 a ha1 ha2 ha8)

end ShrincsGolfCandidate.S2769.Machine
