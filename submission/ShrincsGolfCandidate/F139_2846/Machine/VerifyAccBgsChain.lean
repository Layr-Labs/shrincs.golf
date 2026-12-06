import ShrincsGolfCandidate.F139_2846.Machine.VerifyChainLoop
import ShrincsGolfCandidate.F139_2846.Machine.VerifyStart

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.NodeSlots
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep (SlotAt SlotValid)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyChainLoop

set_option maxRecDepth 8000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

abbrev stack : Word := VerifyStart.stack - 288#64
abbrev left : Word := stack + 136#64
abbrev right : Word := stack + 112#64
abbrev guardOut : Word := stack + 160#64
private abbrev spill : Word := stack - 8#64

def input (pair : Fin 3) : Word := ![left, right, left] pair
def output (pair : Fin 3) : Word := ![guardOut, left, right] pair

abbrev ranges : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), ((stack - 16#64).toNat, stack.toNat), (stack.toNat + 112, stack.toNat + 184)]

def header (base stride : Word) (i : Nat) : Word := stride * BitVec.ofNat 64 i + base

private theorem header_next (base stride : Word) (i : Nat) :
    header base stride i + stride = header base stride (i + 1) := by
  simp only [header, ← bv_ofNat_add, BitVec.mul_add, BitVec.mul_one]
  ac_rfl

private theorem header_lt (base stride : Word) (i : Nat)
    (h : base.toNat + stride.toNat * i < 2 ^ 60) :
    (header base stride i).toNat < 2 ^ 60 := by
  by_cases hs : stride = 0
  · subst stride
    simpa [header] using h
  · have hs' : 0 < stride.toNat := by
      by_contra! hh
      exact hs (BitVec.eq_of_toNat_eq (by change stride.toNat = 0; omega))
    have hi : i < 2 ^ 64 := by
      have hh := Nat.mul_le_mul_right i hs'
      simp only [Nat.one_mul] at hh
      omega
    simp only [header, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hi]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

abbrev clobbers : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
  .x28, .x29, .x30, .x31]

private def seed (sp : Word) (pair : Option (Fin 3)) : SymState :=
  let regs := RegFile.init.set .x2 (.c sp)
  let regs := match pair with
    | none => regs
    | some p => (regs.set .x17 (.c (input p))).set .x6 (.c (output p))
  { SymState.init with regs := regs }

private theorem seed_eq (s : MachineState) (pc sp : Word) (pair : Option (Fin 3))
    (hpc : s.pc = pc) (hsp : s.getReg .x2 = sp)
    (h17 : ∀ p, pair = some p → s.getReg .x17 = input p)
    (h6 : ∀ p, pair = some p → s.getReg .x6 = output p) :
    (seed sp pair).toState s pc = s := by
  refine MachineState.ext' ?_ rfl rfl hpc.symm rfl rfl rfl rfl
  funext r
  cases pair with
  | none => cases r <;> first | rfl | exact hsp.symm
  | some p => cases r <;> first | rfl | exact hsp.symm | exact (h17 p rfl).symm | exact (h6 p rfl).symm

shrincs_block branch := symRun {} verify_block_290c 0x290c#64 4
shrincs_block setup0 := symRunAux {} verify_block_2918 0x2918#64 17 (seed stack (some 0))
shrincs_block setup1 := symRunAux {} verify_block_2918 0x2918#64 17 (seed stack (some 1))
shrincs_block setup2 := symRunAux {} verify_block_2918 0x2918#64 17 (seed stack (some 2))
shrincs_block restoreBlock := symRunAux {} verify_block_29e4 0x29e4#64 3 (seed (stack - 16#64) none)
shrincs_block copy0 := symRunAux {} verify_block_29ec 0x29ec#64 8 (seed stack (some 0))
shrincs_block copy1 := symRunAux {} verify_block_29ec 0x29ec#64 8 (seed stack (some 1))
shrincs_block copy2 := symRunAux {} verify_block_29ec 0x29ec#64 8 (seed stack (some 2))

private def setupResult (p : Fin 3) : Result := ![setup0.res, setup1.res, setup2.res] p
private def copyResult (p : Fin 3) : Result := ![copy0.res, copy1.res, copy2.res] p

private theorem setup_eq (p : Fin 3) :
    symRunAux {} verify_block_2918 0x2918#64 17 (seed stack (some p)) = some (setupResult p) := by
  fin_cases p
  · exact setup0
  · exact setup1
  · exact setup2

private theorem copy_eq (p : Fin 3) :
    symRunAux {} verify_block_29ec 0x29ec#64 8 (seed stack (some p)) = some (copyResult p) := by
  fin_cases p
  · exact copy0
  · exact copy1
  · exact copy2

private theorem seeded (s : MachineState) (pc : Word) (p : Fin 3) (hp : s.pc = pc)
    (hsp : s.getReg .x2 = stack) (hi : s.getReg .x17 = input p) (ho : s.getReg .x6 = output p) :
    (seed stack (some p)).toState s pc = s :=
  seed_eq s pc stack _ hp hsp (fun q h => (Option.some.inj h) ▸ hi)
    (fun q h => (Option.some.inj h) ▸ ho)

private theorem local_frame (res : Result) (s : MachineState)
    (h : res.st.mem.all (fun kv =>
      kv.1.base.isNone &&
        decide ((0x1000 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < 0x1040) ∨
          ((stack - 16#64).toNat ≤ kv.1.off.toNat ∧ kv.1.off.toNat < stack.toNat) ∨
          (stack.toNat + 112 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < stack.toNat + 184))) = true) :
    MemEqOutside ranges s (res.toState s) := by
  apply SymState.memEqOutside s
  intro kv hk a ha he
  have hkv := List.all_eq_true.mp h kv hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkv
  have haddr : a = kv.1.off := by
    have hh := Option.isNone_iff_eq_none.mp hkv.1
    simpa [Addr.eval, hh] using he
  have hreq := ha (0x1000, 0x1040) (by simp [ranges])
  have hstack := ha ((stack - 16#64).toNat, stack.toNat) (by simp [ranges])
  have hslots := ha (stack.toNat + 112, stack.toNat + 184) (by simp [ranges])
  rw [haddr] at hreq hstack hslots
  omega

private theorem copy_run (s : MachineState) (p : Fin 3) (n : NodeC) (hpc : s.pc = 0x29ec#64)
    (hsp : s.getReg .x2 = stack) (hi : s.getReg .x17 = input p) (ho : s.getReg .x6 = output p)
    (hn : SlotAt s (input p) n) :
    ∃ t, Steps verifyImage s 7 7 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      SlotAt t (output p) n ∧ RegsPreserved clobbers s t ∧ MemEqOutside ranges s t := by
  let t := (copyResult p).toState s
  have hb : ∀ o ∈ (copyResult p).st.obl, o.holds s := by fin_cases p <;> simp [copyResult, copy0.res, copy1.res, copy2.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_29ec 0x29ec#64 8 _
    (copyResult p) (copy_eq p) codeAt_verify_block_29ec hb).1
  rw [seeded s _ p hpc hsp hi ho] at hs
  have hframe := local_frame (copyResult p) s (by fin_cases p <;> rfl)
  fin_cases p <;> refine ⟨t, hs, rfl, hn, ?_, hframe⟩
  all_goals
    intro j hj
    cases j <;> first | rfl | exact hsp.symm | exact False.elim (hj (by decide))

private theorem restore (s : MachineState) (hpc : s.pc = 0x29e4#64)
    (hsp : s.getReg .x2 = stack - 16#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = 0x29ec#64 ∧ t.getReg .x2 = stack ∧
      t.getReg .x8 = s.getMem spill ∧ t.mem = s.mem ∧ RegsPreserved [.x2, .x8] s t := by
  have ho : ∀ o ∈ restoreBlock.res.st.obl, o.holds s := by simp [restoreBlock.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_29e4 0x29e4#64 3 _
    restoreBlock.res restoreBlock codeAt_verify_block_29e4 ho).1
  rw [seed_eq s _ _ none hpc hsp (by simp) (by simp)] at hs
  exact ⟨_, hs, rfl, rfl, rfl, rfl, SymState.regsPreserved (st := restoreBlock.res.st) rfl s _⟩

private theorem setup (s : MachineState) (p : Fin 3) (base stride tree : Word)
    (st n : Nat) (node : NodeC)
    (hpc : s.pc = 0x2918#64) (hsp : s.getReg .x2 = stack)
    (hi : s.getReg .x17 = input p) (ho : s.getReg .x6 = output p)
    (h12 : s.getReg .x12 = base) (h13 : s.getReg .x13 = tree)
    (h14 : s.getReg .x14 = stride) (h15 : s.getReg .x15 = BitVec.ofNat 64 st)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (st + n)) (hst : st + n ≤ 70)
    (hslot : SlotAt s (input p) node) :
    ∃ t, Steps verifyImage s 16 19 t ∧ t.pc = 0x2958#64 ∧
      LoopState t (input p) (header base stride st) stride tree (BitVec.ofNat 64 n) node ∧
      t.getReg .x2 = stack - 16#64 ∧ t.getReg .x6 = output p ∧
      t.getMem spill = s.getReg .x8 ∧
      RegsPreserved (.x2 :: clobbers) s t ∧ MemEqOutside ranges s t := by
  let t := (setupResult p).toState s
  have hb : ∀ o ∈ (setupResult p).st.obl, o.holds s := by
    fin_cases p <;> simp [setupResult, setup0.res, setup1.res, setup2.res]
  have hs := (symRunAux_sound {} verifyImage s verify_block_2918 0x2918#64 17 _
    (setupResult p) (setup_eq p) codeAt_verify_block_2918 hb).1
  rw [seeded s _ p hpc hsp hi ho] at hs
  have hh : s.getReg .x14 * ((s.getReg .x15 <<< 32) >>> 32) + s.getReg .x12 = header base stride st := by
    rw [h12, h14, h15, header]
    congr 2
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ _ (by decide), bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hn : s.getReg .x16 - s.getReg .x15 = BitVec.ofNat 64 n := by
    rw [h16, h15, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel_left]
  have hframe := local_frame (setupResult p) s (by fin_cases p <;> rfl)
  have hreg : RegsPreserved (.x2 :: clobbers) s t := by
    fin_cases p <;> exact SymState.regsPreserved (st := (setupResult _).st) rfl s _
  fin_cases p <;>
    exact ⟨t, hs, rfl, ⟨rfl, rfl, rfl, rfl, h14, hh, hn, hslot, hslot.2.2, ⟨h13, rfl, rfl, rfl, rfl⟩⟩,
      rfl, rfl, rfl, hreg, hframe⟩

/-- Run a BGS chain through its return, including the zero-length copy path. -/
theorem run (s : MachineState) (p : Fin 3) (st n : Nat) (node : NodeC) (base stride tree : Word)
    (hpc : s.pc = verify_pc_chain) (hsp : s.getReg .x2 = stack)
    (hi : s.getReg .x11 = input p) (ho : s.getReg .x10 = output p)
    (h12 : s.getReg .x12 = base) (h13 : s.getReg .x13 = tree)
    (h14 : s.getReg .x14 = stride) (h15 : s.getReg .x15 = BitVec.ofNat 64 st)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (st + n)) (hst : st + n ≤ 70)
    (hlim : base.toNat + stride.toNat * (st + n) < 2 ^ 60) (hslot : SlotAt s (input p) node) :
    SimRun verifyImage s (VerifyBgsRound.chain (fun i => VerifyChainQuery.request (header base stride i) tree) st node n) (28 + 35 * n)
      (fun t a c => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ SlotAt t (output p) a ∧
        RegsPreserved clobbers s t ∧ MemEqOutside ranges s t ∧
        c = ⟨(if n = 0 then 10 else 28) + 35 * n, (if n = 0 then 10 else 31) + 173 * n, n, n⟩) := by
  let u := branch.res.toState s
  have hsu : Steps verifyImage s 3 3 u := symRun_sound branch codeAt_verify_block_290c s hpc (by simp [branch.res, Result.obligs, Oblig.all])
  have hr : RegsPreserved clobbers s u := SymState.regsPreserved (st := branch.res.st) rfl s _
  have hp : u.pc = if n = 0 then 0x29ec#64 else 0x2918#64 := by
    change (if s.getReg .x16 == s.getReg .x15 then 0x29ec#64 else 0x2918#64) = _
    rw [h16, h15]
    have he : BitVec.ofNat 64 (st + n) = BitVec.ofNat 64 st ↔ n = 0 := by
      constructor
      · intro he
        have h := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ofNat] at h
        omega
      · rintro rfl
        simp
    simp only [beq_iff_eq, he]
  by_cases hn : n = 0
  · subst n
    obtain ⟨t, hut, ht, hsn, hrt, hmt⟩ := copy_run u p node hp hsp hi ho hslot
    refine (SimRun.of_steps_val node (hsu.trans hut)).conseq (by decide) ?_
    rintro t' a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨ht, hsn, hr.trans hrt (fun _ h => h) (fun _ h => h), hmt, rfl⟩
  · obtain ⟨v, huv, hvp, hLoop, hvsp, hvout, hvsave, hvr, hvm⟩ :=
      setup u p base stride tree st n node (hp.trans (if_neg hn)) hsp hi ho h12 h13 h14 h15 h16 hst hslot
    have hStep := VerifyChainLoop.loop (input p) tree stride (header base stride) n st node v
      (by fin_cases p <;> unfold SlotValid <;> decide) (by omega) (by
        intro i _ hi
        apply header_lt
        have hh := Nat.mul_le_mul_left stride.toNat (show i ≤ st + n by omega)
        omega)
      (fun i _ _ => header_next base stride i) ((if_neg hn).symm ▸ hvp) hLoop
    have hpre : Steps verifyImage s 19 22 v := hsu.trans huv
    refine (SimRun.steps_then hpre hStep).then_steps_var (M := 9) ?_ |>.conseq (by omega) (by
      intro t a c hc _
      exact hc)
    rintro t a c ⟨_, ⟨htp, htSlot, htr, htm, rfl⟩, _, rfl⟩ _
    have hsp' := (htr .x2 (by decide)).trans hvsp
    have hsave := (htm spill (by fin_cases p <;> decide)).trans hvsave
    obtain ⟨w, htw, hwp, hwsp, hw8, hwm, hwr⟩ := restore t htp hsp'
    have hIn := (hwr .x17 (by decide)).trans ((htr .x17 (by decide)).trans hLoop.ptr)
    have hOut := (hwr .x6 (by decide)).trans ((htr .x6 (by decide)).trans hvout)
    have hSlot' : SlotAt w (input p) a := by simpa only [SlotAt, MachineState.getMem, hwm] using htSlot
    obtain ⟨z, hwz, hzp, hzslot, hzr, hzm⟩ := copy_run w p a hwp hwsp hIn hOut hSlot'
    refine ⟨9, 9, z, le_rfl, htw.trans hwz, ?_, hzslot, ?_, ?_, ?_⟩
    · rw [hzp, hwr .x1 (by decide), htr .x1 (by decide), hvr .x1 (by decide), hr .x1 (by decide)]
    · intro j hj
      have he := hzr j hj
      by_cases h2 : j = .x2
      · subst j
        exact he.trans (hwsp.trans hsp.symm)
      by_cases h8 : j = .x8
      · subst j
        exact he.trans (hw8.trans hsave)
      have hf : j ∉ VerifyChainLoop.clobbers := fun h => by
        simp only [VerifyChainLoop.clobbers, List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | exact h8 rfl | exact hj (by decide)
      exact he.trans ((hwr j (by simp [h2, h8])).trans ((htr j hf).trans
        ((hvr j (by simp [h2, hj])).trans (hr j hj))))
    · intro addr ha
      apply Eq.trans (hzm addr ha)
      rw [MachineState.getMem, hwm, ← MachineState.getMem]
      apply Eq.trans (htm addr ?_) (hvm addr ha)
      intro r hr
      simp only [workRanges, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact ha _ (by simp [ranges])
      · exact ha _ (by simp [ranges])
      · have hb := ha (stack.toNat + 112, stack.toNat + 184) (by simp [ranges])
        have hi' : stack.toNat + 112 ≤ (input p).toNat ∧
            (input p).toNat + 24 ≤ stack.toNat + 184 := by fin_cases p <;> decide
        omega
    · simp only [ExecCost.add, hn, if_false, Nat.add_zero, Nat.zero_add]
      congr 1 <;> omega

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsChain
