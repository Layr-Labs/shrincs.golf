import ShrincsGolfCandidate.M167_2832.Machine.Base

/-!
# `M167_2832` Sign Outlined-Mirror Call Glue (`SgMirror.lean`)

The leader-final 33-word cut replaces 18 inline repeat blocks by `jal` calls into six shared
mirror bodies appended at `0x2f1c..0x2fb0` (certs `codeAt_SG_mirror{i}` in `LayoutSign`), and
replaces the `ht_subtree` base-case 16-byte epilogue by `li x5, 16; j REST` into the shared
`milli` epilogue tail.

Each traversed outlined call costs exactly `+2` steps and `+2` cycles (`1 jal + k body + 1 jalr`
versus `k` inline words); the HASH-tail mirror keeps the `ecall` itself (still one oracle query,
execution continues at the `jalr`).

For every family we prove a *relocation-transparent* call lemma: the symbolic body result is
expressed against the ORIGINAL pre-`jal` state `s` (the bodies never read the link register),
with the link register set to the return address `s.pc + 4`. Consumers compose these exactly
like ordinary `shrincs_block` segments. The `ht_subtree` base return additionally clobbers
`x5 := 16` (killed on all four continuations before the next read).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgMirror

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ## 1. `jal x5` / `jal x6` / `jal x0` and `jalr` single-step glue -/

theorem decode_ret_x6 : decodeInstruction 0x00030067#32 = some (.base (.JALR .x0 .x6 0#12)) := rfl
theorem decode_ret_x5 : decodeInstruction 0x00028067#32 = some (.base (.JALR .x0 .x5 0#12)) := rfl

theorem Steps.of_jal_x6 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x6 off))) :
    Steps image s 1 1 ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x6 off)) =
      some ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_jal_x5 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x5 off))) :
    Steps image s 1 1 ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x5 off)) =
      some ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_j {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_ret_x6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00030067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x6 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x6 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret_x6]
  have hs : ordinaryStep s (.base (.JALR .x0 .x6 0#12)) =
      some (s.setPC (s.getReg .x6 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem Steps.of_ret_x5 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x00028067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x5 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc, decode_ret_x5]
  have hs : ordinaryStep s (.base (.JALR .x0 .x5 0#12)) =
      some (s.setPC (s.getReg .x5 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem setReg_setPC_comm (s : MachineState) (r : Reg) (v p : Word) :
    (s.setReg r v).setPC p = (s.setPC p).setReg r v := by
  cases r <;> rfl

/-! ## 2. Register non-reads: moving a `setReg` out of symbolic evaluation

The mirror bodies never READ the link register, so their symbolic results (registers except
the link pass-through, stores, obligations) evaluate identically on `s.setReg link v` and
on `s`. `symNR` masks the link register's own field before checking the register file. -/

def eNR (x : Reg) : E → Bool
  | .c _ => true
  | .reg r => !(Reg.beqN r x)
  | .ld a => eNR x a
  | .un _ a => eNR x a
  | .bin _ a b => eNR x a && eNR x b
  | .ite _ p q a b => eNR x p && eNR x q && eNR x a && eNR x b

theorem E.eval_setReg {x : Reg} {s : MachineState} {v : Word} :
    ∀ e : E, eNR x e = true → e.eval (s.setReg x v) = e.eval s := by
  intro e
  induction e with
  | c w => intro; rfl
  | reg r =>
    intro h
    apply MachineState.getReg_setReg_ne
    intro heq; subst heq
    simp [eNR, Reg.beqN] at h
  | ld a ih =>
    intro h
    simp only [eNR] at h
    simp only [E.eval, ih h, MachineState.getMem_setReg]
  | un op a ih =>
    intro h
    simp only [eNR] at h
    simp only [E.eval, ih h]
  | bin op a b iha ihb =>
    intro h
    simp only [eNR, Bool.and_eq_true] at h
    simp only [E.eval, iha h.1, ihb h.2]
  | ite op p q a b ihp ihq iha ihb =>
    intro h
    simp only [eNR, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hp, hq⟩, ha⟩, hb⟩ := h
    simp only [E.eval, ihp hp, ihq hq, iha ha, ihb hb]

def addrNR (x : Reg) (a : Addr) : Bool :=
  match a.base with
  | none => true
  | some b => eNR x b

theorem Addr.eval_setReg {x : Reg} {s : MachineState} {v : Word} (a : Addr)
    (h : addrNR x a = true) : a.eval (s.setReg x v) = a.eval s := by
  rcases a with ⟨_ | b, off⟩
  · rfl
  · exact congrArg (· + off) (E.eval_setReg b h)

theorem memEval_setReg {x : Reg} {s : MachineState} {v : Word} (ws : SymMem)
    (h : ws.all (fun kv => addrNR x kv.1 && eNR x kv.2) = true) :
    memEval (s.setReg x v) ws = memEval s ws := by
  funext a
  induction ws with
  | nil => simp only [memEval_nil, MachineState.getMem_setReg]
  | cons kv ws ih =>
    obtain ⟨k, e⟩ := kv
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hk, he⟩, ht⟩ := h
    simp only [memEval, Addr.eval_setReg k hk, E.eval_setReg e he, ih ht]

def oblNR (x : Reg) : Oblig → Bool
  | .valid a _ => addrNR x a
  | .align8 b => eNR x b
  | .ne a b => addrNR x a && addrNR x b

theorem Oblig.holds_setReg {x : Reg} {s : MachineState} {v : Word} (o : Oblig)
    (h : oblNR x o = true) : o.holds (s.setReg x v) ↔ o.holds s := by
  cases o with
  | valid a w => simp only [Oblig.holds, Addr.eval_setReg a h]
  | align8 b => simp only [Oblig.holds, E.eval_setReg b h]
  | ne a b =>
    simp only [oblNR, Bool.and_eq_true] at h
    simp only [Oblig.holds, Addr.eval_setReg a h.1, Addr.eval_setReg b h.2]

theorem Oblig.all_setReg {x : Reg} {s : MachineState} {v : Word} (os : List Oblig)
    (h : os.all (oblNR x) = true) : Oblig.all (s.setReg x v) os ↔ Oblig.all s os := by
  rw [Oblig.all_iff, Oblig.all_iff]
  constructor <;> intro hh o ho
  · exact (Oblig.holds_setReg o ((List.all_eq_true.mp h) o ho)).mp (hh o ho)
  · exact (Oblig.holds_setReg o ((List.all_eq_true.mp h) o ho)).mpr (hh o ho)

/-- No reads of `x` outside the (masked) link field, the store log, or the obligations. -/
def symNR (x : Reg) (σ : SymState) : Bool :=
  (σ.regs.set x (.c 0)).fields.all (eNR x) &&
  σ.mem.all (fun kv => addrNR x kv.1 && eNR x kv.2) &&
  σ.obl.all (oblNR x)

private theorem RegFile.mem_fields {rf : RegFile} {r : Reg} (h : r ≠ .x0) :
    rf.get r ∈ rf.fields := by
  cases r <;> first | exact absurd rfl h | simp [RegFile.get, RegFile.fields]

private theorem getReg_eq_regs {s : MachineState} {r : Reg} (h : r ≠ .x0) :
    s.getReg r = s.regs r := by
  cases r <;> first | exact absurd rfl h | rfl

private theorem regs_setReg_x0 (s : MachineState) (x : Reg) (v : Word) :
    (s.setReg x v).regs .x0 = s.regs .x0 := by
  cases x <;> rfl

/-- With no reads of `x` outside its pass-through field in `σ`, evaluating on `s.setReg x v`
is the same as evaluating on `s` and then setting `x := v`. -/
theorem SymState.toState_setReg_nreads {x : Reg} {σ : SymState} {s : MachineState} {v q : Word}
    (hx0 : x ≠ .x0) (hnr : symNR x σ = true) (hlink : σ.regs.get x = .reg x) :
    σ.toState (s.setReg x v) q = (σ.toState s q).setReg x v := by
  simp only [symNR, Bool.and_eq_true] at hnr
  obtain ⟨⟨hregs, hmem⟩, _⟩ := hnr
  conv_rhs => rw [setReg_of_ne _ _ hx0]
  apply MachineState.ext'
  · funext g
    by_cases hg0 : g = .x0
    · subst hg0
      simp only [SymState.toState, ↓reduceIte, regs_setReg_x0, if_neg (Ne.symm hx0)]
    · by_cases hg : g = x
      · subst hg
        simp only [SymState.toState, if_neg hx0, hlink, E.eval,
          MachineState.getReg_setReg_eq hx0, if_pos rfl, if_true]
      · have hfld : eNR x (σ.regs.get g) = true := by
          have hm := (List.all_eq_true.mp hregs) _
            (RegFile.mem_fields (rf := σ.regs.set x (.c 0)) hg0)
          rwa [RegFile.get_set_ne σ.regs (.c 0) hg] at hm
        simp only [SymState.toState, if_neg hg0, if_neg hg, E.eval_setReg _ hfld]
  · funext a
    exact congrFun (memEval_setReg σ.mem hmem) a
  all_goals (cases x <;> rfl)

private theorem E.eval_setPC_reg {x : Reg} {s : MachineState} {v p : Word} (e : E)
    (h : eNR x e = true) : e.eval ((s.setReg x v).setPC p) = e.eval s := by
  rw [E.eval_setPC, E.eval_setReg e h]

/-! ## 3. Generic outlined-call composition -/

/-- `jal x6` at `s.pc` into a straight-line mirror body, then `jalr x0, 0(x6)` back to
`s.pc + 4`. Cost: body steps `+2`. Result: symbolic body state over the ORIGINAL `s`, with
`x6` set to the return address. -/
theorem mirCall_x6 {image : Image} {mBase : Word} {code sub : List (BitVec 32)} {r : Result} {cfg : Config}
    {fuel : Nat}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hnr : symNR .x6 r.st = true) (hpcnr : eNR .x6 r.pc = true)
    (hlink : r.st.regs.get .x6 = .reg .x6)
    (hcode : CodeAt image mBase code)
    (hsub : code.take sub.length = sub) (hret : code[sub.length]? = some 0x00030067#32)
    (hlen : sub.length + 1 ≤ code.length)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hpcE : r.pc.eval s + (mBase - 0x1000#64) = mBase + BitVec.ofNat 64 (4 * sub.length))
    (hobl : r.obligs s) :
    Steps image s (r.steps + 2) (r.cycles + 2)
      ((r.st.toState s (s.pc + 4#64)).setReg .x6 (s.pc + 4#64)) := by
  have h1 := Steps.of_jal_x6 hf
  have hbody : CodeAt image mBase sub := by
    rw [← hsub]
    have hh := CodeAt.sub hcode 0 sub.length (by omega)
    simpa using hh
  have hobls1 : r.obligs ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    have hnr' := hnr
    simp only [symNR, Bool.and_eq_true] at hnr'
    show Oblig.all _ r.st.obl
    rw [Oblig.all_setPC, Oblig.all_setReg r.st.obl hnr'.2]
    exact hobl
  have h2 := symRun_reloc hrun hindep hbody
    ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) htgt hobls1
  set t1 := r.st.toState ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off))
    (r.pc.eval ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) + (mBase - 0x1000#64)) with ht1def
  have ht1pc : t1.pc = mBase + BitVec.ofNat 64 (4 * sub.length) := by
    rw [ht1def, SymState.toState_pc, E.eval_setPC_reg r.pc hpcnr]
    exact hpcE
  have ht1x6 : t1.getReg .x6 = s.pc + 4#64 := by
    rw [ht1def, SymState.toState_getReg, hlink]
    rfl
  have h3 := Steps.of_ret_x6 hcode sub.length hret t1 ht1pc
  have hsteps := (h1.trans h2).trans h3
  have hend : t1.setPC (t1.getReg .x6 &&& ~~~1#64) =
      (r.st.toState s (s.pc + 4#64)).setReg .x6 (s.pc + 4#64) := by
    rw [ht1x6, halign, ht1def]
    rw [SymState.toState_setPC_base, E.eval_setPC_reg r.pc hpcnr, hpcE]
    rw [SymState.toState_setReg_nreads (by decide) hnr hlink]
    rw [setReg_setPC_comm, SymState.toState_setPC]
  rw [hend] at hsteps
  exact Steps.of_eq hsteps (by omega) (by omega)

/-- `x5`-linked variant (the repeat9 hbuf-copy mirror). -/
theorem mirCall_x5 {image : Image} {mBase : Word} {code sub : List (BitVec 32)} {r : Result} {cfg : Config}
    {fuel : Nat}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hnr : symNR .x5 r.st = true) (hpcnr : eNR .x5 r.pc = true)
    (hlink : r.st.regs.get .x5 = .reg .x5)
    (hcode : CodeAt image mBase code)
    (hsub : code.take sub.length = sub) (hret : code[sub.length]? = some 0x00028067#32)
    (hlen : sub.length + 1 ≤ code.length)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x5 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hpcE : r.pc.eval s + (mBase - 0x1000#64) = mBase + BitVec.ofNat 64 (4 * sub.length))
    (hobl : r.obligs s) :
    Steps image s (r.steps + 2) (r.cycles + 2)
      ((r.st.toState s (s.pc + 4#64)).setReg .x5 (s.pc + 4#64)) := by
  have h1 := Steps.of_jal_x5 hf
  have hbody : CodeAt image mBase sub := by
    rw [← hsub]
    have hh := CodeAt.sub hcode 0 sub.length (by omega)
    simpa using hh
  have hobls1 : r.obligs ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    have hnr' := hnr
    simp only [symNR, Bool.and_eq_true] at hnr'
    show Oblig.all _ r.st.obl
    rw [Oblig.all_setPC, Oblig.all_setReg r.st.obl hnr'.2]
    exact hobl
  have h2 := symRun_reloc hrun hindep hbody
    ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) htgt hobls1
  set t1 := r.st.toState ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off))
    (r.pc.eval ((s.setReg .x5 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) + (mBase - 0x1000#64)) with ht1def
  have ht1pc : t1.pc = mBase + BitVec.ofNat 64 (4 * sub.length) := by
    rw [ht1def, SymState.toState_pc, E.eval_setPC_reg r.pc hpcnr]
    exact hpcE
  have ht1x5 : t1.getReg .x5 = s.pc + 4#64 := by
    rw [ht1def, SymState.toState_getReg, hlink]
    rfl
  have h3 := Steps.of_ret_x5 hcode sub.length hret t1 ht1pc
  have hsteps := (h1.trans h2).trans h3
  have hend : t1.setPC (t1.getReg .x5 &&& ~~~1#64) =
      (r.st.toState s (s.pc + 4#64)).setReg .x5 (s.pc + 4#64) := by
    rw [ht1x5, halign, ht1def]
    rw [SymState.toState_setPC_base, E.eval_setPC_reg r.pc hpcnr, hpcE]
    rw [SymState.toState_setReg_nreads (by decide) hnr hlink]
    rw [setReg_setPC_comm, SymState.toState_setPC]
  rw [hend] at hsteps
  exact Steps.of_eq hsteps (by omega) (by omega)

/-- HASH-tail mirror, first half: `jal x6` + `li x11, 64; lui x12, 1; addi x12, x12, 64`,
landing ON the shared `ecall` at `mBase + 4 * sub.length` with `x6` holding the return address. -/
theorem mirHashPre_x6 {image : Image} {mBase : Word} {code sub : List (BitVec 32)} {r : Result} {cfg : Config}
    {fuel : Nat}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hnr : symNR .x6 r.st = true) (hpcnr : eNR .x6 r.pc = true)
    (hlink : r.st.regs.get .x6 = .reg .x6)
    (hcode : CodeAt image mBase code)
    (hsub : code.take sub.length = sub)
    (hlen : sub.length + 1 ≤ code.length)
    (s : MachineState) (off : BitVec 21)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hpcE : r.pc.eval s + (mBase - 0x1000#64) = mBase + BitVec.ofNat 64 (4 * sub.length))
    (hobl : r.obligs s) :
    Steps image s (r.steps + 1) (r.cycles + 1)
      ((r.st.toState s (mBase + BitVec.ofNat 64 (4 * sub.length))).setReg .x6 (s.pc + 4#64)) := by
  have h1 := Steps.of_jal_x6 hf
  have hbody : CodeAt image mBase sub := by
    rw [← hsub]
    have hh := CodeAt.sub hcode 0 sub.length (by omega)
    simpa using hh
  have hobls1 : r.obligs ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    have hnr' := hnr
    simp only [symNR, Bool.and_eq_true] at hnr'
    show Oblig.all _ r.st.obl
    rw [Oblig.all_setPC, Oblig.all_setReg r.st.obl hnr'.2]
    exact hobl
  have h2 := symRun_reloc hrun hindep hbody
    ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) htgt hobls1
  have hend : r.st.toState ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off))
      (r.pc.eval ((s.setReg .x6 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) + (mBase - 0x1000#64)) =
      (r.st.toState s (mBase + BitVec.ofNat 64 (4 * sub.length))).setReg .x6 (s.pc + 4#64) := by
    rw [SymState.toState_setPC_base, E.eval_setPC_reg r.pc hpcnr, hpcE]
    rw [SymState.toState_setReg_nreads (by decide) hnr hlink]
  rw [hend] at h2
  exact Steps.of_eq (h1.trans h2) (by omega) (by omega)

/-! ## 4. Family symbolic bodies and certificates -/

private def mir0Body : List (BitVec 32) := CODE_mirror0_x6k6.take 6
private def mir1Body : List (BitVec 32) := CODE_mirror1_x5k9.take 9
private def mir2Pre  : List (BitVec 32) := CODE_mirror2_x6k4.take 3
private def mir3Body : List (BitVec 32) := CODE_mirror3_x6k4.take 4
private def mir4Body : List (BitVec 32) := CODE_mirror4_x6k4.take 4
private def mir5Body : List (BitVec 32) := CODE_mirror5_x6k4.take 4

shrincs_block mir0Sym   := symRun {} mir0Body 0x1000#64 8
-- `noAlias` is required: the static (x0-based) loads must not alias the x10-based hbuf
-- stores; the resulting `.ne` obligations are the same ones the old inline block had.
shrincs_block mir1Sym   := symRun { noAlias := true } mir1Body 0x1000#64 11
shrincs_block mir2PreSym := symRun {} mir2Pre 0x1000#64 5
shrincs_block mir3Sym   := symRun {} mir3Body 0x1000#64 6
shrincs_block mir4Sym   := symRun {} mir4Body 0x1000#64 6
shrincs_block mir5Sym   := symRun {} mir5Body 0x1000#64 6

private theorem mir0Indep : allPcIndep mir0Body = true := rfl
private theorem mir1Indep : allPcIndep mir1Body = true := rfl
private theorem mir2Indep : allPcIndep mir2Pre = true := rfl
private theorem mir3Indep : allPcIndep mir3Body = true := rfl
private theorem mir4Indep : allPcIndep mir4Body = true := rfl
private theorem mir5Indep : allPcIndep mir5Body = true := rfl

private theorem mir0NR : symNR .x6 mir0Sym.res.st = true := by decide +kernel
private theorem mir1NR : symNR .x5 mir1Sym.res.st = true := by decide +kernel
private theorem mir2NR : symNR .x6 mir2PreSym.res.st = true := by decide +kernel
private theorem mir3NR : symNR .x6 mir3Sym.res.st = true := by decide +kernel
private theorem mir4NR : symNR .x6 mir4Sym.res.st = true := by decide +kernel
private theorem mir5NR : symNR .x6 mir5Sym.res.st = true := by decide +kernel

private theorem mir0L : mir0Sym.res.st.regs.get .x6 = .reg .x6 := rfl
private theorem mir1L : mir1Sym.res.st.regs.get .x5 = .reg .x5 := rfl
private theorem mir2L : mir2PreSym.res.st.regs.get .x6 = .reg .x6 := rfl
private theorem mir3L : mir3Sym.res.st.regs.get .x6 = .reg .x6 := rfl

/-- Clobber list of the k4 argument-shuffle body (plus the link register). -/
def mir3Clob : List Reg := [.x6, .x8, .x9, .x18, .x19]

theorem mir3Pres : regFilePreserved mir3Clob mir3Sym.res.st.regs = true := rfl
theorem mir3MemNil : mir3Sym.res.st.mem = [] := rfl

/-- The composed `jal`-result of `mir3_call` preserves everything outside `mir3Clob`. -/
theorem mir3_pres (s : MachineState) (q : Word) :
    RegsPreserved mir3Clob s ((mir3Sym.res.st.toState s q).setReg .x6 q) := by
  intro r hr
  have h6 : r ≠ .x6 := fun h => hr (by subst h; simp [mir3Clob])
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h6)]
  exact SymState.regsPreserved mir3Pres s _ r hr

theorem mir3_mem (s : MachineState) (q : Word) (a : Word) :
    ((mir3Sym.res.st.toState s q).setReg .x6 q).getMem a = s.getMem a := by
  rw [MachineState.getMem_setReg]
  exact SymState.memEq_of_nil mir3MemNil s _ a

/-- Clobber list of the HASH-tail prefix (`li x11; lui x12; addi x12`) plus the link. -/
def mir2PreClob : List Reg := [.x6, .x11, .x12]

theorem mir2PrePres : regFilePreserved mir2PreClob mir2PreSym.res.st.regs = true := rfl
theorem mir2PreMemNil : mir2PreSym.res.st.mem = [] := rfl

theorem mir2Pre_pres (s : MachineState) (q q' : Word) :
    RegsPreserved mir2PreClob s ((mir2PreSym.res.st.toState s q).setReg .x6 q') := by
  intro r hr
  have h6 : r ≠ .x6 := fun h => hr (by subst h; simp [mir2PreClob])
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h6)]
  exact SymState.regsPreserved mir2PrePres s _ r hr

theorem mir2Pre_mem (s : MachineState) (q q' : Word) (a : Word) :
    ((mir2PreSym.res.st.toState s q).setReg .x6 q').getMem a = s.getMem a := by
  rw [MachineState.getMem_setReg]
  exact SymState.memEq_of_nil mir2PreMemNil s _ a

/-- The k4 zero-store body writes no registers (only the external link write). -/
theorem mir4Pres : regFilePreserved [.x6] mir4Sym.res.st.regs = true := rfl

theorem mir4_pres (s : MachineState) (q : Word) :
    RegsPreserved [.x6] s ((mir4Sym.res.st.toState s q).setReg .x6 q) := by
  intro r hr
  have h6 : r ≠ .x6 := fun h => hr (by subst h; simp)
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h6)]
  exact SymState.regsPreserved mir4Pres s _ r hr
private theorem mir4L : mir4Sym.res.st.regs.get .x6 = .reg .x6 := rfl
private theorem mir5L : mir5Sym.res.st.regs.get .x6 = .reg .x6 := rfl

/-! ## 5. Family call lemmas (one per mirror, reused at every site)

Every lemma leaves the symbolic result over the original state `s`; the link register holds
the return address `s.pc + 4`. Callers supply the `fetch` fact via `CodeAt.fetch_at` on the
NEW site word (exactly the `sg_jal` pattern) and discharge alignment/target by `decide`.
Site index / word / offset tables live in `restack_map.json`. The mirror base `mBase` is a
parameter so generic (`HtLeafCode`-style) consumers can pass the certificate at
`baseHnm + delta`; sign-image callers pass the `LayoutSign` certs directly. -/

/-- repeat6 node loads (`ld x12..x17` from `x5`); sites old w507/1197/1301/1461. -/
theorem mir0_call {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror0_x6k6)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hobl : mir0Sym.res.obligs s) :
    Steps image s 8 8 ((mir0Sym.res.st.toState s (s.pc + 4#64)).setReg .x6 (s.pc + 4#64)) := by
  have h := mirCall_x6 mir0Sym mir0Indep mir0NR rfl mir0L hc rfl rfl (by decide)
    s off halign hf htgt (by dsimp only [mir0Sym.res, E.eval]; exact bv_reloc_eq mBase _ _ rfl) hobl
  exact Steps.of_eq h (by decide) (by decide)

/-- repeat9 hbuf copy (x6 scratch, x5 link); sites old w40/68. -/
theorem mir1_call {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror1_x5k9)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x5 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hobl : mir1Sym.res.obligs s) :
    Steps image s 11 11 ((mir1Sym.res.st.toState s (s.pc + 4#64)).setReg .x5 (s.pc + 4#64)) := by
  have h := mirCall_x5 mir1Sym mir1Indep mir1NR rfl mir1L hc rfl rfl (by decide)
    s off halign hf htgt (by dsimp only [mir1Sym.res, E.eval]; exact bv_reloc_eq mBase _ _ rfl) hobl
  exact Steps.of_eq h (by decide) (by decide)

/-- HASH-tail mirror up to (not including) the shared `ecall` at `0x2f6c`;
sites old w50/86/443/1122/1729. The ecall itself stays a single oracle query
(`SimRun.of_hash` at the mirror PC); continue with `mirHashRet`. -/
theorem mir2_hashPre {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror2_x6k4)
    (s : MachineState) (off : BitVec 21)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hobl : mir2PreSym.res.obligs s) :
    Steps image s 4 4 ((mir2PreSym.res.st.toState s (mBase + 12#64)).setReg .x6 (s.pc + 4#64)) := by
  have h := mirHashPre_x6 mir2PreSym mir2Indep mir2NR rfl mir2L hc rfl (by decide)
    s off hf htgt (by dsimp only [mir2PreSym.res, E.eval]; exact bv_reloc_eq mBase _ _ rfl) hobl
  have he : BitVec.ofNat 64 (4 * mir2Pre.length) = 12#64 := rfl
  rw [he] at h
  exact Steps.of_eq h (by decide) (by decide)

/-- The shared `ecall` word of the HASH-tail mirror. -/
theorem mir2_ecall {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror2_x6k4)
    (s : MachineState) (hpc : s.pc = mBase + 12#64) : fetch image s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at hc 3 0x00000073#32 rfl s (by rw [hpc]), decode_ecall]

/-- HASH-tail mirror return: the `jalr x0, 0(x6)` after the ecall. -/
theorem mirHashRet {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror2_x6k4)
    (s : MachineState) (hpc : s.pc = mBase + 16#64) :
    Steps image s 1 1 (s.setPC (s.getReg .x6 &&& ~~~1#64)) :=
  Steps.of_ret_x6 hc 4 rfl s (by rw [hpc])

/-- k4 argument shuffle (`mv x8/x9/x18/x19, x10..x13`); sites old w274/1082. -/
theorem mir3_call {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror3_x6k4)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hobl : mir3Sym.res.obligs s) :
    Steps image s 6 6 ((mir3Sym.res.st.toState s (s.pc + 4#64)).setReg .x6 (s.pc + 4#64)) := by
  have h := mirCall_x6 mir3Sym mir3Indep mir3NR rfl mir3L hc rfl rfl (by decide)
    s off halign hf htgt (by dsimp only [mir3Sym.res, E.eval]; exact bv_reloc_eq mBase _ _ rfl) hobl
  exact Steps.of_eq h (by decide) (by decide)

/-- k4 zero stores (`sd x0, 32..56(x5)`); sites old w434/1116. -/
theorem mir4_call {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror4_x6k4)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hobl : mir4Sym.res.obligs s) :
    Steps image s 6 6 ((mir4Sym.res.st.toState s (s.pc + 4#64)).setReg .x6 (s.pc + 4#64)) := by
  have h := mirCall_x6 mir4Sym mir4Indep mir4NR rfl mir4L hc rfl rfl (by decide)
    s off halign hf htgt (by dsimp only [mir4Sym.res, E.eval]; exact bv_reloc_eq mBase _ _ rfl) hobl
  exact Steps.of_eq h (by decide) (by decide)

/-- k4 mitm store/step (`add x29; sd x14; sub x10; addi x12`); sites old w1010/1053. -/
theorem mir5_call {image : Image} {mBase : Word} (hc : CodeAt image mBase CODE_mirror5_x6k4)
    (s : MachineState) (off : BitVec 21)
    (halign : (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64)
    (hf : fetch image s = some (.base (.JAL .x6 off)))
    (htgt : s.pc + signExtend21 off = mBase)
    (hobl : mir5Sym.res.obligs s) :
    Steps image s 6 6 ((mir5Sym.res.st.toState s (s.pc + 4#64)).setReg .x6 (s.pc + 4#64)) := by
  have h := mirCall_x6 mir5Sym mir5Indep mir5NR rfl mir5L hc rfl rfl (by decide)
    s off halign hf htgt (by dsimp only [mir5Sym.res, E.eval]; exact bv_reloc_eq mBase _ _ rfl) hobl
  exact Steps.of_eq h (by decide) (by decide)

/-! ## 6. `ht_subtree` base return via the shared milli epilogue (`li x5,16; j REST`)

Old base epilogue `ld x1,0(x2); addi x2,x2,16; jalr x0,0(x1)` (3 steps) is now
`li x5,16; j 0x2f10` + `ld x1,0(x2); add x2,x2,x5; jalr x0,0(x1)` (5 steps, `+2`).
The rest body READS `x5`, so the symbolic result is evaluated over `s.setReg .x5 16`:
`x2` gains 16 exactly as in the old inline epilogue, and `x5 := 16` is clobbered
(killed at all four continuations before the next read). The return PC stays masked
(`&&& ~~~1`), matching the callers' symbolic-ra convention. -/

theorem decode_li_x5_16 : decodeInstruction 0x01000293#32 = some (.base (.ADDI .x5 .x0 16#12)) := rfl
theorem decode_j_834 : decodeInstruction 0x0350006f#32 = some (.base (.JAL .x0 0x834#21)) := rfl

theorem Steps.of_li_x5_16 {image : Image} {s : MachineState}
    (hf : fetch image s = some (.base (.ADDI .x5 .x0 16#12))) :
    Steps image s 1 1 ((s.setReg .x5 16#64).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.ADDI .x5 .x0 16#12)) =
      some ((s.setReg .x5 16#64).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.getReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private def mirF16Rest : List (BitVec 32) := [0x00013083#32, 0x00510133#32]

shrincs_block mirF16RestSym := symRun {} mirF16Rest 0x1000#64 4

private theorem mirF16RestIndep : allPcIndep mirF16Rest = true := rfl

theorem mirFrame16 {image : Image}
    (hcJ : CodeAt image 0x26d8#64 [0x01000293#32, 0x0350006f#32])
    (hcR : CodeAt image 0x2f10#64 [0x00013083#32, 0x00510133#32, 0x00008067#32])
    (s : MachineState) (hpc : s.pc = 0x26d8#64)
    (hvalid : accessValid (s.getReg .x2) 8 = true) :
    Steps image s 5 5
      (mirF16RestSym.res.st.toState (s.setReg .x5 16#64)
        (s.getMem (s.getReg .x2) &&& ~~~1#64)) := by
  -- li x5, 16 at 0x26d8
  have hfLi : fetch image s = some (.base (.ADDI .x5 .x0 16#12)) := by
    rw [CodeAt.fetch_at hcJ 0 0x01000293#32 rfl s (by rw [hpc]; decide), decode_li_x5_16]
  have hA : Steps image s 1 1 ((s.setReg .x5 16#64).setPC 0x26dc#64) := by
    have h := Steps.of_li_x5_16 hfLi
    rwa [hpc] at h
  -- j REST at 0x26dc
  have hfJ : fetch image ((s.setReg .x5 16#64).setPC 0x26dc#64) =
      some (.base (.JAL .x0 0x834#21)) := by
    rw [CodeAt.fetch_at hcJ 1 0x0350006f#32 rfl _ rfl, decode_j_834]
  have hB : Steps image ((s.setReg .x5 16#64).setPC 0x26dc#64) 1 1
      ((s.setReg .x5 16#64).setPC 0x2f10#64) := Steps.of_j hfJ
  -- ld x1, 0(x2); add x2, x2, x5 at 0x2f10
  have hrest : CodeAt image 0x2f10#64 mirF16Rest := by
    have hh := CodeAt.sub hcR 0 2 (by decide)
    simpa [mirF16Rest] using hh
  have hx2 : ((s.setReg .x5 16#64).setPC 0x2f10#64).getReg .x2 = s.getReg .x2 := by
    rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x5 .x2 16#64 (by decide)
  have hobls : mirF16RestSym.res.obligs ((s.setReg .x5 16#64).setPC 0x2f10#64) := by
    have hv : accessValid (((s.setReg .x5 16#64).setPC 0x2f10#64).getReg .x2) 8 = true := by
      rw [hx2]; exact hvalid
    show Oblig.all _ _
    simpa only [mirF16RestSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero, List.all_cons, List.all_nil, Bool.and_true] using hv
  have h3 := symRun_reloc mirF16RestSym mirF16RestIndep hrest
    ((s.setReg .x5 16#64).setPC 0x2f10#64) rfl hobls
  -- shared jalr x0, 0(x1) at 0x2f18
  have ht2pc : (mirF16RestSym.res.st.toState ((s.setReg .x5 16#64).setPC 0x2f10#64)
      (mirF16RestSym.res.pc.eval ((s.setReg .x5 16#64).setPC 0x2f10#64) +
        (0x2f10#64 - 0x1000#64))).pc = 0x2f10#64 + BitVec.ofNat 64 (4 * 2) := by
    rw [SymState.toState_pc]; dsimp only [mirF16RestSym.res, E.eval]; decide
  have ht2x1 : (mirF16RestSym.res.st.toState ((s.setReg .x5 16#64).setPC 0x2f10#64)
      (mirF16RestSym.res.pc.eval ((s.setReg .x5 16#64).setPC 0x2f10#64) +
        (0x2f10#64 - 0x1000#64))).getReg .x1 = s.getMem (s.getReg .x2) := by
    rw [SymState.toState_getReg]
    dsimp only [mirF16RestSym.res, RegFile.get, E.eval, Addr.eval]
    simp only [MachineState.getMem_setPC, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne s .x5 .x2 16#64 (by decide),
      MachineState.getMem_setReg, BitVec.add_zero]
  have h4 := Steps.of_ret hcR 2 rfl _ ht2pc
  have hsteps := ((hA.trans hB).trans h3).trans h4
  have hend : (mirF16RestSym.res.st.toState ((s.setReg .x5 16#64).setPC 0x2f10#64)
      (mirF16RestSym.res.pc.eval ((s.setReg .x5 16#64).setPC 0x2f10#64) +
        (0x2f10#64 - 0x1000#64))).setPC
      ((mirF16RestSym.res.st.toState ((s.setReg .x5 16#64).setPC 0x2f10#64)
        (mirF16RestSym.res.pc.eval ((s.setReg .x5 16#64).setPC 0x2f10#64) +
          (0x2f10#64 - 0x1000#64))).getReg .x1 &&& ~~~1#64) =
      mirF16RestSym.res.st.toState (s.setReg .x5 16#64)
        (s.getMem (s.getReg .x2) &&& ~~~1#64) := by
    rw [ht2x1, SymState.toState_setPC, SymState.toState_setPC_base]
  rw [hend] at hsteps
  exact Steps.of_eq hsteps (by decide) (by decide)

end ShrincsGolfCandidate.M167_2832.Machine.SgMirror