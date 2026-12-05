import ShrincsGolfCandidate.V3.SignCommon
import ShrincsGolfCandidate.R2a.Spec

/-!
# Every hash query of the frozen-v3 R2a signer has at most 7 blocks

B1 proved its query bound with a per-instruction requirement table that rejected every `jalr`.
The R2a signer returns from its appended helpers with `jalr zero, 0(ra)`, and the pack uses
`t0`/`t1` as link registers, so this module generalizes that table. A requirement is a list of
atoms `r ∈ ws`:
* inside a subroutine, its link register ranges over the subroutine's return sites;
* before a hash `ECALL`, `a1 ∈ [64, 384, 448]` (one, six or seven blocks);
* before a halt `ECALL`, `t0 = 1`.
`jal rd` writes the literal `pc + 4`, and `jalr` jumps to each value of its link atom. A decidable
check over the whole image shows that every instruction establishes the requirement of every
successor, so every reachable hash query satisfies `q.1 < 7`.
-/

set_option maxRecDepth 8192

namespace ShrincsGolfCandidate.V3.R2aSignQueries
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp Rv SignCommon

/-- A conjunction of register-membership atoms. -/
abbrev Req := List (Reg × List Word)

def Req.holds (s : MachineState) (p : Req) : Prop := ∀ a ∈ p, s.getReg a.1 ∈ a.2

/-- `p` guarantees `r ∈ ws`. -/
def Req.implies (p : Req) (r : Reg) (ws : List Word) : Bool :=
  p.any fun a => decide (a.1 = r) && a.2.all fun v => decide (v ∈ ws)

theorem Req.implies_sound {p : Req} {s : MachineState} {r : Reg} {ws : List Word}
    (h : p.implies r ws = true) (hs : Req.holds s p) : s.getReg r ∈ ws := by
  unfold Req.implies at h
  obtain ⟨a, ha, hh⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hh
  obtain ⟨rfl, hall⟩ := hh
  exact hall _ (hs a ha)

def retPrun : List Word :=
  [0x2660, 0x2670, 0x2680, 0x268c, 0x269c, 0x26a8, 0x26bc, 0x26c8, 0x26dc, 0x26e8, 0x2704, 0x2714,
    0x2724, 0x2734, 0x2748]

def retPput : List Word := [0x2758, 0x2768, 0x2774, 0x277c, 0x2784, 0x2790, 0x27b4, 0x27cc, 0x2820]

private def inRange (pc lo hi : Word) : Bool := decide (lo.toNat ≤ pc.toNat ∧ pc.toNat ≤ hi.toNat)

/-- The distinct requirements (index 0 is the empty requirement). -/
def reqTable : List Req :=
  [[], [(.x11, [64])], [(.x11, [384, 448])], [(.x5, [1])],
    [(.x1, [0x1088])], [(.x1, [0x18ac])], [(.x1, [0x1f2c, 0x1ff8])], [(.x1, [0x1590, 0x1678])],
    [(.x1, [0x16f8, 0x196c])], [(.x1, [0x1de4])], [(.x1, [0x1acc, 0x20c8, 0x21c8])], [(.x1, [0x20ac])],
    [(.x1, [0x20b8])], [(.x1, [0x20b8]), (.x11, [384, 448])],
    [(.x5, retPrun)], [(.x5, retPrun), (.x6, retPput)]]

/-- The requirement class of each instruction boundary of the frozen-v3 signer. -/
def reqClass (pc : Word) : Nat :=
  if pc ∈ ([0x1078, 0x107c, 0x1120, 0x1124, 0x1578, 0x157c, 0x1660, 0x1664,
      0x16e0, 0x16e4, 0x1894, 0x1898, 0x1954, 0x1958, 0x1abc, 0x1ac0,
      0x1dd4, 0x1dd8, 0x1f14, 0x1f18, 0x1fe0, 0x1fe4, 0x21b8, 0x21bc] : List Word) then 1
  else if pc ∈ ([0x20b8, 0x20bc] : List Word) then 2
  else if pc ∈ ([0x129c, 0x12a0, 0x12a8, 0x12ac, 0x2424, 0x2794, 0x2798] : List Word) then 3
  -- appended helpers entered with `jal ra`
  else if inRange pc 0x2428 0x2434 then 4
  -- the salt setup stub (replaces the helper above; entered from `0x1084`, returns to `0x1088`)
  else if inRange pc 0x2894 0x28bc then 4
  else if inRange pc 0x2438 0x2458 then 5
  else if inRange pc 0x245c 0x247c then 6
  else if inRange pc 0x2480 0x24a0 then 7
  else if inRange pc 0x24a4 0x24c4 then 8
  else if inRange pc 0x24f0 0x2510 then 9
  else if inRange pc 0x2514 0x2534 then 10
  else if inRange pc 0x25bc 0x25d0 then 11
  else if pc = 0x25d4 then 12
  else if inRange pc 0x25d8 0x25e4 then 13
  -- the pack: `Prun` links through t0, `Pput` through t1
  else if inRange pc 0x2660 0x2790 then 14
  else if inRange pc 0x279c 0x2854 then 14
  else if inRange pc 0x2858 0x2890 then 15
  else 0

/-- The requirement at each instruction boundary. -/
def requirement (pc : Word) : Req := reqTable.getD (reqClass pc) []

/-- Literal values written by a micro-op: `addi rd, x0, imm` and the link of `jal` / `jalr`. -/
def literalWrite (pc : Word) : Micro → Option (Reg × Word)
  | .alu rd .add (.reg .x0) (.imm w) => some (rd, w)
  | .jal rd _ => some (rd, pc + 4)
  | .jalr rd _ _ => some (rd, pc + 4)
  | _ => none

def writtenReg : Micro → Option Reg
  | .alu rd .. | .load _ rd .. | .jal rd .. | .jalr rd .. => some rd
  | .store .. | .branch .. => none

def establishesAtom (pc : Word) (p : Req) (m : Micro) (a : Reg × List Word) : Bool :=
  if writtenReg m = some a.1 then (literalWrite pc m).any fun v => decide (v.1 = a.1 ∧ v.2 ∈ a.2)
  else p.implies a.1 a.2

def establishes (pc : Word) (p : Req) (m : Micro) (q : Req) : Bool := q.all (establishesAtom pc p m)

/-- The link atom of a register in a requirement. -/
def linkOf (p : Req) (r : Reg) : Option (List Word) := (p.find? fun a => decide (a.1 = r)).map Prod.snd

def checkedMicro (pc : Word) (m : Micro) : Bool :=
  let p := requirement pc
  let check := establishes pc p m
  match m with
  | .jal _ off => check (requirement (pc + off))
  | .jalr _ rs off =>
      match linkOf p rs with
      | some ws => ws.all fun v => check (requirement ((v + off) &&& ~~~1#64))
      | none => false
  | .branch _ _ _ off => check (requirement (pc + off)) && check (requirement (pc + 4))
  | _ => check (requirement (pc + 4))

def safeEcall (pc : Word) : Bool :=
  let p := requirement pc
  p.implies .x5 [1] ||
    (p.implies .x11 [64, 384, 448] && (requirement (pc + 4)).all fun a => p.implies a.1 a.2)

def checkedInstruction (word : BitVec 32) (index : Nat) : Bool :=
  let pc := BitVec.ofNat 64 (0x1000 + 4 * index)
  match decodeInstruction word with
  | some i => if isEcall i then safeEcall pc else (classify i).any (checkedMicro pc)
  | none => false

set_option maxHeartbeats 0 in
theorem allInstructionsChecked :
    Images.signImage.code.zipIdx.all (fun e => checkedInstruction e.1 e.2) = true := by
  decide +kernel

theorem requirement_ne_zero (pc : Word) : ∀ a ∈ requirement pc, a.1 ≠ .x0 := by
  have htab : ∀ r ∈ reqTable, ∀ a ∈ r, a.1 ≠ .x0 := by decide
  intro a ha
  unfold requirement at ha
  rw [List.getD_eq_getElem?_getD] at ha
  cases hc : reqTable[reqClass pc]? with
  | none => rw [hc] at ha; simp at ha
  | some r =>
    rw [hc] at ha
    exact htab r (List.mem_of_getElem? hc) a ha

theorem requirement_entry : requirement 0x1000 = [] := by decide +kernel

attribute [local irreducible] requirement reqClass

private theorem pc_from_index {s : MachineState} (ha : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0) :
    BitVec.ofNat 64 (0x1000 + 4 * ((s.pc.toNat - 0x1000) / 4)) = s.pc := by
  have he : 0x1000 + 4 * ((s.pc.toNat - 0x1000) / 4) = s.pc.toNat := by omega
  rw [he]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt s.pc.isLt)

private theorem checked_of_fetch {s : MachineState} {i : Instruction}
    (hf : fetch Images.signImage s = some i) :
    (i = .base .ECALL ∧ safeEcall s.pc = true) ∨
      ∃ m, classify i = some m ∧ checkedMicro s.pc m = true := by
  unfold fetch at hf
  split at hf
  · rename_i ha
    split at hf
    · rename_i w hw
      let k := (s.pc.toNat - 0x1000) / 4
      have hk : Images.signImage.code[k]? = some w := hw
      have hz : Images.signImage.code.zipIdx[k]? = some (w, k) := by
        simp [List.getElem?_zipIdx, hk]
      have h := List.all_eq_true.mp allInstructionsChecked (w, k) (List.mem_of_getElem? hz)
      change checkedInstruction w k = true at h
      unfold checkedInstruction at h
      rw [hf, pc_from_index ha] at h
      dsimp only at h
      split at h
      · rename_i he
        exact Or.inl ⟨isEcall_eq he, h⟩
      · exact Or.inr (by simpa only [Option.any_eq_true] using h)
    · contradiction
  · contradiction

private theorem setReg_other (s : MachineState) (rd r : Reg) (v : Word) (h : rd ≠ r) :
    (s.setReg rd v).getReg r = s.getReg r := by
  cases rd <;> cases r <;> first | exact rfl | exact False.elim (h rfl)

private theorem literalWrite_sound {m : Micro} {s t : MachineState} {r : Reg} {w : Word}
    (hm : literalWrite s.pc m = some (r, w)) (hs : m.exec s = some t) (hr : r ≠ .x0) :
    t.getReg r = w := by
  cases m with
  | alu rd op a b =>
    cases op <;> cases a <;> cases b <;> simp [literalWrite] at hm
    rename_i reg v
    cases reg <;> simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    rw [MachineState.getReg_setPC, setReg_of_ne _ _ hr]
    simp [Src.eval, BinOp.eval, MachineState.getReg]
  | jal rd off =>
    simp only [literalWrite, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    rw [MachineState.getReg_setPC, setReg_of_ne _ _ hr]
    simp [MachineState.getReg]
  | jalr rd rs off =>
    simp only [literalWrite, Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    rw [MachineState.getReg_setPC, setReg_of_ne _ _ hr]
    simp [MachineState.getReg]
  | load _ _ _ _ | store _ _ _ _ | branch _ _ _ _ => simp [literalWrite] at hm

private theorem unchangedReg {m : Micro} {s t : MachineState} {r : Reg}
    (hm : writtenReg m ≠ some r) (hs : m.exec s = some t) :
    t.getReg r = s.getReg r := by
  cases m with
  | alu rd op a b | jal rd off | jalr rd rs off =>
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    exact setReg_other s rd r _ (fun h => hm (congrArg some h))
  | load kind rd rs off =>
    simp only [Micro.exec] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst t
      exact setReg_other s rd r _ (fun h => hm (congrArg some h))
    · contradiction
  | store kind rs1 rs2 off =>
    simp only [Micro.exec] at hs
    split at hs
    · simp only [Option.some.injEq] at hs
      subst t
      cases kind <;> rfl
    · contradiction
  | branch op rs1 rs2 off =>
    simp only [Micro.exec, Option.some.injEq] at hs
    subst t
    rfl

private theorem establishes_sound {m : Micro} {s t : MachineState} {q : Req}
    (h : establishes s.pc (requirement s.pc) m q = true) (hs : m.exec s = some t)
    (hp : (requirement s.pc).holds s) (hq : ∀ a ∈ q, a.1 ≠ .x0) : q.holds t := by
  intro a ha
  have hc := List.all_eq_true.mp h a ha
  unfold establishesAtom at hc
  split at hc
  · rename_i hw
    cases hlw : literalWrite s.pc m with
    | none => rw [hlw] at hc; simp at hc
    | some v =>
      rw [hlw] at hc
      have hv' : v.1 = a.1 ∧ v.2 ∈ a.2 := by simpa using hc
      obtain ⟨h1, h2⟩ := hv'
      have hl : literalWrite s.pc m = some (a.1, v.2) := by rw [hlw, ← h1]
      rw [literalWrite_sound hl hs (hq a ha)]
      exact h2
  · rename_i hn
    rw [unchangedReg hn hs]
    exact Req.implies_sound hc hp

private theorem micro_preserves {m : Micro} {s t : MachineState}
    (hm : checkedMicro s.pc m = true) (hs : m.exec s = some t)
    (h : (requirement s.pc).holds s) : (requirement t.pc).holds t := by
  have hz (pc : Word) := requirement_ne_zero pc
  cases m with
  | alu _ _ _ _ =>
    have he := hs
    simp only [Micro.exec, Option.some.injEq] at he
    subst t
    exact establishes_sound hm hs h (hz _)
  | jal rd off =>
    have he := hs
    simp only [Micro.exec, Option.some.injEq] at he
    subst t
    exact establishes_sound hm hs h (hz _)
  | jalr rd rs off =>
    have he := hs
    simp only [Micro.exec, Option.some.injEq] at he
    subst t
    simp only [checkedMicro] at hm
    split at hm
    · rename_i ws hws
      unfold linkOf at hws
      cases hfind : List.find? (fun a : Reg × List Word => decide (a.1 = rs)) (requirement s.pc) with
      | none => rw [hfind] at hws; simp at hws
      | some a =>
        rw [hfind] at hws
        have hae : a.2 = ws := by simpa using hws
        have hmem := List.mem_of_find?_eq_some hfind
        have hreg := List.find?_some hfind
        simp only [decide_eq_true_eq] at hreg
        have hv : s.getReg rs ∈ ws := by
          rw [← hae, ← hreg]
          exact h a hmem
        have hc := List.all_eq_true.mp hm _ hv
        change (requirement ((s.getReg rs + off) &&& ~~~1#64)).holds _
        exact establishes_sound hc hs h (hz _)
    · contradiction
  | store _ _ _ _ | load _ _ _ _ =>
    have hs' := hs
    simp only [Micro.exec] at hs'
    split at hs'
    · simp only [Option.some.injEq] at hs'
      subst t
      exact establishes_sound hm hs h (hz _)
    · contradiction
  | branch op a b off =>
    have hs' := hs
    simp only [Micro.exec, Option.some.injEq] at hs'
    subst t
    simp only [checkedMicro, Bool.and_eq_true] at hm
    change (requirement (if op.eval (s.getReg a) (s.getReg b) then s.pc + off else s.pc + 4)).holds _
    split
    · rename_i ht
      exact establishes_sound hm.1 (by simpa only [ht, if_true] using hs) h (hz _)
    · rename_i ht
      exact establishes_sound hm.2 (by simpa only [ht, Bool.false_eq_true, if_false] using hs) h (hz _)

theorem bounded_execute (fuel : Nat) (s : MachineState)
    (h : (requirement s.pc).holds s) :
    R2a.Spec.AllQueriesBounded (execute Images.signImage fuel s) := by
  induction fuel generalizing s with
  | zero => exact R2a.Spec.allQueriesBounded_pure _
  | succ fuel ih =>
    cases hf : fetch Images.signImage s with
    | none => simp only [execute, hf]; exact R2a.Spec.allQueriesBounded_pure _
    | some i =>
      rcases checked_of_fetch hf with ⟨rfl, he⟩ | ⟨m, hm, hc⟩
      · by_cases hr : s.getReg .x5 = 0#64
        · by_cases hv : hashArgumentsValid s = true
          · rw [Rv.execute_hash fuel hf hr hv]
            change R2a.Spec.AllQueriesBounded (R2a.Spec.queryH (hashInput s) >>= _)
            apply R2a.Spec.allQueriesBounded_bind
            · change (hashInput s).1 < 7 ∧ ∀ y : BitVec 256, True
              refine ⟨?_, fun _ => trivial⟩
              simp only [safeEcall, Bool.or_eq_true, Bool.and_eq_true] at he
              rcases he with he | ⟨he, _⟩
              · exfalso
                have heq := Req.implies_sound he h
                rw [hr] at heq
                revert heq
                decide
              · have hx := Req.implies_sound he h
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with hx | hx | hx <;> simp [hashInput, hx]
            · intro answer
              have ha : (requirement (writeHash s answer).pc).holds (writeHash s answer) := by
                change (requirement (s.pc + 4)).holds _
                simp only [safeEcall, Bool.or_eq_true, Bool.and_eq_true] at he
                rcases he with he | ⟨_, hnext⟩
                · exfalso
                  have heq := Req.implies_sound he h
                  rw [hr] at heq
                  revert heq
                  decide
                · intro a ha
                  have hi := List.all_eq_true.mp hnext a ha
                  rw [writeHash_getReg]
                  exact Req.implies_sound hi h
              rw [map_eq_bind_pure_comp]
              exact R2a.Spec.allQueriesBounded_bind (ih _ ha) (fun _ => R2a.Spec.allQueriesBounded_pure _)
          · simp [execute, hf, hr, hv, R2a.Spec.allQueriesBounded_pure]
        · by_cases hh : s.getReg .x5 = 1#64 <;> simp [execute, hf, hr, hh, R2a.Spec.allQueriesBounded_pure]
      · cases hs : ordinaryStep s i with
        | none =>
          cases i with
          | base b => cases b <;> simp_all [classify, execute, R2a.Spec.allQueriesBounded_pure]
          | word op rd a b => simp [execute, hf, hs, R2a.Spec.allQueriesBounded_pure]
          | sraiw rd a sh => simp [execute, hf, hs, R2a.Spec.allQueriesBounded_pure]
        | some t =>
          rw [execute_ordinary fuel hf hs, map_eq_bind_pure_comp]
          rw [classify_sound hm] at hs
          exact R2a.Spec.allQueriesBounded_bind (ih t (micro_preserves hc hs h))
            (fun _ => R2a.Spec.allQueriesBounded_pure _)

/-- Every hash query issued by the frozen-v3 R2a signer has at most seven blocks. -/
theorem sign_queries_bounded (input : Input Images.submission.sizes .sign) :
    R2a.Spec.AllQueriesBounded (Images.submission.run .sign input) := by
  apply R2a.Spec.allQueriesBounded_bind
  · apply bounded_execute
    rcases input with ⟨sk, msg⟩
    rw [(initialSignInput sk msg).1]
    intro a ha
    rw [requirement_entry] at ha
    simp at ha
  · intro _
    exact R2a.Spec.allQueriesBounded_pure _

end ShrincsGolfCandidate.V3.R2aSignQueries

#print axioms ShrincsGolfCandidate.V3.R2aSignQueries.sign_queries_bounded
