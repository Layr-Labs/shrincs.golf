-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v3): keygen chains share one header per loop body; x21, x24 and x17 carry from chain to chain.
import ShrincsGolfCandidate.Match.Machine.FoldKg

/-! Keygen-only generation body with two shared chain headers.

Each chain is a `jal x4` to a shared header followed by its end code. The header loads the
three start words from `x21` and steps `x21` by 24. It takes the field header from `x24` and
steps `x24` by `x31 = 2^28`. It sets the count and the loop source, runs the ordinary or
absorbing loop, and returns with `jalr x0,0(x4)`. An absorbing chain steps the table pointer
in `x17` by 340 from where the previous chain left it. One `addi x17,x23,-172` before the
first absorbing chain starts it. The shared definitions in `FoldRun` are unchanged. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Image} {base : Word} {tab : Nat}

/-! ### Runs are deterministic -/

theorem steps_det3 {s t t' : MachineState} {k c c' : Nat}
    (h : Steps image s k c t) (h' : Steps image s k c' t') : t = t' := by
  induction h generalizing c' t' with
  | refl => cases h'; rfl
  | step hf hs _ ih =>
    cases h' with
    | step hf' hs' tail' =>
      rw [hf] at hf'
      cases hf'
      rw [hs] at hs'
      cases hs'
      exact ih tail'

/-! ### Chain walks that also report the table pointer -/

/-- `RunChainBase` with the exit value of `x17` for an absorbing chain. -/
def RunChainX17 (tab : Nat) (image : Image) (base : Word) (l : Fin 4) (c : Nat) : Prop :=
  ∀ {tree lf : Nat} {v : S54F.Table}, lf < 1024 → c < (row91 l).size →
    ∀ (n st : Nat), st + n = (row91 l).top c →
    ∀ {s : MachineState} {x : Node}, BuffersBase tab l tree c v s → WalkAtBase tab base l lf c st n x s →
    SimRun image s ((row91 l).walkM (address tree lf) v c n st x) (stepsPer (plainAt l c)*n)
      fun t w k => t.pc = exitPC base (plainAt l c) ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c)*n,cyclesPer (plainAt l c)*n,n,n⟩ ∧
        ((row91 l).plain ≤ c → t.getReg .x17 = pointerBase tab l c 0)

theorem run_chain_x17 (l : Fin 4) (c : Nat)
    (valid : Site tab l) (link : CodeAt image base (loopCode (plainAt l c))) :
    RunChainX17 tab image base l c := by
  intro tree lf v hlo hc n st height s x b h
  have code := loopAt link
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    refine (SimRun.of_steps_val (fun _ : Nat => x) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    refine ⟨h.pc,h.regs,⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩,by simp,fun hp => ?_⟩
    have src := h.src
    rw [if_neg (by omega)] at src
    exact src
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step_base l valid code hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep valid ht.2.1) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by rw [Nat.mul_succ,Nat.add_comm]) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,rfl⟩,_,⟨w,⟨pu,nu,f2,rfl,p17⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    refine ⟨pu,nu,f1.trans f2,?_,p17⟩
    simp only [ExecCost.add,Nat.mul_succ,Nat.add_comm 1]
    rw [Nat.add_comm (stepsPer _), Nat.add_comm (cyclesPer _)]

/-! ### Chain invariant

Between chains `x21` points at the next start triple and `x24` holds the next field header.
`fix3` puts back the values `GenAtBase` expects, so its lemmas apply unchanged. -/

theorem plain3 : (row91 3).plain = 13 := rfl
theorem size3 : (row91 3).size = 22 := rfl

def fix3 (src lf : Nat) (s : MachineState) : MachineState :=
  (s.setReg .x21 (BitVec.ofNat 64 src)).setReg .x24
    ((BitVec.ofNat 64 (3 : Fin 4).val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16))

structure GenAt3 (tab tree lf src dst : Nat) (x : S54F.Sends) (c : Nat) (v : S54F.Table)
    (s : MachineState) : Prop where
  gen : GenAtBase tab 3 tree lf src dst x c v (fix3 src lf s)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (src+24*c)
  x24 : s.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf c 0 0
  x31 : s.getReg .x31 = 0x10000000#64
  x17 : (row91 3).plain < c → s.getReg .x17 = pointerBase tab 3 (c-1) 0

theorem fix3_reg {src lf : Nat} {s : MachineState} {r : Reg} (h21 : r ≠ .x21) (h24 : r ≠ .x24) :
    (fix3 src lf s).getReg r = s.getReg r := by
  unfold fix3
  rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h24),
    MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h21)]

theorem fix3_mem {src lf : Nat} {s : MachineState} (a : Word) :
    (fix3 src lf s).getMem a = s.getMem a := rfl

/-- Registers outside `clob` agree after `fix3` on both sides. -/
theorem fix3_regs {src lf : Nat} {s t : MachineState} {clob : List Reg}
    (h : RegsPreserved (.x21 :: .x24 :: clob) s t) :
    RegsPreserved clob (fix3 src lf s) (fix3 src lf t) := by
  intro r hr
  by_cases e21 : r = .x21
  · subst e21; rfl
  by_cases e24 : r = .x24
  · subst e24; rfl
  rw [fix3_reg e21 e24,fix3_reg e21 e24]
  exact h r (by simp [e21,e24,hr])

/-- `GenAtBase` only reads registers and memory. -/
theorem GenAtBase.congr3 {l : Fin 4} {tree lf src dst c : Nat} {x : S54F.Sends}
    {v : S54F.Table} {s t : MachineState} (g : GenAtBase tab l tree lf src dst x c v s)
    (hr : ∀ r, r ≠ .x4 → t.getReg r = s.getReg r) (m : ∀ a, t.getMem a = s.getMem a) :
    GenAtBase tab l tree lf src dst x c v t := by
  have node (a : Word) (y : Node) (h : NodeAt s a y) : NodeAt t a y := by
    unfold NodeAt at *
    rw [m,m,m]; exact h
  refine ⟨fun i hi => node _ _ (g.inputs i hi),?_,fun i hi => (m _).trans (g.zeros i hi),
    fun i hi => node _ _ (g.outs i hi),
    (hr _ (by decide)).trans g.x5,(hr _ (by decide)).trans g.x9,(hr _ (by decide)).trans g.x11,
    (hr _ (by decide)).trans g.x12,(hr _ (by decide)).trans g.x21,(hr _ (by decide)).trans g.x22,
    (hr _ (by decide)).trans g.x23,(hr _ (by decide)).trans g.x24,(hr _ (by decide)).trans g.x25,
    (hr _ (by decide)).trans g.x26,(hr _ (by decide)).trans g.x27⟩
  have h := g.bufs
  refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
    fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
  intro i hi
  have p := h.pairs i hi
  refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
  · intro a
    exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
  · intro a
    exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩

/-- Buffers only read memory. -/
theorem bufs_mem {l : Fin 4} {tree c : Nat} {v : S54F.Table} {s t : MachineState}
    (h : BuffersBase tab l tree c v s) (m : ∀ a, t.getMem a = s.getMem a) :
    BuffersBase tab l tree c v t := by
  refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
    fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
  intro i hi
  have p := h.pairs i hi
  refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
  · intro a
    exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
  · intro a
    exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩

/-- End writes only read and write memory. -/
theorem saved_mem {dst c : Nat} {r : S54F.Row} {u t u' t' : MachineState} {x : Node}
    (h : Saved dst r c u t x) (mu : ∀ a, u'.getMem a = u.getMem a)
    (mt : ∀ a, t'.getMem a = t.getMem a) : Saved dst r c u' t' x := by
  unfold Saved at *
  split
  next e =>
    rw [if_pos e] at h
    refine ⟨fun a h1 h2 h3 => (mt a).trans ((h.mem a h1 h2 h3).trans (mu a).symm),?_,?_⟩
    · have low := h.low
      unfold lowAt at low ⊢
      rw [mt,mt]; exact low
    · rw [mt,mu]; exact h.bits
  next e =>
    rw [if_neg e] at h
    refine ⟨fun a ha => (mt a).trans ((h.mem a ha).trans (mu a).symm),?_⟩
    have node := h.node
    unfold NodeAt at node ⊢
    rw [mt,mt,mt]; exact node

theorem fix3_setReg {src lf : Nat} {s : MachineState} {q : Reg} (a : Word) (r : Reg)
    (hr : r ≠ q) : (fix3 src lf (s.setReg q a)).getReg r = (fix3 src lf s).getReg r := by
  by_cases e21 : r = .x21
  · subst e21; unfold fix3
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide),
      MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide)]
  by_cases e24 : r = .x24
  · subst e24; unfold fix3
    rw [MachineState.getReg_setReg_eq (by decide),MachineState.getReg_setReg_eq (by decide)]
  rw [fix3_reg e21 e24,fix3_reg e21 e24,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]

/-- Any frame carries over to the fixed states. -/
theorem fix3_frame {src lf : Nat} {s t : MachineState} {clob : List Reg}
    (h : RegsPreserved clob s t) : RegsPreserved clob (fix3 src lf s) (fix3 src lf t) := by
  intro r hr
  by_cases e21 : r = .x21
  · subst e21; rfl
  by_cases e24 : r = .x24
  · subst e24; rfl
  rw [fix3_reg e21 e24,fix3_reg e21 e24]
  exact h r hr

theorem hdr3_zero (lf : Nat) (hlo : lf < 1024) :
    (BitVec.ofNat 64 (3 : Fin 4).val <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) =
      packHdr0 0 KIND_F_HT 3 lf 0 0 0 := by
  have h := packHdr0_fHt 3 lf 0 (by decide) (by omega) (by omega)
  rw [show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 from rfl,BitVec.or_zero] at h
  exact h

theorem hdr3_succ (lf c : Nat) (hc : c + 1 < 32) :
    packHdr0 0 KIND_F_HT 3 lf c 0 0 + 0x10000000#64 = packHdr0 0 KIND_F_HT 3 lf (c+1) 0 0 := by
  unfold packHdr0
  rw [show (0x10000000#64 : BitVec 64) = BitVec.ofNat 64 268435456 from rfl,bv_ofNat_add]
  refine congrArg _ ?_
  have h2 : c % 32 = c := Nat.mod_eq_of_lt (by omega)
  have h3 : (c+1) % 32 = c+1 := Nat.mod_eq_of_lt hc
  rw [h2,h3]
  omega

/-- The chain invariant at the first chain. -/
theorem GenAt3.start {tree lf src dst : Nat} {x : S54F.Sends} {s : MachineState} (hlo : lf < 1024)
    (g : GenAtBase tab 3 tree lf src dst x 0 (fun _ _ => 0) s)
    (x31 : s.getReg .x31 = 0x10000000#64) : GenAt3 tab tree lf src dst x 0 (fun _ _ => 0) s := by
  refine ⟨g.congr3 ?_ (fun _ => rfl),by rw [g.x21]; rfl,by rw [g.x24,hdr3_zero lf hlo],x31,
    fun h => absurd h (by decide)⟩
  intro r _
  by_cases e21 : r = .x21
  · subst e21
    unfold fix3
    rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide),MachineState.getReg_setReg_eq (by decide),
      g.x21]
  by_cases e24 : r = .x24
  · subst e24
    unfold fix3
    rw [MachineState.getReg_setReg_eq (by decide),g.x24]
  exact fix3_reg e21 e24

/-! ### Code -/

/-- Shared header: the three start loads, the source step, the count, the field header, the next
header and the loop source. -/
def hdrHead (p : Bool) : List (BitVec 32) :=
  [0x000abe03#32,0x008abe83#32,0x010abf03#32,0x018a8a93#32,0x02a00813#32,0x000c0693#32,
   0x01fc0c33#32,if p then 0x000d0513#32 else 0x15488893#32]
def kgHdr (p : Bool) := hdrHead p ++ (loopCode p ++ kgRet)

def kgLeaf3 : Word := 0x1604#64
def kgTarget3 (p : Bool) : Word := if p then 0x180c#64 else 0x1878#64

/-- `addi x17,x23,-172` before the first absorbing chain. -/
def pre3 (c : Nat) : List (BitVec 32) := if c = 13 then [0xf54b8893#32] else []

def kgSkip3 : Nat → Nat
  | 0 => 0
  | c+1 => kgSkip3 c + ((pre3 c).length + 1 + (endCode (row91 3) c).length)

def kgSite3 (c : Nat) : Word :=
  kgLeaf3 + BitVec.ofNat 64 (4*kgSkip3 c) + BitVec.ofNat 64 (4*(pre3 c).length)
def kgDelta3 (c : Nat) := (kgTarget3 (plainAt 3 c) - kgSite3 c).toNat % 2^21
def kgCall3 (c : Nat) := jalX4 (kgDelta3 c)
def piece3 (c : Nat) := pre3 c ++ ([kgCall3 c] ++ endCode (row91 3) c)
def codePrefix3 : Nat → List (BitVec 32)
  | 0 => []
  | c+1 => codePrefix3 c ++ piece3 c
def leafCode3 := codePrefix3 (row91 3).size

theorem prefix_len3 (c : Nat) : (codePrefix3 c).length = kgSkip3 c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [codePrefix3,piece3,List.length_append,ih,kgSkip3,List.length_cons,List.length_nil]
    omega

theorem site_eq3 (c : Nat) : next (next kgLeaf3 (codePrefix3 c)) (pre3 c) = kgSite3 c := by
  rw [next,next,prefix_len3]; rfl

theorem hdr_len (p : Bool) : (hdrHead p).length = 8 := by
  cases p <;> rfl

def KgCallOK3 (c : Nat) : Prop :=
  isCallX4 (kgCall3 c) (BitVec.ofNat 21 (kgDelta3 c)) = true ∧
  kgSite3 c + signExtend21 (BitVec.ofNat 21 (kgDelta3 c)) = kgTarget3 (plainAt 3 c) ∧
  (kgSite3 c + 4#64) &&& ~~~1#64 = kgSite3 c + 4#64

instance (c : Nat) : Decidable (KgCallOK3 c) := by unfold KgCallOK3; infer_instance

theorem kg_checked3 (c : Nat) (hc : c < 22) : KgCallOK3 c := by
  have all : ∀ b : Fin 22, KgCallOK3 b.val := by decide +kernel
  exact all ⟨c,hc⟩

def hdrResult (p : Bool) : Result :=
  let a := location .x21 0
  let b := location .x21 8
  let d := location .x21 16
  let rs := ((RegFile.init.set .x28 a.toE.ld).set .x29 b.toE.ld).set .x30 d.toE.ld
  let rs := (((rs.set .x21 (addC (.reg .x21) 24#64)).set .x16 (.c 42#64)).set .x13 (.reg .x24)).set
    .x24 (.bin .add (.reg .x24) (.reg .x31))
  let rs := if p then rs.set .x10 (.reg .x26) else rs.set .x17 (addC (.reg .x17) 340#64)
  ⟨⟨rs,[],[.valid d 8,.valid b 8,.valid a 8]⟩,.c (0x1000#64 + BitVec.ofNat 64 32),.fuel,8,8⟩

def preResult : Result :=
  ⟨⟨RegFile.init.set .x17 (addC (.reg .x23) 0xffffffffffffff54#64),[],[]⟩,.c 0x1004#64,.fuel,1,1⟩

section
set_option Elab.async false
set_option maxHeartbeats 850000

theorem hdr_checked (p : Bool) :
    symRun {} (hdrHead p) 0x1000#64 8 = some (hdrResult p) ∧ allPcIndep (hdrHead p) = true := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem pre_checked :
    symRun {} [0xf54b8893#32] 0x1000#64 1 = some preResult ∧ allPcIndep [0xf54b8893#32] = true :=
  ⟨rfl,rfl⟩
end

private theorem call_step3 {a : MachineState} {imm : BitVec 21}
    (hf : fetch image a = some (.base (.JAL .x4 imm))) :
    Steps image a 1 1 ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
  have hs : ordinaryStep a (.base (.JAL .x4 imm)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem return_step3 {s : MachineState} (link : CodeAt image base kgRet)
    (h : s.pc = base) : Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

private theorem call_regs3 (s : MachineState) (a p : Word) :
    RegsPreserved [.x4] s ((s.setReg .x4 a).setPC p) := by
  intro r h
  rw [MachineState.getReg_setPC]
  exact x4_regs s a r h

private theorem not_mem_of_sub {r : Reg} {l m : List Reg} (hl : ∀ q ∈ l, q ∈ m)
    (hr : r ∉ m) : r ∉ l := fun hm => hr (hl r hm)

/-! ### The table pointer, the call and the header -/

theorem pre_run3 {tree lf src dst c : Nat} {s : MachineState} {x : S54F.Sends} {v : S54F.Table}
    (h : GenAt3 tab tree lf src dst x c v s) (link : CodeAt image base (pre3 c))
    (pc : s.pc = base) :
    ∃ u, Steps image s (pre3 c).length (pre3 c).length u ∧ u.pc = next base (pre3 c) ∧
      RegsPreserved [.x17] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      ((row91 3).plain ≤ c → u.getReg .x17 + 340#64 = pointerBase tab 3 c 42) := by
  by_cases e : c = 13
  · subst e
    have run := symRun_reloc pre_checked.1 pre_checked.2 link s pc trivial
    refine ⟨_,run,?_,SymState.regsPreserved rfl s _,fun _ => rfl,fun _ => ?_⟩
    · rw [next]; exact bv_reloc_eq base _ _ rfl
    · have x23 : s.getReg .x23 = BitVec.ofNat 64 tab :=
        (fix3_reg (src := src) (lf := lf) (by decide) (by decide)).symm.trans h.gen.x23
      change s.getReg .x23 + 0xffffffffffffff54#64 + 340#64 = _
      rw [x23,BitVec.add_assoc,
        show (0xffffffffffffff54#64 + 340#64 : Word) = BitVec.ofNat 64 168 from rfl,bv_ofNat_add]
      rfl
  · have pe : pre3 c = [] := if_neg e
    rw [pe]
    refine ⟨s,Steps.refl s,?_,RegsPreserved.refl _ _,fun _ => rfl,fun hp => ?_⟩
    · rw [pc,next]; simp
    · rw [plain3] at hp
      rw [h.x17 (by rw [plain3]; omega)]
      unfold pointerBase tabOffset
      rw [plain3,show htW ((3 : Fin 4) : Nat)*4 = 172 from rfl,
        show (340#64 : Word) = BitVec.ofNat 64 340 from rfl,bv_ofNat_add]
      refine congrArg (BitVec.ofNat 64) ?_
      have : c - 1 - 13 + 1 = c - 13 := by omega
      rw [← this]
      ring

theorem begin_run3 {tree lf src dst c : Nat} {s : MachineState}
    {x : S54F.Sends} {v : S54F.Table} (space : Space src dst)
    (hc : c < (row91 3).size) (h : GenAt3 tab tree lf src dst x c v s)
    (link : CodeAt image base (pre3 c)) (pc : s.pc = base)
    (site : next base (pre3 c) = kgSite3 c) (call : CodeAt image (kgSite3 c) [kgCall3 c])
    (head : CodeAt image (kgTarget3 (plainAt 3 c)) (hdrHead (plainAt 3 c))) :
    ∃ t, Steps image s (9+(pre3 c).length) (9+(pre3 c).length) t ∧
      WalkAtBase tab (next (kgTarget3 (plainAt 3 c)) (hdrHead (plainAt 3 c))) 3 lf c 0
        ((row91 3).top c) (x c) t ∧
      RegsPreserved (.x21 :: .x24 :: walkRegs) (s.setReg .x4 (kgSite3 c + 4#64)) t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+24*(c+1)) ∧
      t.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf (c+1) 0 0 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := hc
  have top : (row91 3).top c = 42 := by
    change 43 - (if c < 0 then 1 else 0) - 1 = 42
    rw [if_neg (by omega)]
  -- the table pointer
  obtain ⟨u1,st1,p1,r1,m1,q1⟩ := pre_run3 h link pc
  rw [site] at p1
  -- the call
  obtain ⟨isc,tgt,_⟩ := kg_checked3 c cl
  have hf : fetch image u1 = some (.base (.JAL .x4 (BitVec.ofNat 21 (kgDelta3 c)))) :=
    (CodeAt.fetch_at call 0 (kgCall3 c) rfl u1 (by rw [p1]; simp)).trans (isCallX4_eq _ _ isc)
  have st2 := call_step3 hf
  rw [p1,tgt] at st2
  generalize hu2 : (u1.setReg .x4 (kgSite3 c + 4#64)).setPC (kgTarget3 (plainAt 3 c)) = u2 at st2
  have p2 : u2.pc = kgTarget3 (plainAt 3 c) := by rw [← hu2]; rfl
  have r2 : RegsPreserved [.x4] u1 u2 := by rw [← hu2]; exact call_regs3 u1 _ _
  have a2 : u2.getReg .x4 = kgSite3 c + 4#64 := by
    rw [← hu2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  have m2 : ∀ a, u2.getMem a = u1.getMem a := by rw [← hu2]; exact fun _ => rfl
  have keep2 (r : Reg) (a : r ≠ .x4) (b : r ≠ .x17) : u2.getReg r = s.getReg r :=
    (r2 r (by simpa using a)).trans (r1 r (by simpa using b))
  have fx (r : Reg) (a : r ≠ .x21) (b : r ≠ .x24) : s.getReg r = (fix3 src lf s).getReg r :=
    (fix3_reg a b).symm
  have x21 : u2.getReg .x21 = BitVec.ofNat 64 (src+24*c) :=
    (keep2 _ (by decide) (by decide)).trans h.x21
  have addr (a : Nat) : (location .x21 a).eval u2 = BitVec.ofNat 64 (src+24*c+a) := by
    change u2.getReg .x21 + _ = _
    rw [x21]; exact bv_ofNat_add _ _
  -- the header
  obtain ⟨sym3,ind3⟩ := hdr_checked (plainAt 3 c)
  have st3 := symRun_reloc sym3 ind3 head u2 p2 (by
    simp only [Result.obligs,hdrResult,Oblig.all,Oblig.holds,addr]
    have := space.src8
    have := space.srcHi
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu3 : (hdrResult (plainAt 3 c)).st.toState u2
    ((hdrResult (plainAt 3 c)).pc.eval u2 + (kgTarget3 (plainAt 3 c)-0x1000#64)) = u3 at st3
  have p3 : u3.pc = next (kgTarget3 (plainAt 3 c)) (hdrHead (plainAt 3 c)) := by
    rw [← hu3,next,hdr_len]; exact bv_reloc_eq _ _ _ rfl
  have r3 : RegsPreserved [.x10,.x13,.x16,.x17,.x21,.x24,.x28,.x29,.x30] u2 u3 := by
    rw [← hu3]; unfold hdrResult
    split <;> exact SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := by rw [← hu3]; exact fun _ => rfl
  have k3 : u3.getReg .x16 = 42#64 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h13 : u3.getReg .x13 = u2.getReg .x24 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h21 : u3.getReg .x21 = u2.getReg .x21 + 24#64 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h24 : u3.getReg .x24 = u2.getReg .x24 + u2.getReg .x31 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> rfl
  have s10 : plainAt 3 c = true → u3.getReg .x10 = u2.getReg .x26 := by
    intro hp
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,hp,if_true,RegFile.get,RegFile.set]
    rfl
  have s17 : plainAt 3 c = false → u3.getReg .x17 = u2.getReg .x17 + 340#64 := by
    intro hp
    rw [← hu3]
    simp only [SymState.toState_getReg,hdrResult,hp,Bool.false_eq_true,if_false,RegFile.get,
      RegFile.set]
    rfl
  have n3 : NodeRegs u3 .x28 .x29 .x30 (x c) := by
    have inp : NodeAt u2 (BitVec.ofNat 64 (src+24*c)) (x c) := by
      have i0 : NodeAt s (BitVec.ofNat 64 (src+24*c)) (x c) := h.gen.inputs c hc
      unfold NodeAt at i0 ⊢
      rw [m2,m2,m2,m1,m1,m1]
      exact i0
    rw [NodeAt,bv_ofNat_add,bv_ofNat_add] at inp
    rw [← hu3]
    unfold NodeRegs
    simp only [SymState.toState_getReg,hdrResult,RegFile.get,RegFile.set]
    split <;> simp only [E.eval,Addr.toE_eval,addr,Nat.add_zero] <;> exact inp
  refine ⟨u3,(((st1.trans st2).trans st3).of_eq ?_ ?_),⟨?_,n3,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · simp only [hdrResult]; omega
  · simp only [hdrResult]; omega
  · rw [loopPC,if_neg (by omega)]; exact p3
  · rw [r3 _ (by decide),keep2 _ (by decide) (by decide),fx _ (by decide) (by decide)]
    exact h.gen.x5
  · rw [r3 _ (by decide),keep2 _ (by decide) (by decide),fx _ (by decide) (by decide)]
    exact h.gen.x11
  · rw [r3 _ (by decide),keep2 _ (by decide) (by decide),fx _ (by decide) (by decide)]
    exact h.gen.x12
  · rw [h13,keep2 _ (by decide) (by decide),h.x24]
    rfl
  · rw [k3,top]
  · rw [r3 _ (by decide),keep2 _ (by decide) (by decide),fx _ (by decide) (by decide)]
    exact h.gen.x25
  · rw [r3 _ (by decide),keep2 _ (by decide) (by decide),fx _ (by decide) (by decide)]
    exact h.gen.x27
  · split
    next plain =>
      rw [s10 (decide_eq_true plain),keep2 _ (by decide) (by decide),fx _ (by decide) (by decide)]
      exact h.gen.x26
    next abs =>
      have hp : plainAt 3 c = false := decide_eq_false abs
      rw [s17 hp,r2 _ (by decide),top]
      exact q1 (by omega)
  · intro r hr
    by_cases e : r = .x4
    · subst e
      rw [r3 _ (by decide),a2,MachineState.getReg_setReg_eq (by decide)]
    · rw [r3 r (not_mem_of_sub (by decide) hr),r2 r (by simpa using e),
        r1 r (not_mem_of_sub (m := .x21 :: .x24 :: walkRegs) (by decide) hr),
        MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
  · rw [h21,x21,show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by ring)
  · rw [h24,keep2 _ (by decide) (by decide),keep2 _ (by decide) (by decide),h.x24,h.x31]
    exact hdr3_succ lf c (by omega)
  · intro a
    rw [m3,m2,m1]

/-! ### End code keeps the table pointer -/

section
set_option Elab.async false
set_option maxHeartbeats 850000

private theorem pair_checked3 (i h : Nat) (hi : i < 10) (hh : h ≤ 1) : PairChecked i h := by
  interval_cases i <;> interval_cases h <;> exact ⟨rfl,rfl⟩
end

/-- The end code of a chain leaves `x17` alone. -/
theorem end_keeps3 {src dst c : Nat} {u t : MachineState} (space : Space src dst)
    (hc : c < (row91 3).size)
    (link : CodeAt image base (endCode (row91 3) c)) (pc : u.pc = base)
    (x9 : u.getReg .x9 = BitVec.ofNat 64 dst) (x22 : u.getReg .x22 = 0x3600#64)
    (run : Steps image u (endCode (row91 3) c).length (endCode (row91 3) c).length t) :
    t.getReg .x17 = u.getReg .x17 := by
  have := (row91 3).shape.1
  unfold S54F.Row.size at hc
  dsimp only [endCode] at link run
  by_cases early : c < (row91 3).plain+6
  · rw [if_pos early] at link run
    let i := pairIndex (row91 3) c
    let h := memberIndex (row91 3) c
    have hi : i < 10 := by unfold i pairIndex; split <;> omega
    have hh : h ≤ 1 := by unfold h memberIndex; split <;> omega
    obtain ⟨sym,ind⟩ := pair_checked3 i h hi hh
    have addr (a : Nat) : (location .x22 a).eval u = BitVec.ofNat 64 (0x3600+a) := by
      change u.getReg .x22 + _ = _
      rw [x22]; exact bv_ofNat_add _ _
    have x0 := addr (72*i)
    have x1 := addr (72*i+40+16*h)
    have x2 := addr (72*i+48+16*h)
    rw [← Nat.add_assoc,← Nat.add_assoc] at x1 x2
    have ob : (pairResult i h (pairPC h)).obligs u := by
      simp only [Result.obligs,pairResult,Oblig.all,Oblig.holds,addr]
      repeat' first | constructor | exact ofNat_valid (by omega) (by omega)
    have run2 := symRun_reloc sym ind link u pc ob
    have len : (pairCode i h).length = 4+2*h := by interval_cases h <;> rfl
    rw [len] at run
    rw [steps_det3 run run2]
    have keep : RegsPreserved [.x6,.x30] u ((pairResult i h (pairPC h)).st.toState u
        ((pairResult i h (pairPC h)).pc.eval u + (base-0x1000#64))) := by
      interval_cases h <;> exact SymState.regsPreserved rfl u _
    exact keep .x17 (by decide)
  · rw [if_neg early] at link run
    let i := c-((row91 3).plain+6)
    have hi : i < 3 := by unfold i; omega
    obtain ⟨sym,ind⟩ := root_checked i hi
    have addr (a : Nat) : (location .x9 a).eval u = BitVec.ofNat 64 (dst+a) := by
      change u.getReg .x9 + _ = _
      rw [x9]; exact bv_ofNat_add _ _
    have ob : (rootResult i).obligs u := by
      have := space.dst8
      have := space.dstHi
      simp only [Result.obligs,rootResult,Oblig.all,Oblig.holds,addr]
      repeat' first | constructor | exact ofNat_valid (by omega) (by omega)
    have run2 := symRun_reloc sym ind link u pc ob
    have len : (rootCode i).length = 3 := rfl
    rw [len] at run
    rw [steps_det3 run run2]
    exact SymState.regsPreserved (clob := []) rfl u _ .x17 (by decide)

/-! ### Chains, prefixes and the whole body -/

structure KgHdrs (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget3 p) (kgHdr p)

def charge3 (c : Nat) : ExecCost := (charge' c).add ⟨(pre3 c).length,(pre3 c).length,0,0⟩
def total3 : Nat → ExecCost
  | 0 => ⟨0,0,0,0⟩
  | c+1 => (total3 c).add (charge3 c)

theorem piece_run3 {lf src dst c tree : Nat} {s : MachineState} {x : S54F.Sends}
    {v : S54F.Table} (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (hc : c < (row91 3).size) (bodies : KgHdrs image)
    (atBase : base = next kgLeaf3 (codePrefix3 c))
    (link : CodeAt image base (piece3 c)) (pc : s.pc = base)
    (h : GenAt3 tab tree lf src dst x c v s) :
    SimRun image s ((row91 3).walkM (address tree lf) v c ((row91 3).top c)
      ((row91 3).start (row91 3).top c) (x c)) (charge3 c).steps fun t w k =>
      t.pc = next base (piece3 c) ∧ GenAt3 tab tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved (.x4 :: .x21 :: .x24 :: walkRegs) s t ∧ MemEqOutside (genRange dst) s t ∧
      k = charge3 c := by
  have cl : c < 22 := hc
  obtain ⟨start,tail⟩ := split_code link
  obtain ⟨call,finish⟩ := split_code tail
  obtain ⟨head,rest⟩ := split_code (bodies.body (plainAt 3 c))
  obtain ⟨body,back⟩ := split_code rest
  have site : next base (pre3 c) = kgSite3 c := by rw [atBase,site_eq3]
  rw [site] at call finish
  obtain ⟨u,run,wu,ru,x21u,x24u,mu⟩ := begin_run3 space hc h start pc site call head
  let a := s.setReg .x4 (kgSite3 c+4#64)
  have ga : GenAtBase tab 3 tree lf src dst x c v (fix3 src lf a) :=
    h.gen.congr3 (fun r hr => fix3_setReg _ r hr) (fun _ => rfl)
  have fr : WalkFrame 3 c (fix3 src lf a) (fix3 src lf u) := ⟨fix3_regs ru,fun j _ => mu j⟩
  have bu : BuffersBase tab 3 tree c v u := bufs_mem (ga.bufs.keep valid fr) (fun _ => rfl)
  have walk := run_chain_x17 3 c valid body (tree := tree) hlo hc ((row91 3).top c) 0
    (Nat.zero_add _) bu wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (charge3 c).steps = (9+(pre3 c).length)+stepsPer (plainAt 3 c)*(row91 3).top c+
      (1+(endCode (row91 3) c).length) := by
    simp only [charge3,charge',charge,ExecCost.add]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+(endCode (row91 3) c).length) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl,y17⟩,_,rfl⟩ _
  let pc' := next (kgSite3 c) [kgCall3 c]
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [fy.1 .x4 (by decide),ru .x4 (by decide)]
      change (s.setReg .x4 (kgSite3 c+4#64)).getReg .x4 &&& ~~~1#64 = kgSite3 c + 4#64
      rw [MachineState.getReg_setReg_eq (by decide)]
      exact (kg_checked3 c cl).2.2
    have py' : y.pc = next (next (kgTarget3 (plainAt 3 c)) (hdrHead (plainAt 3 c)))
        (loopCode (plainAt 3 c)) := by
      rw [py]; cases plainAt 3 c <;> rfl
    exact retpc ▸ return_step3 back py'
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 3).top c)) := by
    simpa [NodeRegs] using node
  have ray : RegsPreserved (.x21 :: .x24 :: walkRegs) a (y.setPC pc') := by
    intro r hr
    rw [MachineState.getReg_setPC,
      fy.1 r (fun m => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))]
    exact ru r hr
  have back' (r : Reg) (hr : r ∉ .x21 :: .x24 :: walkRegs) (h4 : r ≠ .x4) :
      (y.setPC pc').getReg r = s.getReg r := by
    rw [ray r hr]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h4)
  have y9 : (y.setPC pc').getReg .x9 = BitVec.ofNat 64 dst := by
    rw [back' _ (by decide) (by decide)]
    exact (fix3_reg (src := src) (lf := lf) (by decide) (by decide)).symm.trans h.gen.x9
  have y22 : (y.setPC pc').getReg .x22 = 0x3600#64 := by
    rw [back' _ (by decide) (by decide)]
    exact (fix3_reg (src := src) (lf := lf) (by decide) (by decide)).symm.trans h.gen.x22
  obtain ⟨t,st,pt,rg,out⟩ := end_run space hc finish (show (y.setPC pc').pc = pc' from rfl) y9 y22 nd
  have t17 := end_keeps3 space hc finish (show (y.setPC pc').pc = pc' from rfl) y9 y22 st
  have fr2 : WalkFrame 3 c (fix3 src lf a) (fix3 src lf (y.setPC pc')) :=
    ⟨fix3_regs ray,fun j hj => (fy.2 j hj).trans (mu j)⟩
  have gen' : GenAtBase tab 3 tree lf src dst x (c+1) (Function.update v c w) (fix3 src lf t) :=
    ga.advance valid space hc fr2 (fix3_frame rg) (saved_mem out (fun _ => rfl) (fun _ => rfl))
  have tr (r : Reg) (hr : r ∉ walkRegs) : t.getReg r = y.getReg r := by
    rw [rg r hr,MachineState.getReg_setPC]
  refine ⟨_,_,_,le_rfl,rb.trans st,?_,⟨gen',?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [piece3,next_append,next_append,site]; exact pt
  · rw [tr _ (by decide),fy.1 _ (by decide)]; exact x21u
  · rw [tr _ (by decide),fy.1 _ (by decide)]; exact x24u
  · rw [tr _ (by decide),← MachineState.getReg_setPC (v := pc'),back' _ (by decide) (by decide)]
    exact h.x31
  · intro hp
    rw [t17,MachineState.getReg_setPC,Nat.add_sub_cancel]
    exact y17 (by omega)
  · intro r hr
    have h4 : r ≠ .x4 := fun e => hr (e ▸ List.mem_cons_self ..)
    have hr' : r ∉ .x21 :: .x24 :: walkRegs := fun m => hr (List.mem_cons_of_mem _ m)
    rw [rg r (fun m => hr' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))),back' r hr' h4]
  · have m1 : MemEqOutside chRng s (y.setPC pc') := fr2.mem
    exact (m1.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [charge3,charge',charge,ExecCost.add,ExecCost.mk.injEq]; omega

theorem prefix_run3 {lf src dst tree : Nat} {s : MachineState} {x : S54F.Sends}
    (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs image) (origin : base = kgLeaf3)
    (pc : s.pc = base) (h : GenAt3 tab tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 3).size) (link : CodeAt image base (codePrefix3 c)) :
    SimRun image s ((row91 3).runM (address tree lf) (row91 3).top x c) (total3 c).steps
      fun t v k => t.pc = next base (codePrefix3 c) ∧ GenAt3 tab tree lf src dst x c v t ∧
        RegsPreserved (.x4 :: .x21 :: .x24 :: walkRegs) s t ∧ MemEqOutside (genRange dst) s t ∧
        k = total3 c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show total3 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,codePrefix3],h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    rw [codePrefix3] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,codePrefix3,next_append,
      show total3 (c+1) = (total3 c).add (charge3 c) from rfl]
    refine ((ih (by omega) pre).bind (fun t v _ ht _ =>
      simMapBind (piece_run3 valid space hlo hc bodies (by rw [origin]) last ht.1 ht.2.1)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- Entire keygen generation body. Only the two scratch regions and the 72-byte output may
change. `x4` holds the last return address, `x21` the next leaf's starts, and `x24` is spent. -/
theorem leaf_run3 {lf src dst tree : Nat} {s : MachineState} (valid : Site tab 3)
    {co : List Nat} (space : Space src dst) (hlo : lf < 1024) (bodies : KgHdrs image)
    (link : CodeAt image kgLeaf3 leafCode3) (pc : s.pc = kgLeaf3)
    (h : GenAt3 tab tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM ((3 : Fin 4) : Nat) tree lf co false) (total3 (row91 3).size).steps
      fun t y k =>
      t.pc = next kgLeaf3 leafCode3 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x31 = 0x10000000#64 ∧
      MemEqOutside (genRange dst) s t ∧ k = total3 (row91 3).size := by
  rw [generate_eq]
  refine (simMapBind (prefix_run3 valid space hlo bodies rfl pc h _ le_rfl link) _).conseq
    le_rfl ?_
  rintro t y k ⟨v,⟨p,g,r,m,e⟩,rfl⟩ _
  refine ⟨p,rfl,rfl,?_,bufs_mem g.gen.restart (fun _ => rfl),r,?_,g.x31,m,e⟩
  · intro i hi
    have endAt := g.gen.outs i (by unfold S54F.Row.size; omega)
    interval_cases i <;> exact endAt
  · rw [g.x21,size3]

set_option maxHeartbeats 600000 in
/-- The keygen image only carries the odd table. -/
theorem leaf_run_keygen3 {image : Image} {s : MachineState}
    {tree lf src dst : Nat} {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgHdrs image) (link : CodeAt image kgLeaf3 leafCode3) (pc : s.pc = kgLeaf3)
    (h : GenAt3 0xfff9f0 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM 3 tree lf co false) (total3 (row91 3).size).steps fun t y k =>
      t.pc = next kgLeaf3 leafCode3 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧
      RegsPreserved (.x4 :: .x21 :: .x24 :: walkRegs) s t ∧
      t.getReg .x21 = BitVec.ofNat 64 (src+528) ∧ t.getReg .x31 = 0x10000000#64 ∧
      MemEqOutside (genRange dst) s t ∧ k = total3 (row91 3).size :=
  leaf_run3 (tab := 0xfff9f0) (co := co) (by unfold Site; decide) space hlo bodies link pc h

theorem leaf_length3 : leafCode3.length = 126 := by decide +kernel

theorem leaf_charge3 : total3 (row91 3).size = ⟨18468,140436,924,924⟩ := by decide +kernel

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
