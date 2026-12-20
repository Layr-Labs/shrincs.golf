-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v1h): keygen-only chain bodies shared through jal x4.
import ShrincsGolfCandidate.Match.Machine.FoldRun

/-! Keygen-only generation body with two shared chain bodies.

Each chain keeps its three start loads, its index and, for an absorbing chain, its table
pointer inline. It then calls a shared body with `jal x4`. The body sets the count and the
header, runs the ordinary or absorbing loop, and returns with `jalr x0,0(x4)`. Compared with
`leafCode 3`, every chain costs two more steps, and `x4` joins the clobber set. The shared
definitions in `FoldRun` are unchanged. -/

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

/-! ### Code -/

def opsLen (c : Nat) := if plainAt 3 c then 4 else 5
def headLen (p : Bool) := if p then 4 else 3

/-- Inline operands of chain `c`: the three start loads, the chain index and, for an
absorbing chain, the table pointer. -/
def beginCode' (c : Nat) : List (BitVec 32) :=
  if plainAt 3 c then
    [insI 0xabe03 (24*c), insI 0xabe83 (24*c+8), insI 0xabf03 (24*c+16), insI 0x693 c]
  else
    [insI 0xabe03 (24*c), insI 0xabe83 (24*c+8), insI 0xabf03 (24*c+16), insI 0x693 c,
     insI 0xb8893 (tabOffset 3 (c-(row91 3).plain) ((row91 3).top c))]

/-- Start of a shared body: the count, the header and, for ordinary chains, the source. -/
def bodyHead (p : Bool) : List (BitVec 32) :=
  if p then [insI 0x813 42, 0x01c69693#32, 0x0186e6b3#32, 0x000d0513#32]
  else [insI 0x813 42, 0x01c69693#32, 0x0186e6b3#32]

def kgRet : List (BitVec 32) := [0x00020067#32]
def kgBody (p : Bool) := bodyHead p ++ (loopCode p ++ kgRet)

def kgLeaf : Word := 0x1600#64
def kgTarget (p : Bool) : Word := if p then 0x198c#64 else 0x19e8#64

def kgSkip : Nat → Nat
  | 0 => 0
  | c+1 => kgSkip c + (opsLen c + 1 + (endCode (row91 3) c).length)

def kgSite (c : Nat) : Word :=
  kgLeaf + BitVec.ofNat 64 (4*kgSkip c) + BitVec.ofNat 64 (4*opsLen c)
def kgDelta (c : Nat) := (kgTarget (plainAt 3 c) - kgSite c).toNat % 2^21

def jalX4 (a : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (0x26f + (a/2%1024)*2^21 + (a/2048%2)*2^20 +
    (a/4096%256)*2^12 + (a/1048576%2)*2^31)

def kgCall (c : Nat) := jalX4 (kgDelta c)
def piece' (c : Nat) := beginCode' c ++ ([kgCall c] ++ endCode (row91 3) c)
def codePrefix' : Nat → List (BitVec 32)
  | 0 => []
  | c+1 => codePrefix' c ++ piece' c
def leafCode' := codePrefix' (row91 3).size

theorem begin_len' (c : Nat) : (beginCode' c).length = opsLen c := by
  unfold beginCode' opsLen; split <;> rfl

theorem head_len (p : Bool) : (bodyHead p).length = headLen p := by
  cases p <;> rfl

theorem prefix_len' (c : Nat) : (codePrefix' c).length = kgSkip c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [codePrefix',piece',List.length_append,ih,kgSkip,begin_len',List.length_cons,
      List.length_nil]
    omega

theorem site_eq' (c : Nat) : next (next kgLeaf (codePrefix' c)) (beginCode' c) = kgSite c := by
  rw [next,next,prefix_len',begin_len']; rfl

def isCallX4 (w : BitVec 32) (a : BitVec 21) : Bool :=
  match decodeInstruction w with
  | some (.base (.JAL .x4 offset)) => offset == a
  | _ => false

theorem isCallX4_eq (w : BitVec 32) (a : BitVec 21) (h : isCallX4 w a = true) :
    decodeInstruction w = some (.base (.JAL .x4 a)) := by
  unfold isCallX4 at h
  split at h
  · rw [← beq_iff_eq.mp h]; assumption
  · contradiction

def KgCallOK (c : Nat) : Prop :=
  isCallX4 (kgCall c) (BitVec.ofNat 21 (kgDelta c)) = true ∧
  kgSite c + signExtend21 (BitVec.ofNat 21 (kgDelta c)) = kgTarget (plainAt 3 c) ∧
  (kgSite c + 4#64) &&& ~~~1#64 = kgSite c + 4#64

instance (c : Nat) : Decidable (KgCallOK c) := by unfold KgCallOK; infer_instance

theorem kg_checked (c : Nat) (hc : c < 22) : KgCallOK c := by
  have all : ∀ b : Fin 22, KgCallOK b.val := by decide +kernel
  exact all ⟨c,hc⟩

/-! ### Straight-line pieces -/

def beginResult' (c : Nat) : Result :=
  let a := location .x21 (24*c)
  let b := location .x21 (24*c+8)
  let d := location .x21 (24*c+16)
  let rs := ((RegFile.init.set .x28 a.toE.ld).set .x29 b.toE.ld).set .x30 d.toE.ld
  let rs := rs.set .x13 (.c (BitVec.ofNat 64 c))
  let rs := if plainAt 3 c then rs else
    rs.set .x17 (addC (.reg .x23) (BitVec.ofNat 64 (tabOffset 3 (c-(row91 3).plain) ((row91 3).top c))))
  ⟨⟨rs,[],[.valid d 8,.valid b 8,.valid a 8]⟩,.c (0x1000#64 + BitVec.ofNat 64 (4*opsLen c)),
    .fuel,opsLen c,opsLen c⟩

def BeginChecked' (c : Nat) : Prop :=
  symRun {} (beginCode' c) 0x1000#64 (opsLen c) = some (beginResult' c) ∧
  allPcIndep (beginCode' c) = true

def headResult (p : Bool) : Result :=
  let rs := (RegFile.init.set .x16 (.c 42#64)).set .x13
    (.bin .or (.bin .sll (.reg .x13) (.c 28#64)) (.reg .x24))
  let rs := if p then rs.set .x10 (.reg .x26) else rs
  ⟨⟨rs,[],[]⟩,.c (0x1000#64 + BitVec.ofNat 64 (4*headLen p)),.fuel,headLen p,headLen p⟩

section
set_option Elab.async false
set_option maxHeartbeats 850000

private theorem check_lo (c : Nat) (hi : c < 11) : BeginChecked' c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

private theorem check_hi (c : Nat) (lo : 11 ≤ c) (hi : c < 22) : BeginChecked' c := by
  interval_cases c <;> exact ⟨rfl,rfl⟩

theorem begin_checked' (c : Nat) (hc : c < 22) : BeginChecked' c := by
  by_cases h : c < 11
  · exact check_lo c h
  · exact check_hi c (by omega) hc

theorem head_checked (p : Bool) :
    symRun {} (bodyHead p) 0x1000#64 (headLen p) = some (headResult p) ∧
    allPcIndep (bodyHead p) = true := by
  cases p <;> exact ⟨rfl,rfl⟩
end

private theorem kg_call_step {a : MachineState} {imm : BitVec 21}
    (hf : fetch image a = some (.base (.JAL .x4 imm))) :
    Steps image a 1 1 ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
  have hs : ordinaryStep a (.base (.JAL .x4 imm)) =
      some ((a.setReg .x4 (a.pc + 4#64)).setPC (a.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

private theorem kg_return_step {s : MachineState} (link : CodeAt image base kgRet)
    (h : s.pc = base) : Steps image s 1 1 (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x4 0#12)) :=
    (CodeAt.fetch_at link 0 0x00020067#32 rfl s (by simpa using h)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x4 0#12)) =
      some (s.setPC (s.getReg .x4 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

theorem x4_regs (s : MachineState) (a : Word) : RegsPreserved [.x4] s (s.setReg .x4 a) := by
  intro r h
  have hn : r ≠ .x4 := by intro e; subst r; exact h (by decide)
  exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hn)

private theorem call_regs (s : MachineState) (a p : Word) :
    RegsPreserved [.x4] s ((s.setReg .x4 a).setPC p) := by
  intro r h
  rw [MachineState.getReg_setPC]
  exact x4_regs s a r h

theorem GenAtBase.withX4 {l : Fin 4} {tree lf src dst c : Nat} {x : S54F.Sends}
    {v : S54F.Table} {s : MachineState} (a : Word) (g : GenAtBase tab l tree lf src dst x c v s) :
    GenAtBase tab l tree lf src dst x c v (s.setReg .x4 a) :=
  ⟨g.inputs,⟨g.bufs.ro,g.bufs.treeWord,g.bufs.zeros,fun j hj =>
    let p := g.bufs.pairs j hj
    ⟨p.treeWord,p.fst,p.snd,p.bits⟩⟩,g.zeros,g.outs,
    g.x5,g.x9,g.x11,g.x12,g.x21,g.x22,g.x23,g.x24,g.x25,g.x26,g.x27⟩

private theorem not_mem_of_walk {r : Reg} {l : List Reg} (hl : ∀ q ∈ l, q ∈ walkRegs)
    (hr : r ∉ walkRegs) : r ∉ l := fun hm => hr (hl r hm)

/-- Operands, call and body head: the loop then starts with the walk state of `begin_run`.
Relative to the state with the return address in `x4`, only walk registers change. -/
theorem begin_run' {tree lf src dst c : Nat} {s : MachineState}
    {x : S54F.Sends} {v : S54F.Table} (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 3).size) (h : GenAtBase tab 3 tree lf src dst x c v s)
    (link : CodeAt image base (beginCode' c)) (pc : s.pc = base)
    (site : next base (beginCode' c) = kgSite c) (call : CodeAt image (kgSite c) [kgCall c])
    (head : CodeAt image (kgTarget (plainAt 3 c)) (bodyHead (plainAt 3 c))) :
    ∃ t, Steps image s 9 9 t ∧
      WalkAtBase tab (next (kgTarget (plainAt 3 c)) (bodyHead (plainAt 3 c))) 3 lf c 0
        ((row91 3).top c) (x c) t ∧
      RegsPreserved walkRegs (s.setReg .x4 (kgSite c + 4#64)) t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := hc
  have top : (row91 3).top c = 42 := by
    change 43 - (if c < 0 then 1 else 0) - 1 = 42
    rw [if_neg (by omega)]
  have addr (a : Nat) : (location .x21 a).eval s = BitVec.ofNat 64 (src+a) := by
    change s.getReg .x21 + _ = _
    rw [h.x21]; exact bv_ofNat_add _ _
  -- the inline operands
  obtain ⟨sym,ind⟩ := begin_checked' c cl
  have st1 := symRun_reloc sym ind link s pc (by
    simp only [Result.obligs,beginResult',Oblig.all,Oblig.holds,addr]
    have := space.src8
    have := space.srcHi
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  generalize hu1 : (beginResult' c).st.toState s
    ((beginResult' c).pc.eval s + (base-0x1000#64)) = u1 at st1
  have p1 : u1.pc = kgSite c := by
    rw [← hu1, ← site, next, begin_len']; exact bv_reloc_eq base _ _ rfl
  have r1 : RegsPreserved [.x13,.x17,.x28,.x29,.x30] s u1 := by
    rw [← hu1]; unfold beginResult'
    split <;> exact SymState.regsPreserved rfl s _
  have m1 : ∀ a, u1.getMem a = s.getMem a := by rw [← hu1]; exact fun _ => rfl
  have n1 : NodeRegs u1 .x28 .x29 .x30 (x c) := by
    have inp := h.inputs c hc
    rw [NodeAt,bv_ofNat_add,bv_ofNat_add,Nat.add_assoc,Nat.add_assoc] at inp
    rw [← hu1]
    unfold NodeRegs
    simp only [SymState.toState_getReg,beginResult',RegFile.get,RegFile.set]
    split <;> simp only [E.eval,Addr.toE_eval,addr] <;> exact inp
  have c1 : u1.getReg .x13 = BitVec.ofNat 64 c := by
    rw [← hu1]
    simp only [SymState.toState_getReg,beginResult',RegFile.get,RegFile.set]
    split <;> rfl
  have q1 : plainAt 3 c = false → u1.getReg .x17 = pointerBase tab 3 c ((row91 3).top c) := by
    intro hp
    rw [← hu1]
    simp only [SymState.toState_getReg,beginResult',hp,Bool.false_eq_true,if_false,RegFile.get,
      RegFile.set,addC_eval,E.eval,h.x23,pointerBase,bv_ofNat_add]
  -- the call
  obtain ⟨isc,tgt,_⟩ := kg_checked c cl
  have hf : fetch image u1 = some (.base (.JAL .x4 (BitVec.ofNat 21 (kgDelta c)))) :=
    (CodeAt.fetch_at call 0 (kgCall c) rfl u1 (by rw [p1]; simp)).trans (isCallX4_eq _ _ isc)
  have st2 := kg_call_step hf
  rw [p1,tgt] at st2
  generalize hu2 : (u1.setReg .x4 (kgSite c + 4#64)).setPC (kgTarget (plainAt 3 c)) = u2 at st2
  have p2 : u2.pc = kgTarget (plainAt 3 c) := by rw [← hu2]; rfl
  have r2 : RegsPreserved [.x4] u1 u2 := by rw [← hu2]; exact call_regs u1 _ _
  have a2 : u2.getReg .x4 = kgSite c + 4#64 := by
    rw [← hu2,MachineState.getReg_setPC,MachineState.getReg_setReg_eq (by decide)]
  have m2 : ∀ a, u2.getMem a = u1.getMem a := by rw [← hu2]; exact fun _ => rfl
  -- the body head
  obtain ⟨sym2,ind2⟩ := head_checked (plainAt 3 c)
  have st3 := symRun_reloc sym2 ind2 head u2 p2 (by
    simp only [Result.obligs,headResult]; exact trivial)
  generalize hu3 : (headResult (plainAt 3 c)).st.toState u2
    ((headResult (plainAt 3 c)).pc.eval u2 + (kgTarget (plainAt 3 c)-0x1000#64)) = u3 at st3
  have p3 : u3.pc = next (kgTarget (plainAt 3 c)) (bodyHead (plainAt 3 c)) := by
    rw [← hu3,next,head_len]; exact bv_reloc_eq _ _ _ rfl
  have r3 : RegsPreserved [.x10,.x13,.x16] u2 u3 := by
    rw [← hu3]; unfold headResult
    split <;> exact SymState.regsPreserved rfl u2 _
  have m3 : ∀ a, u3.getMem a = u2.getMem a := by rw [← hu3]; exact fun _ => rfl
  have k3 : u3.getReg .x16 = 42#64 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,headResult,RegFile.get,RegFile.set]
    split <;> rfl
  have h3 : u3.getReg .x13 = (u2.getReg .x13 <<< 28) ||| u2.getReg .x24 := by
    rw [← hu3]
    simp only [SymState.toState_getReg,headResult,RegFile.get,RegFile.set]
    split <;> rfl
  have s3 : plainAt 3 c = true → u3.getReg .x10 = u2.getReg .x26 := by
    intro hp
    rw [← hu3]
    simp only [SymState.toState_getReg,headResult,hp,if_true,RegFile.get,RegFile.set]
    rfl
  -- unchanged registers
  have keep (r : Reg) (a : r ∉ [.x10,.x13,.x16]) (b : r ∉ [.x4])
      (d : r ∉ [.x13,.x17,.x28,.x29,.x30]) : u3.getReg r = s.getReg r :=
    (r3 r a).trans ((r2 r b).trans (r1 r d))
  have nine : opsLen c + 1 + headLen (plainAt 3 c) = 9 := by
    unfold opsLen headLen; cases plainAt 3 c <;> rfl
  refine ⟨u3,(((st1.trans st2).trans st3).of_eq ?_ ?_),⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · simp only [beginResult',headResult]; omega
  · simp only [beginResult',headResult]; omega
  · rw [loopPC,if_neg (by omega)]; exact p3
  · unfold NodeRegs at n1 ⊢
    rw [r3 _ (by decide),r3 _ (by decide),r3 _ (by decide),r2 _ (by decide),r2 _ (by decide),
      r2 _ (by decide)]
    exact n1
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.x5
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.x11
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.x12
  · have hdr := packHdr0_fHt (3 : Fin 4).val lf c (by decide) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    rw [h3,r2 _ (by decide),r2 _ (by decide),c1,r1 _ (by decide),h.x24]
    exact hdr
  · rw [k3,top]
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.x25
  · exact (keep _ (by decide) (by decide) (by decide)).trans h.x27
  · split
    next plain =>
      rw [s3 (decide_eq_true plain),r2 _ (by decide),r1 _ (by decide)]
      exact h.x26
    next abs =>
      rw [r3 _ (by decide),r2 _ (by decide)]
      exact q1 (decide_eq_false abs)
  · intro r hr
    by_cases e : r = .x4
    · subst e
      rw [r3 _ (by decide),a2,MachineState.getReg_setReg_eq (by decide)]
    · rw [r3 r (not_mem_of_walk (by decide) hr),r2 r (by simpa using e),
        r1 r (not_mem_of_walk (by decide) hr),MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]
  · intro a
    rw [m3,m2,m1]

/-! ### Chains, prefixes and the whole body -/

def charge' (c : Nat) : ExecCost := (charge 3 c).add ⟨2,2,0,0⟩
def total' (c : Nat) : ExecCost := (total 3 c).add ⟨2*c,2*c,0,0⟩

theorem total'_succ (c : Nat) : total' (c+1) = (total' c).add (charge' c) := by
  simp only [total',charge',total,ExecCost.add,ExecCost.mk.injEq]; omega

/-- The two shared bodies. -/
structure KgBodies (im : Image) : Prop where
  body : ∀ p : Bool, CodeAt im (kgTarget p) (kgBody p)

theorem piece_run_base' {lf src dst c tree : Nat} {s : MachineState} {x : S54F.Sends}
    {v : S54F.Table} (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (hc : c < (row91 3).size) (bodies : KgBodies image)
    (atBase : base = next kgLeaf (codePrefix' c))
    (link : CodeAt image base (piece' c)) (pc : s.pc = base)
    (h : GenAtBase tab 3 tree lf src dst x c v s) :
    SimRun image s ((row91 3).walkM (address tree lf) v c ((row91 3).top c)
      ((row91 3).start (row91 3).top c) (x c)) (charge' c).steps fun t w k =>
      t.pc = next base (piece' c) ∧ GenAtBase tab 3 tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved (.x4 :: walkRegs) s t ∧ MemEqOutside (genRange dst) s t ∧ k = charge' c := by
  obtain ⟨start,tail⟩ := split_code link
  obtain ⟨call,finish⟩ := split_code tail
  obtain ⟨head,rest⟩ := split_code (bodies.body (plainAt 3 c))
  obtain ⟨body,back⟩ := split_code rest
  have site : next base (beginCode' c) = kgSite c := by rw [atBase,site_eq']
  rw [site] at call finish
  obtain ⟨u,run,wu,ru,mu⟩ := begin_run' space hlo hc h start pc site call head
  let a := s.setReg .x4 (kgSite c+4#64)
  have fr : WalkFrame 3 c a u := ⟨ru,fun j _ => mu j⟩
  have ga := h.withX4 (kgSite c+4#64)
  have walk := run_chain_base 3 c valid body (tree := tree) hlo hc ((row91 3).top c) 0
    (Nat.zero_add _) (ga.bufs.keep valid fr) wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (charge' c).steps = 9+stepsPer (plainAt 3 c)*(row91 3).top c+
      (1+(endCode (row91 3) c).length) := by
    simp only [charge',charge,ExecCost.add]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+(endCode (row91 3) c).length) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl⟩,_,rfl⟩ _
  have f := fr.trans fy
  let pc' := next (kgSite c) [kgCall c]
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [f.1 .x4 (by decide)]
      change (s.setReg .x4 (kgSite c+4#64)).getReg .x4 &&& ~~~1#64 = kgSite c + 4#64
      rw [MachineState.getReg_setReg_eq (by decide)]
      exact (kg_checked c hc).2.2
    have py' : y.pc = next (next (kgTarget (plainAt 3 c)) (bodyHead (plainAt 3 c)))
        (loopCode (plainAt 3 c)) := by
      rw [py]; cases plainAt 3 c <;> rfl
    exact retpc ▸ kg_return_step back py'
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 3).top c)) := by
    simpa [NodeRegs] using node
  obtain ⟨t,st,pt,rg,out⟩ := end_run space hc finish (show (y.setPC pc').pc = pc' from rfl)
    ((f.1 .x9 (by decide)).trans ga.x9) ((f.1 .x22 (by decide)).trans ga.x22) nd
  have f' : WalkFrame 3 c a (y.setPC pc') := ⟨f.1,fun i h => f.2 i h⟩
  refine ⟨_,_,_,le_rfl,rb.trans st,?_,ga.advance valid space hc f' rg out,?_,?_,?_⟩
  · rw [piece',next_append,next_append,site]; exact pt
  · exact (x4_regs s (kgSite c+4#64)).trans
      (f'.1.trans (c := walkRegs) rg (fun _ z => z) (fun _ z => z)) (by decide) (by decide)
  · exact (f'.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [charge',charge,ExecCost.add,ExecCost.mk.injEq]; omega

theorem prefix_run_base' {lf src dst tree : Nat} {s : MachineState} {x : S54F.Sends}
    (valid : Site tab 3) (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgBodies image) (origin : base = kgLeaf)
    (pc : s.pc = base) (h : GenAtBase tab 3 tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 3).size) (link : CodeAt image base (codePrefix' c)) :
    SimRun image s ((row91 3).runM (address tree lf) (row91 3).top x c) (total' c).steps
      fun t v k => t.pc = next base (codePrefix' c) ∧ GenAtBase tab 3 tree lf src dst x c v t ∧
        RegsPreserved (.x4 :: walkRegs) s t ∧ MemEqOutside (genRange dst) s t ∧ k = total' c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show total' 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,codePrefix'],h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    rw [codePrefix'] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,codePrefix',next_append,total'_succ]
    refine ((ih (by omega) pre).bind (fun t v _ ht _ =>
      simMapBind (piece_run_base' valid space hlo hc bodies (by rw [origin]) last ht.1 ht.2.1)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- Entire keygen generation body. Only the two scratch regions and the 72-byte output may
change; `x4` holds the last return address. -/
theorem leaf_run_base' {lf src dst tree : Nat} {s : MachineState} (valid : Site tab 3)
    {co : List Nat} (space : Space src dst) (hlo : lf < 1024) (bodies : KgBodies image)
    (link : CodeAt image kgLeaf leafCode') (pc : s.pc = kgLeaf)
    (h : GenAtBase tab 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM ((3 : Fin 4) : Nat) tree lf co false) (total' (row91 3).size).steps fun t y k =>
      t.pc = next kgLeaf leafCode' ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab 3 tree 0 (fun _ _ => 0) t ∧ RegsPreserved (.x4 :: walkRegs) s t ∧
      MemEqOutside (genRange dst) s t ∧ k = total' (row91 3).size := by
  rw [generate_eq]
  refine (simMapBind (prefix_run_base' valid space hlo bodies rfl pc h _ le_rfl link) _).conseq
    le_rfl ?_
  rintro t y k ⟨v,⟨p,g,r,m,e⟩,rfl⟩ _
  refine ⟨p,rfl,rfl,?_,g.restart,r,m,e⟩
  intro i hi
  have endAt := g.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt

set_option maxHeartbeats 600000 in
/-- The keygen image only carries the odd table. -/
theorem leaf_run_keygen' {image : Image} {s : MachineState}
    {tree lf src dst : Nat} {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (bodies : KgBodies image) (link : CodeAt image kgLeaf leafCode') (pc : s.pc = kgLeaf)
    (h : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM 3 tree lf co false) (total' (row91 3).size).steps fun t y k =>
      t.pc = next kgLeaf leafCode' ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧ RegsPreserved (.x4 :: walkRegs) s t ∧
      MemEqOutside (genRange dst) s t ∧ k = total' (row91 3).size :=
  leaf_run_base' (tab := 0xfff9f0) (co := co) (by unfold Site; decide) space hlo bodies link pc h

theorem leaf_length' : leafCode'.length = 222 := by decide +kernel

theorem leaf_charge' : total' (row91 3).size = ⟨18467,140435,924,924⟩ := by decide +kernel

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
