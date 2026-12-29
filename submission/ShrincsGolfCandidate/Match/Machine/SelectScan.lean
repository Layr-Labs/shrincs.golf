-- Modified 2026-12-22 (Yukon, MG: one `sgS` for the walk's packet+hash and F2's; ours): `fresh_pair_counted` and the scan/row/use chains take F2's exit block (`fExit`, at fresh-2752); budgets 58/65/78; the unused signer copies of the schedule proofs (`join_child_counted(K)`, `join_return(K)`, `join_visit(K)`, `visit(K)`, `schedule_runs(K)`, `signer_runs`) removed.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer runs a copy of the keygen `scheduleK`; the K schedule proofs restored from our U2 tree, parameterised by the copy's outside words (`KWords`); ours. xori fold ported into the restored K proofs (13-word `indexCode`); xori idea: gunjoh001, submission 9261ebb4)
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, KGP: keygen swap to the VM-hosted keygen S54Kg; idea/code: hashsmasher420, submission 3d223292 (VM keygen)): the native keygen's program glue, schedule (FallbackK, KeygenSchedule) and top (images69, keygen_ok, ms_spec_keygen) are gone; the selector and signer support stay.
-- Modified 2026-12-19 (Yukon, K18 wiring: the boot enters the keygen walk at word 106 (`jal x1`), the search link holds the K18 walk, the fallback gets its walk pieces; idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, K18 L3-L5: the keygen batch fallback calls the lazy walk's pieces (30-word block, keygen copies of its proofs, schedule -356 B); idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, K18 L2: the K18 keygen walk entry `hop_k`, its walk `walk_k` (lhu pop, save through the stub at 0x1ff4, x1 = 0x198c) and `loop_back_of`; idea: RKursatV, submission 979dcf0d (change 18))
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): `orderTail`'s 10 pad words hold `Lz.bP`.
-- Modified 2026-12-19 (Yukon, K13R: one shared keygen left-entry load/reduce body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, K6R: one shared keygen row-mark body; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): `Continuation` reserves 10 steps; `handlersB` gives `HandlersB (topBudget-4)`; `child_room` +12.
-- Modified 2026-12-18 (Yukon, K6: the keygen book is unpacked straight to 0xfff690 from a stream above it, no book move; idea: kasimir47, submission 6439128f): the key generator is 1726 words + 370 data bytes, 7274 bytes.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): `Routed` may change x3; `Continuation` reserves 6 route steps (`handlersR`); `child_room` +8.
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): `orderTail` is the header block `hlpHeader` and 10 pad words.
-- Modified 2026-12-18 (Yukon, R-d sort part: the signer's order subroutine calls the selector's CODE_sort; idea: iwantaname21, submission b2b61243; the third copy: Yukon): the signer's `orderCode` calls the selector's `CODE_sort` (`sortSiteS`, `orderTail`); the signer schedule chain (`order_run` .. `schedule_runs`, `signer_runs`) takes the sort as a hypothesis.
-- Modified 2026-12-18 (Yukon, K5b: keygen schedule glue branches, ascent without x18 reloads or the defaults jump, order subroutine after the ascent; keygen schedule cuts: RKursatV, submission b9562a43): keygen schedule 554 words (glue branches, ascent 23 words, order subroutine after it); keygen 1733 words, 7305 bytes.
-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): keygen code from 0x15ac moves -8.
-- Modified 2026-12-18 (Yukon, X8: keygen stage falls through into the glue, table body inline; keygen fall-through: iwantaname21, submission 733dc9e1): keygen 1,741 words, 7,337 bytes.
-- Modified 2026-12-18 (Yukon, X5: one-byte-distance keygen stream and a 19-word unpacking loop; one-byte-distance keygen decoder: YBHM056, submission 4c9c375c): the key generator is 1744 words, 7349 bytes.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); the restored header lines are those of the replaced PR 1006 version.
-- Modified 2026-12-16 by PiHiker. Start from the book and descriptors of @prasincs PR 982, then regenerate the NTT table.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Lz
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.SrAll
import ShrincsGolfCandidate.Match.Machine.SrBatchAll
import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.ProgramSearchDefs

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

namespace KeygenTopP

end KeygenTopP

namespace Sr.TopE

def emptyCode : List (BitVec 32) := [0x00000c13#32,0x00000c93#32]
shrincs_block emptyBlock := symRun {} emptyCode 0x1000#64 2

theorem empty_run {im : Image} {fill : Word} {s : MachineState}
    (hc : CodeAt im (fill+572) emptyCode) (hp : s.pc = fill+572) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = fill+580 ∧ t.getReg .x24 = 0 ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25] s t ∧ ∀ p, t.getMem p = s.getMem p :=
  ⟨_,symRun_reloc emptyBlock (by decide) hc s hp trivial,
    (bv_reloc_pc0 (fill+572) 8).trans (BitVec.add_assoc fill 572 8),
    rfl,rfl,SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem of_jal_x29 {im : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x29 off))) :
    Steps im s 1 1 ((s.setReg .x29 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x29 off)) =
      some ((s.setReg .x29 (s.pc + 4#64)).setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem of_ret_x29 {im : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt im base code) (idx : Nat) (hw : code[idx]? = some 0x000e8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps im s 1 1 (s.setPC (s.getReg .x29 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at hcode idx _ hw s hpc]; rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x29 0#12)) =
      some (s.setPC (s.getReg .x29 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr,
      MachineState.setReg, signExtend12]
  exact Steps.step hf hs (Steps.refl _)

def Picked (stop sp : Word) (t : MachineState) (r : Option (VT × VT)) : Prop :=
  t.pc = stop ∧ t.getReg .x2 = sp ∧ match r with
    | none => t.getReg .x10 = 0#64
    | some p => t.getReg .x10 = 1#64 ∧ VTAt t 0x60000 p.1 2 ∧ VTAt t 0x60000 p.2 3

/-! Yukon K18 wiring (idea: RKursatV, submission 979dcf0d (change 18)): the K18 keygen walk's words, here so the
search link can hold them (KL1's L2 block keeps the proofs). -/
section K18Walk
open Packed

def popMarkedCode : List (BitVec 32) := [0x014ede83#32,0x03d4a023#32]

def kgSaveHead : List (BitVec 32) := [0x00d33023#32, 0x00e33423#32, 0x010c9393#32, 0x6700006f#32]
def kgStub : List (BitVec 32) := [0x007c63b3#32, 0x00733823#32, 0x00008067#32]
def kgHopIn : List (BitVec 32) := [0x2ec0006f#32]
def kgHopUp : List (BitVec 32) := [0xda1ff0ef#32]

shrincs_block kgHopUpB := symRun {} kgHopUp 0x1988#64 1

end K18Walk

end Sr.TopE

namespace Sr.TopE
open Packed.Setup

structure Route (im : Image) (fill start : Word) : Prop where
  clear : CodeAt im (fill+572) emptyCode
  jump : ∃ w off, CodeAt im (fill+580) [w] ∧
    decodeInstruction w = some (.base (.JAL .x0 off)) ∧ fill+580+signExtend21 off = start

structure Routed (start : Word) (u a : MachineState) (h : HalfP) : Prop where
  pc : a.pc = start
  /-- Yukon R-e (idea: RKursatV, submission 9f8877ef): the signer's accepted exit dispatcher changes x3. -/
  regs : RegsPreserved [.x3,.x24,.x25] u a
  mem : ∀ p, a.getMem p = u.getMem p
  indices : match h.q with
    | [] => a.getReg .x24 = 0 ∧ a.getReg .x25 = 0
    | p::_ => a.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ a.getReg .x25 = BitVec.ofNat 64 (p.2+1)

variable {im : Image} {fill start : Word} {s v u : MachineState} {tree m n : Nat}
  {ys : List (List Node)} {l r : Tr} {h : HalfP}

theorem Route.run (link : Route im fill start) (ready : Top.LazyReady fill d3 ys m n l r v u h) :
    ∃ a k, Steps im u k k a ∧ k ≤ 3 ∧ Routed start u a h := by
  obtain ⟨w,off,code,dec,target⟩ := link.jump
  have jump (t : MachineState) (pc : t.pc = fill+580) : Steps im t 1 1 (t.setPC start) := by
    have read := (CodeAt.fetch_at code 0 w rfl t (by simpa using pc)).trans dec
    have go : ordinaryStep t (.base (.JAL .x0 off)) = some (t.setPC start) := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
      exact congrArg t.setPC target
    exact Steps.step read go (Steps.refl _)
  have exit := ready.exit
  cases eq : h.q with
  | nil =>
    rw [eq] at exit
    obtain ⟨t,run,pc,x,y,regs,mem⟩ := empty_run link.clear exit
    refine ⟨_,3,run.trans (jump t pc),le_rfl,⟨rfl,fun r hr => regs r (fun h => hr (List.mem_cons_of_mem _ h)),mem,?_⟩⟩
    rw [eq]
    exact ⟨x,y⟩
  | cons p q =>
    rw [eq] at exit
    refine ⟨_,1,jump u exit.1,by decide,⟨rfl,RegsPreserved.refl _ u,fun _ => rfl,?_⟩⟩
    rw [eq]
    exact exit.2

structure Continuation (im : Image) (fill start : Word) (s : MachineState) (tree : Nat)
    (ys : List (List Node)) (m n : Nat) (l r : Tr) (done : MachineState → Option (VT × VT) → Prop) : Prop where
  accept : ∀ v u a h p q, Entered s v tree ys → Top.LazyReady fill d3 ys m n l r v u h →
    Routed start u a h → h.q = p::q → (h.l.twins || h.r.twins) = false →
    ∃ t j k, Steps im a j k t ∧ 10+k+192*(tot h.l+tot h.r) ≤ topBudget ∧
      done t (some (h.l.pick p.1,h.r.pick p.2))
  batch : ∀ v u a h, Entered s v tree ys → Top.LazyReady fill d3 ys m n l r v u h →
    Routed start u a h → (h.q = [] ∨ (h.l.twins || h.r.twins) = true) →
    Amt im a (Top.fallback (htCtx 3 tree ys) m l r h) (topBudget-192*(tot h.l+tot h.r)-10)
      fun t z _ calls => done t z ∧ calls + tot h.l + tot h.r ≤ l.hardAt+r.hardAt

/-- Yukon R-e: any route of at most 6 steps to `start` (the keygen's `Route`, or the signer's dispatchers). -/
theorem Continuation.handlersR {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done)
    (route : ∀ {v u : MachineState} {h : HalfP}, Entered s v tree ys →
      Top.LazyReady fill d3 ys m n l r v u h → ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ Routed start u a h)
    (shape : htShape 3 = .join m n l r) : Handlers im fill s tree ys m n l r done := by
  constructor
  · intro v u h p q entered ready eq ok
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    obtain ⟨t,j,b,last,price,pick⟩ := c.accept v u a h p q entered ready atStart eq ok
    exact ⟨t,k+j,k+b,run.trans last,by omega,pick⟩
  · intro v u h entered ready why
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    have hl := Sr.Top.tot_hard ready.evenL
    have hr := Sr.Top.tot_hard ready.evenR
    have ht : l.hardAt+r.hardAt = 111744 := by
      have := room3.1
      rw [shape] at this
      exact this
    refine (Amt.steps (k1 := 6) run small small (c.batch v u a h entered ready atStart why)).mono
      (by unfold topBudget; omega) (fun _ _ _ _ _ res => res)

/-- Yukon R-s: the same with 4 fewer steps of budget (the signer's top path routes through a 4-step jump). -/
theorem Continuation.handlersB {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done)
    (route : ∀ {v u : MachineState} {h : HalfP}, Entered s v tree ys →
      Top.LazyReady fill d3 ys m n l r v u h → ∃ a k, Steps im u k k a ∧ k ≤ 6 ∧ Routed start u a h)
    (shape : htShape 3 = .join m n l r) : HandlersB (topBudget-4) im fill s tree ys m n l r done := by
  constructor
  · intro v u h p q entered ready eq ok
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    obtain ⟨t,j,b,last,price,pick⟩ := c.accept v u a h p q entered ready atStart eq ok
    exact ⟨t,k+j,k+b,run.trans last,by omega,pick⟩
  · intro v u h entered ready why
    obtain ⟨a,k,run,small,atStart⟩ := route entered ready
    have hl := Sr.Top.tot_hard ready.evenL
    have hr := Sr.Top.tot_hard ready.evenR
    have ht : l.hardAt+r.hardAt = 111744 := by
      have := room3.1
      rw [shape] at this
      exact this
    refine (Amt.steps (k1 := 6) run small small (c.batch v u a h entered ready atStart why)).mono
      (by unfold topBudget; omega) (fun _ _ _ _ _ res => res)

theorem Continuation.handlers {done : MachineState → Option (VT × VT) → Prop}
    (c : Continuation im fill start s tree ys m n l r done) (link : Route im fill start)
    (shape : htShape 3 = .join m n l r) : Handlers im fill s tree ys m n l r done :=
  c.handlersR (fun _ ready => by
    obtain ⟨a,k,run,small,r⟩ := link.run ready
    exact ⟨a,k,run,by omega,r⟩) shape

end Sr.TopE

namespace Sr.TopE.Select
open Packed UO UO.Retry.Twins
set_option maxHeartbeats 900000
set_option maxRecDepth 8000

abbrev W := BitVec.ofNat 64
def cell (i : Nat) := 0x60000+32*i
def Index (s : MachineState) (i j : Nat) := s.getMem (W (cell i+24)) = W (j+1)

structure At (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = W i
  table : s.getReg .x18 = 0x40000
  heap : s.getReg .x19 = 0x60000

def Written (s : MachineState) (i j : Nat) (v : Node) :=
  NodeAt s (W (cell i)) v ∧ s.getMem (W (cell i+24)) = W j

variable {d : WalkPlan} {s t u : MachineState} {i j : Nat}
def ranges (d : WalkPlan) :=
  [(0x60040,cell (2*d.width)),(0x700000,d.limit),(0xeda000,0xf0a000)]

def Slot (s t : MachineState) (i : Nat) := Eqr s t (cell i) (cell i+32)
structure Frame (d : WalkPlan) (i : Nat) (s t : MachineState) : Prop where
  sp : t.getReg .x2 = s.getReg .x2
  mem : MemEqOutside (ranges d) s t
  heap : ∀ j, j < 2048 → ¬ Sub i j → Slot s t j
theorem Frame.same (sp : t.getReg .x2 = s.getReg .x2) (m : ∀ p, t.getMem p = s.getMem p) :
    Frame d i s t := ⟨sp,fun p _ => m p,fun _ _ _ _ _ _ => m _⟩

theorem Frame.trans (a : Frame d i s t) (b : Frame d i t u) : Frame d i s u :=
  ⟨b.sp.trans a.sp,a.mem.trans b.mem,
    fun j h g p l r => (b.heap j h g p l r).trans (a.heap j h g p l r)⟩

theorem Frame.up {e : Nat} (a : Frame d (2*i+e) s t) (he : e < 2) : Frame d i s t :=
  ⟨a.sp,a.mem,fun j h g => a.heap j h fun x => g (x.upZ he)⟩

theorem Frame.addRefs (a : Frame d i s t) (il : 1 ≤ i) (ih : i < d.width)
    (sp : u.getReg .x2 = t.getReg .x2)
    (m : MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] t u) :
    Frame d i s u := by
  have bounds := d.bounds
  apply a.trans

  refine ⟨sp,Top.out_sub m ?_,?_⟩
  · intro r hr
    refine ⟨(0x60040,cell (2*d.width)),by simp [ranges],?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> unfold cell <;> dsimp <;> omega
  · intro j hj g p l r
    have nl : j ≠ 2*i := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i)).upZ (e := 0) (by decide))
    have nr : j ≠ 2*i+1 := fun eq => g (eq.symm ▸ (Sub.reflZ (2*i+1)).upZ (e := 1) (by decide))
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
theorem Frame.of_row (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (sp : t.getReg .x2 = s.getReg .x2)
    (m : MemEqOutside [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),
      (0xeda000,0xf0a000)] s t) : Frame d i s t := by
  have bounds := d.bounds
  have low := (h.1 i il ih).2.1
  have high := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  refine ⟨sp,Top.out_sub m ?_,?_⟩
  · simp only [ranges,List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
      implies_true,and_true,false_and,exists_false,or_false,cell]
    omega
  · intro j hj g p l r
    have ne : i ≠ j := by first | exact g | rintro rfl; exact g (Sub.reflZ _)
    apply m
    unfold cell at *
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp; omega
theorem Slot.index (a : Slot s t i) (h : Index s i j) : Index t i j :=
  (a _ (by omega) (by omega)).trans h

theorem Written.move {x : Node} (w : Written s i j x) (a : Slot s t i) : Written t i j x := by
  obtain ⟨⟨l,r,h⟩,ix⟩ := w
  simp only [Written,NodeAt,W,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16] at *
  exact ⟨⟨(a _ le_rfl (by omega)).trans l,(a _ (by omega) (by omega)).trans r,
    (a _ (by omega) (by omega)).trans h⟩,(a _ (by omega) (by omega)).trans ix⟩

def Placed (s : MachineState) : VT → Nat → Prop
  | .low x n _, i => i < 2048 ∧ Written s i n x
  | .up x l r _, i => i < 2048 ∧ (∃ j, Written s i j x) ∧ Placed s l (2*i) ∧ Placed s r (2*i+1)

theorem Placed.move {x : VT} (a : Placed s x i)
    (m : ∀ j, j < 2048 → Sub i j → Slot s t j) : Placed t x i := by
  induction x generalizing i with
  | low => exact ⟨a.1,a.2.move (m i a.1 (Sub.reflZ _))⟩
  | up _ _ _ _ hl hr =>
    obtain ⟨b,⟨j,w⟩,l,r⟩ := a
    exact ⟨b,⟨j,w.move (m i b (Sub.reflZ _))⟩,
      hl l fun k h g => m k h (g.upZ (e := 0) (by decide)),
      hr r fun k h g => m k h (g.upZ (e := 1) (by decide))⟩

theorem Placed.output {x : VT} (a : Placed s x i) : VTAt s 0x60000 x i := by
  have base (i : Nat) : (0x60000 : Word) + BitVec.ofNat 64 (32*i) = W (cell i) := ad8 _ _
  induction x generalizing i with
  | low =>
    rw [VTAt,base,show (0x60000 : Word) + BitVec.ofNat 64 (32*i+24) = W (cell i+24) by
      unfold cell W; rw [Nat.add_assoc]; exact ad8 _ _]
    exact a.2
  | up _ _ _ _ hl hr =>
    rw [VTAt,base]
    exact ⟨a.2.1.choose_spec.1,hl a.2.2.1,hr a.2.2.2⟩

def edits (d : WalkPlan) (i : Nat) :=
  [(cell i,cell i+32),(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)]

def nodes : Tr → Nat
  | .tip _ => 1
  | .join _ _ l r => nodes l + nodes r + 1

theorem node_bound {layer : Fin 4} {tr : Tr} {k x : Nat} (loc : Located layer tr i k x) :
    nodes tr + 1 ≤ 2^(k+1) := by
  induction tr generalizing i k x with
  | tip =>
    rw [nodes,pow_succ]
    have := Nat.two_pow_pos k
    omega
  | join m n l r hl hr =>
    obtain ⟨pos,_,a,b⟩ := loc.join
    have l' := hl a
    have r' := hr b
    rw [Nat.sub_add_cancel pos] at l' r'
    rw [nodes,pow_succ]
    omega

def twinsUnpack : List (BitVec 32) := [
  0x018a3303#32,0xfff30313#32,0x00131393#32,0x006383b3#32,0x00339393#32,0x015383b3#32,
  0x0003b683#32,0x0083b703#32,0x0103e783#32,0x0107d813#32,0x03079793#32,0x0307d793#32,
  0x00da3023#32,0x00ea3423#32,0x000a3823#32,0x006a3c23#32,0x00008067#32]

def pubSub : List (BitVec 32) := [
  0x00035383#32,0x0274a023#32,0x0018c893#32,0x0114ae23#32,0x002e5303#32,0x02030063#32,
  0x00131393#32,0x006383b3#32,0x00339393#32,0x007803b3#32,0xfe838393#32,0x00f3aa23#32,
  0x000e5303#32,0x01079393#32,0x0063e3b3#32,0x00031463#32,0x00f3e3b3#32,0x007e2023#32,
  0x000e8067#32]

def ownerHoleS1 : List (BitVec 32) := [
  0x00100313#32,0x5262b823#32,0x5262bc23#32,0x00659493#32,0x000503b7#32,0x007484b3#32,
  0x01000a93#32,0x00100b13#32,0x2000ebb7#32,0x300b8b93#32,0x00068c13#32,0x00002cb7#32,
  0x00400a13#32,0x00000993#32,0x2440006f#32]

def ownerHoleS2 : List (BitVec 32) := [
  0x0005c937#32,0x40090913#32,0xa20ff06f#32]

def batchBuildCodeP5 : List (BitVec 32) := [
  0x05458463#32,0x0005d603#32,0x17500eef#32,0x00030e13#32,0x004e6303#32,0x03031393#32,
  0x0303d393#32,0x0077aa23#32,0x01035313#32,0x0013be93#32,0x40660f33#32,0x03df0f33#32,
  0x01e30333#32,0x01031313#32,0x00c36333#32,0x006e2223#32,0x00258593#32,0xfbdff06f#32]

/-- The signer returns to the schedule after building a bucket list. Compare
the row address with stateAddr 1 to distinguish a root from an interior node. -/
def buildDispatch : List (BitVec 32) := [0x00040337#32, 0x04030313#32, 0x04649263#32, 0x000a8513#32, 0xab9ff06f#32]

def buildRootArgsCodeP5 : List (BitVec 32) := [0x53c0006f#32, 0x000c0613#32, 0x00000893#32]

def batchRootCodeP5 : List (BitVec 32) := [
  0x00060c63#32,0x12500eef#32,0x00035383#32,0x00039a63#32,0x0147e603#32,0xfedff06f#32]

def batchMatchCodeP5 := batchBuildCodeP5 ++ buildRootArgsCodeP5 ++ batchRootCodeP5

def leftBodyP5 := batchLeftPrepareCode ++ indexCode ++ [0x000e8067#32]

def body : List (BitVec 32) := [
  0x0c0c0a63#32,0x00100d13#32,0x00040937#32,0x000609b7#32,0x0589bc23#32,0x0799bc23#32,
  0x00200413#32,0x00641493#32,0x012484b3#32,0x00541a13#32,0x013a0a33#32,0x4940006f#32,
  0x020d0063#32,0x0184ec83#32,0x000a8693#32,0x00eda537#32,0x00ef25b7#32,0x00000893#32,
  0x090000ef#32,0x08089463#32,0x22c000ef#32,0x00080e63#32,0x00141413#32,0x00541393#32,
  0x013383b3#32,0x00f3bc23#32,0x0303bc23#32,0xfb1ff06f#32,0x00100293#32,0x44540263#32,
  0x00147313#32,0x00031663#32,0x00140413#32,0xf99ff06f#32,0x00145413#32,0xfe5ff06f#32,
  0x00100313#32,0x5262b823#32,0x5262bc23#32,0x00659493#32,0x000503b7#32,0x007484b3#32,
  0x01000a93#32,0x00100b13#32,0x2000ebb7#32,0x300b8b93#32,0x00068c13#32,0x00002cb7#32,
  0x00400a13#32,0x00000993#32,0x2440006f#32,0x00100513#32]

def rootDisp : List (BitVec 32) := [0xc00d5ae3#32, 0xe74ff06f#32]
def visitLoad : List (BitVec 32) := [0x0084ea83#32, 0xb60d56e3#32]

structure Link (im : Image) (base : Word) : Prop where
  dispSite : CodeAt im (base+1208) rootDisp
  loadSite : CodeAt im (base+1216) visitLoad
  code : CodeAt im base body
  sort : CodeAt im (base+216) CODE_sort
  unpack : CodeAt im (base+636) twinsUnpack

shrincs_block bgate := symRun ⟨true⟩ ((body.drop 0).take 1) 0x1000#64 1
shrincs_block bmode := symRun ⟨true⟩ ((body.drop 1).take 1) 0x1000#64 1
shrincs_block binit := symRun ⟨true⟩ ((body.drop 2).take 5) 0x1000#64 5
shrincs_block bvisit := symRun ⟨true⟩ ((body.drop 7).take 4) 0x1000#64 4
shrincs_block btoLoad := symRun ⟨true⟩ ((body.drop 11).take 1) 0x1000#64 1
shrincs_block bbase := symRun ⟨true⟩ visitLoad 0x1000#64 2
shrincs_block bsplit := symRun ⟨true⟩ ((body.drop 12).take 1) 0x1000#64 1
shrincs_block bargs := symRun ⟨true⟩ ((body.drop 13).take 5) 0x1000#64 5
shrincs_block btest := symRun ⟨true⟩ ((body.drop 19).take 1) 0x1000#64 1
shrincs_block bindex := symRun ⟨true⟩ ((twinsUnpack.drop 0).take 6) 0x1000#64 6
shrincs_block bvalue := symRun ⟨true⟩ ((twinsUnpack.drop 6).take 6) 0x1000#64 6
shrincs_block bwrite4 := symRun ⟨true⟩ ((twinsUnpack.drop 12).take 4) 0x1000#64 4
shrincs_block bwriteBr := symRun ⟨true⟩ ((body.drop 21).take 1) 0x1000#64 1
shrincs_block bdescend := symRun ⟨true⟩ ((body.drop 22).take 3) 0x1000#64 3
shrincs_block brefs := symRun ⟨true⟩ ((body.drop 25).take 3) 0x1000#64 3
shrincs_block bdone := symRun ⟨true⟩ ((body.drop 28).take 2) 0x1000#64 2
shrincs_block bparity := symRun ⟨true⟩ ((body.drop 30).take 2) 0x1000#64 2
shrincs_block bright := symRun ⟨true⟩ ((body.drop 32).take 2) 0x1000#64 2
shrincs_block bup := symRun ⟨true⟩ ((body.drop 34).take 2) 0x1000#64 2
shrincs_block broot := symRun ⟨true⟩ (rootDisp.take 1) 0x1000#64 1
shrincs_block brootWin := symRun ⟨true⟩ (rootDisp.drop 1) 0x1000#64 1
shrincs_block bsuccess := symRun ⟨true⟩ ((body.drop 51).take 1) 0x1000#64 1

variable {im : Image} {base : Word} {s t u : MachineState} {i j eb n : Nat}

theorem visit (hc : Link im base) (pc : s.pc = base+28) (a : At s i) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base+44 ∧ RegsPreserved [.x9,.x20] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x20 = W (cell i) := by
  refine ⟨_,symRun_reloc bvisit rfl (CodeAt.sub hc.code 7 4 (by decide)) s pc trivial,bv_reloc_off base 28 4112 44 rfl,
    SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,bvisit.res,RegFile.get,E.eval,BinOp.eval,a.id,a.table,a.heap]
    apply BitVec.eq_of_toNat_eq
    simp [W,stateAddr,cell,Nat.shiftLeft_eq]
    omega

theorem twinsUnpack_run {sub : Word} (hc : CodeAt im sub twinsUnpack) (pc : s.pc = sub)
    (hi : i < 2048) (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb)
    (sel : Index s i j) (al : eb%8 = 0) (bound : eb+24*(j+1) ≤ MEMORY_BYTES)
    {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 17 17 t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16] s t ∧
      MemEqOutside [(cell i,cell i+32)] s t ∧ Written t i j e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have c0 : CodeAt im sub ((twinsUnpack.drop 0).take 6) := by
    have h := CodeAt.sub hc 0 6 (by decide); rwa [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at h
  have r1 := symRun_reloc bindex rfl c0 s pc (by
    simp only [Result.obligs,bindex.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p,W,bv_ofNat_add (cell i) 24]
    exact ok (by unfold cell; omega) (by unfold cell MEMORY_BYTES; omega))
  let z1 := bindex.res.st.toState s (bindex.res.pc.eval s + (sub-4096#64))
  have g1 : RegsPreserved [.x6,.x7] s z1 := SymState.regsPreserved rfl s _
  have m1 : ∀ a, z1.getMem a = s.getMem a := fun _ => rfl
  have read : s.getMem (s.getReg .x20+24#64) = W (j+1) := by rw [p,W,bv_ofNat_add (cell i) 24]; exact sel
  have x6 : z1.getReg .x6 = W j := by
    change s.getMem (s.getReg .x20+24#64) + 18446744073709551615#64 = _; rw [read]; exact ofN_dec
  have x7 : z1.getReg .x7 = W (eb+24*j) := by
    simp only [z1,SymState.toState_getReg,bindex.res,RegFile.get,E.eval,BinOp.eval,read,W,ofN_dec,b]
    change (W j <<< 1 + W (j+1) + 18446744073709551615#64) <<< 3 + W eb = _
    rw [BitVec.add_assoc (W j <<< 1),ofN_dec,t24,BitVec.add_comm,bv_ofNat_add]
  have p1 : z1.pc = sub+24 := bv_reloc_pc0 sub 24
  have r2 := symRun_reloc bvalue rfl (CodeAt.sub hc 6 6 (by decide)) z1 p1 (by
    simp only [Result.obligs,bvalue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x7,W,
      accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let z2 := bvalue.res.st.toState z1 (bvalue.res.pc.eval z1 + ((sub+24)-4096#64))
  have g2 : RegsPreserved [.x13,.x14,.x15,.x16] z1 z2 := SymState.regsPreserved rfl z1 _
  have m2 : ∀ a, z2.getMem a = s.getMem a := fun _ => rfl
  have p2 : z2.pc = sub+48 := bv_reloc_off sub 24 4120 48 rfl
  obtain ⟨⟨lo,hi',z⟩,bits,bl,br⟩ := rec'
  unfold lw at bits
  have x13 : z2.getReg .x13 = nodeLo0 e.v := by
    simp only [z2,SymState.toState_getReg,bvalue.res,RegFile.get,E.eval,BinOp.eval,x7,m1,W]; exact lo
  have x14 : z2.getReg .x14 = nodeLo1 e.v := by
    simp only [z2,SymState.toState_getReg,bvalue.res,RegFile.get,E.eval,BinOp.eval,x7,m1,W,
      bv_ofNat_add (eb+24*j) 8]; exact hi'
  have x15 : z2.getReg .x15 = W e.li := by
    simp only [z2,SymState.toState_getReg,bvalue.res,RegFile.get,E.eval,BinOp.eval,x7,m1,W,
      bv_ofNat_add (eb+24*j) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,extractWord32,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; omega
  have x16 : z2.getReg .x16 = W e.ri := by
    simp only [z2,SymState.toState_getReg,bvalue.res,RegFile.get,E.eval,BinOp.eval,x7,m1,W,
      bv_ofNat_add (eb+24*j) 16]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,extractWord32,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]; omega
  have p20 : z2.getReg .x20 = W (cell i) := (g2 _ (by decide)).trans ((g1 _ (by decide)).trans p)
  have ix : z2.getReg .x6 = W j := (g2 _ (by decide)).trans x6
  have r3 := symRun_reloc bwrite4 rfl (CodeAt.sub hc 12 4 (by decide)) z2 p2 (by
    simp only [Result.obligs,bwrite4.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,p20,W,cell,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let z3 := bwrite4.res.st.toState z2 (bwrite4.res.pc.eval z2 + ((sub+48)-4096#64))
  have g3 : ∀ r, z3.getReg r = z2.getReg r := fun r => SymState.regsPreserved (clob := []) rfl z2 _ r (by simp)
  have p3 : z3.pc = sub+64 := bv_reloc_off sub 48 4112 64 rfl
  have r4 := Steps.of_ret hc 16 rfl z3 p3
  let t := z3.setPC (z3.getReg .x1 &&& ~~~1#64)
  have mem (q : Word) : t.getMem q =
      if q = W (cell i+24) then W j else if q = W (cell i+16) then 0
      else if q = W (cell i+8) then nodeLo1 e.v else if q = W (cell i) then nodeLo0 e.v
      else s.getMem q := by
    change z3.getMem q = _
    simp only [z3,SymState.toState_getMem,bwrite4.res,memEval,Addr.eval,E.eval,
      p20,ix,x13,x14,W,BitVec.add_zero,bv_ofNat_add (cell i) 8,bv_ofNat_add (cell i) 16,
      bv_ofNat_add (cell i) 24,m2]
    rfl
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 24) (hy : y ≤ 24) :
      W (cell i+x) ≠ W (cell i+y) := by
    intro eq; rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,BitVec.toNat_ofNat] at eq; unfold cell at eq; omega
  have g : RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16] s z3 :=
    fun r hr => (g3 r).trans ((g1.trans g2 (by decide) (by decide)) r hr)
  refine ⟨t,((r1.trans r2).trans r3).trans r4,by change z3.getReg .x1 &&& ~~~1#64 = _; rw [g .x1 (by decide)],
    fun r hr => g r hr,?_,⟨⟨?_,?_,?_⟩,by rw [mem,if_pos rfl]⟩,(g3 .x15).trans x15,(g3 .x16).trans x16⟩
  · intro q h
    have hh : q.toNat < cell i ∨ cell i+32 ≤ q.toNat := h _ (List.mem_cons_self ..)
    have miss (x : Nat) (hx : x ≤ 24) : q ≠ W (cell i+x) := by
      intro eq; rw [eq,W,bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hh; omega
    rw [mem,if_neg (miss 24 (by decide)),if_neg (miss 16 (by decide)),if_neg (miss 8 (by decide)),
      if_neg (show q ≠ W (cell i) from miss 0 (by decide))]
  · have ne0 (x : Nat) (hx : x ≠ 0) (hy : x ≤ 24) : W (cell i) ≠ W (cell i+x) := ne 0 x (Ne.symm hx) (by decide) hy
    rw [mem,if_neg (ne0 24 (by decide) (by decide)),
      if_neg (ne0 16 (by decide) (by decide)),if_neg (ne0 8 (by decide) (by decide)),if_pos rfl]
  · rw [show W (cell i)+8#64 = W (cell i+8) from ad8 _ _,mem,
      if_neg (ne 8 24 (by decide) (by decide) (by decide)),if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · rw [show W (cell i)+16#64 = W (cell i+16) from ad8 _ _,mem,
      if_neg (ne 16 24 (by decide) (by decide) (by decide)),if_pos rfl,z]; rfl

theorem unpackWrite (hc : Link im base) (pc : s.pc = base+80) (hi : i < 2048)
    (p : s.getReg .x20 = W (cell i)) (b : s.getReg .x21 = W eb) (sel : Index s i j)
    (al : eb%8 = 0) (bound : eb+24*(j+1) ≤ MEMORY_BYTES) {e : PEnt} (rec' : EntAt s eb j e) :
    ∃ t, Steps im s 19 19 t ∧ t.pc = (if e.ri = 0 then base+112 else base+88) ∧
      RegsPreserved [.x1,.x6,.x7,.x13,.x14,.x15,.x16] s t ∧
      MemEqOutside [(cell i,cell i+32)] s t ∧ Written t i j e.v ∧
      t.getReg .x15 = W e.li ∧ t.getReg .x16 = W e.ri := by
  have call := Steps.of_jal_ra (off := 556) ((CodeAt.fetch_at hc.code 20 0x22c000ef#32 rfl s pc).trans rfl)
  let u := (s.setReg .x1 (s.pc+4#64)).setPC (s.pc+signExtend21 556)
  have pu : u.pc = base+636 := by change s.pc+556#64 = _; rw [pc,BitVec.add_assoc]; rfl
  have gu : RegsPreserved [.x1] s u := setReg_regsPreserved (clob := [.x1]) (rd := .x1) (by decide) s _
  have ra : u.getReg .x1 &&& ~~~1#64 = base+84 := by
    change (s.setReg .x1 (s.pc+4#64)).getReg .x1 &&& ~~~1#64 = _
    rw [MachineState.getReg_setReg_eq (by decide),pc,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.code.2.1; rw [BitVec.toNat_add,show (80+4#64).toNat = 84 from rfl]; omega
  obtain ⟨v,rv,pv,gv,mv,wr,li,ri⟩ := twinsUnpack_run hc.unpack pu hi
    ((gu _ (by decide)).trans p) ((gu _ (by decide)).trans b) sel al bound rec'
  have br := symRun_reloc bwriteBr rfl (CodeAt.sub hc.code 21 1 (by decide)) v (pv.trans ra) trivial
  let t := bwriteBr.res.st.toState v (bwriteBr.res.pc.eval v + ((base+84)-4096#64))
  have gt : ∀ r, t.getReg r = v.getReg r := fun r => SymState.regsPreserved (clob := []) rfl v _ r (by simp)
  have lt := rec'.2.2.2
  have iff0 : W e.ri = 0#64 ↔ e.ri = 0 := by
    rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat,show (0#64 : Word).toNat = 0 from rfl]; omega
  refine ⟨t,(call.trans rv).trans br,?_,fun r hr => (gt r).trans ((gu.trans gv (by decide) (by decide)) r hr),
    mv,wr,(gt .x15).trans li,(gt .x16).trans ri⟩
  simp only [t,SymState.toState_pc,bwriteBr.res,E.eval,CmpOp.eval,beq_iff_eq,ri,iff0]
  change (if e.ri = 0 then 4124#64 else 4100#64) + _ = _
  by_cases h : e.ri = 0
  · rw [if_pos h,if_pos h]; exact bv_reloc_off base 84 4124 112 rfl
  · rw [if_neg h,if_neg h]; exact bv_reloc_off base 84 4100 88 rfl

variable {im : Image} {s t u : MachineState} {i j eb n : Nat}

theorem descend (hc : Link im base) (pc : s.pc = base+88) (a : At s i) (hi : i < 1024)
    {l r : Nat} (x : s.getReg .x15 = W (l+1)) (y : s.getReg .x16 = W (r+1)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = base+28 ∧ At t (2*i) ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x26 = s.getReg .x26 ∧
      MemEqOutside [(cell (2*i)+24,cell (2*i)+32),(cell (2*i+1)+24,cell (2*i+1)+32)] s t ∧
      Index t (2*i) l ∧ Index t (2*i+1) r := by
  have pre := symRun_reloc bdescend rfl (CodeAt.sub hc.code 22 3 (by decide)) s pc trivial
  let u := bdescend.res.st.toState s (bdescend.res.pc.eval s + ((base+88)-4096#64))
  have addr : u.getReg .x7 = W (cell (2*i)) := by
    change (s.getReg .x8 <<< 1) <<< 5 + s.getReg .x19 = _
    rw [a.id,a.heap]
    apply BitVec.eq_of_toNat_eq
    simp [W,cell,Nat.shiftLeft_eq]; omega
  have run := symRun_reloc brefs rfl (CodeAt.sub hc.code 25 3 (by decide)) u (bv_reloc_off base 88 4108 100 rfl) (by
    simp only [Result.obligs,brefs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr,W,cell,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := brefs.res.st.toState u (brefs.res.pc.eval u + ((base+100)-4096#64))
  have mem (q : Word) : t.getMem q =
      if q = W (cell (2*i+1)+24) then W (r+1)
      else if q = W (cell (2*i)+24) then W (l+1) else s.getMem q := by
    have eq : cell (2*i+1)+24 = cell (2*i)+56 := by unfold cell; omega
    simp only [t,SymState.toState_getMem,brefs.res,memEval,Addr.eval,E.eval,
      addr,W,bv_ofNat_add (cell (2*i)) 24,bv_ofNat_add (cell (2*i)) 56,eq]
    unfold W at x y
    rw [← x,← y]; rfl
  refine ⟨t,pre.trans run,bv_reloc_off base 100 4024 28 rfl,⟨?_,a.table,a.heap⟩,rfl,rfl,?_,?_,?_⟩
  · change s.getReg .x8 <<< 1 = _
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftLeft_eq]; omega
  · intro p hp
    have miss (k : Nat) (hk : k = 2*i ∨ k = 2*i+1) : p ≠ W (cell k+24) := by
      have far : p.toNat < cell k+24 ∨ cell k+32 ≤ p.toNat :=
        hp (cell k+24,cell k+32) (by rcases hk with rfl|rfl <;> simp)
      rintro rfl
      rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)] at far
      omega
    rw [mem,if_neg (miss _ (Or.inr rfl)),if_neg (miss _ (Or.inl rfl))]
  · rw [Index,mem,if_neg,if_pos rfl]
    intro eq; simp only [W,← BitVec.toNat_inj,BitVec.toNat_ofNat,cell] at eq
    omega
  · rw [Index,mem,if_pos rfl]

theorem back (hc : Link im base) (pc : s.pc = base+112) {b : Nat} (hb : b < 2)
    (lo : 1 ≤ i) (hi : i < 1024) (a : At s (2*i+b)) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = (if b = 0 then base+28 else base+112) ∧
      At t (if b = 0 then 2*i+1 else i) ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x26 = s.getReg .x26 ∧
      ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_reloc bdone rfl (CodeAt.sub hc.code 28 2 (by decide)) s pc trivial
  let u := bdone.res.st.toState s (bdone.res.pc.eval s + ((base+112)-4096#64))
  have ne : W (2*i+b) ≠ 1#64 := by
    intro eq; rw [← BitVec.toNat_inj,W,BitVec.toNat_ofNat] at eq; change _ = 1 at eq; omega
  have pu : u.pc = base+120 := by
    simp [u,SymState.toState_pc,bdone.res,E.eval,CmpOp.eval,a.id,ne]
    exact bv_reloc_off base 112 4104 120 rfl
  have q := symRun_reloc bparity rfl (CodeAt.sub hc.code 30 2 (by decide)) u pu trivial
  let v := bparity.res.st.toState u (bparity.res.pc.eval u + ((base+120)-4096#64))
  have low : u.getReg .x8 &&& 1#64 = W b := by
    change s.getReg .x8 &&& 1#64 = W b
    rw [a.id,show 1#64 = BitVec.ofNat 64 (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod,bv_ofNat_toNat_of_lt (by omega)]
    omega
  have pv : v.pc = if b = 0 then base+128 else base+136 := by
    simp only [v,SymState.toState_pc,bparity.res,E.eval,CmpOp.eval,BinOp.eval,low]
    interval_cases b
    · exact bv_reloc_off base 120 4104 128 rfl
    · exact bv_reloc_off base 120 4112 136 rfl
  interval_cases b
  · refine ⟨_,(p.trans q).trans (symRun_reloc bright rfl (CodeAt.sub hc.code 32 2 (by decide)) v pv trivial),
      bv_reloc_off base 128 3996 28 rfl,⟨?_,a.table,a.heap⟩,rfl,rfl,fun _ => rfl⟩
    change s.getReg .x8 + 1#64 = W (2*i+1)
    rw [a.id]; exact ad8 _ _
  · refine ⟨_,(p.trans q).trans (symRun_reloc bup rfl (CodeAt.sub hc.code 34 2 (by decide)) v pv trivial),
      bv_reloc_off base 136 4072 112 rfl,⟨?_,a.table,a.heap⟩,rfl,rfl,fun _ => rfl⟩
    change s.getReg .x8 >>> 1 = W i
    rw [a.id]
    apply BitVec.eq_of_toNat_eq
    simp [W,Nat.shiftRight_eq_div_pow]; omega

theorem load (hc : Link im base) (pc : s.pc = base+44)
    (flag : s.getReg .x26 = 0 ∨ s.getReg .x26 = 1)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (addr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if s.getReg .x26 = 0 then base+80 else base+52) ∧
      RegsPreserved [.x21] s t ∧ (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb := by
  have jump := symRun_reloc btoLoad rfl (CodeAt.sub hc.code 11 1 (by decide)) s pc trivial
  let u := btoLoad.res.st.toState s (btoLoad.res.pc.eval s + ((base+44)-4096#64))
  have pu : u.pc = base+1216 := bv_reloc_off base 44 5268 1216 rfl
  have run := symRun_reloc bbase rfl hc.loadSite u pu (by
    have r : u.getReg .x9 = W (stateAddr i) := row
    simp only [Result.obligs,bbase.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,r,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := bbase.res.st.toState u (bbase.res.pc.eval u + ((base+1216)-4096#64))
  have pv : v.pc = base+48 := by
    have eq : bbase.res.pc.eval u = 2928#64 := by
      have f : u.getReg .x26 = 0 ∨ u.getReg .x26 = 1 := flag
      rcases f with h | h <;> simp only [bbase.res,E.eval,h] <;> decide
    change bbase.res.pc.eval u + _ = _
    rw [eq]; exact bv_reloc_off base 1216 2928 48 rfl
  have last := symRun_reloc bsplit rfl (CodeAt.sub hc.code 12 1 (by decide)) v pv trivial
  refine ⟨_,(jump.trans run).trans last,?_,?_,fun _ => rfl,?_⟩
  · rw [SymState.toState_pc]
    change (if s.getReg .x26 == 0#64 then 4128#64 else 4100#64) + _ = _
    by_cases h : s.getReg .x26 = 0
    · simpa [h] using bv_reloc_off base 48 4128 80 rfl
    · simpa [show s.getReg .x26 ≠ 0#64 from h] using bv_reloc_off base 48 4100 52 rfl
  · have g1 : RegsPreserved [] s u := SymState.regsPreserved rfl s _
    have g2 : RegsPreserved [.x21] u v := SymState.regsPreserved rfl u _
    have g : RegsPreserved [.x21] s v := g1.trans g2 (by decide) (by decide)
    exact g.trans
      (SymState.regsPreserved (clob := []) rfl v _) (by decide) (by decide)
  · change v.getReg .x21 = _
    have r : u.getReg .x9 = W (stateAddr i) := row
    have m : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
    simp only [v,SymState.toState_getReg,bbase.res,RegFile.get,E.eval,BinOp.eval,r,m,W,bv_ofNat_add (stateAddr i) 8]
    rw [← addr,W]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]

theorem call (hc : Link im base) (pc : s.pc = base+52)
    (row : s.getReg .x9 = W (stateAddr i)) (hi : i < 2048)
    (cnt : countAt s (stateAddr i) = n) (addr : s.getReg .x21 = W eb) :
    ∃ t, Steps im s 6 6 t ∧ t.pc = base+216 ∧
      RegsPreserved [.x1,.x10,.x11,.x13,.x17,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = base+76 ∧
      t.getReg .x25 = W n ∧ t.getReg .x10 = 0xeda000 ∧ t.getReg .x11 = 0xef2000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 := by
  have run := symRun_reloc bargs rfl (CodeAt.sub hc.code 13 5 (by decide)) s pc (by
    simp only [Result.obligs,bargs.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := bargs.res.st.toState s (bargs.res.pc.eval s + ((base+52)-4096#64))
  have pv : v.pc = base+72 := bv_reloc_off base 52 4116 72 rfl
  have go := Steps.of_jal_ra (off := 144) ((CodeAt.fetch_at hc.code 18 0x090000ef#32 rfl v pv).trans rfl)
  refine ⟨_,run.trans go,?_,?_,fun _ => rfl,?_,?_,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 144 = _
    rw [pv,BitVec.add_assoc]; rfl
  · have g : RegsPreserved [.x10,.x11,.x13,.x17,.x25] s v := SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp at hr)).trans (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.code.2.1
    rw [BitVec.toNat_add,show (72+4#64).toNat = 76 from rfl]; omega
  · change v.getReg .x25 = _
    simp only [v,SymState.toState_getReg,bargs.res,RegFile.get,E.eval,BinOp.eval,row,W,bv_ofNat_add (stateAddr i) 24]
    rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact addr

theorem test (hc : Link im base) (pc : s.pc = base+76) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x17 = 0 then base+80 else base+212) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc btest rfl (CodeAt.sub hc.code 19 1 (by decide)) s pc trivial,?_,
    fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp),fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x17 != 0#64 then 4232#64 else 4100#64) + _ = _
  by_cases h : s.getReg .x17 = 0
  · simpa [h] using bv_reloc_off base 76 4100 80 rfl
  · simpa [show s.getReg .x17 ≠ 0#64 from h] using bv_reloc_off base 76 4232 212 rfl

variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}

def Marked (s : MachineState) (eb : Nat) (es : List PEnt) :=
  EntsAt s eb es ∧ ∀ j < es.length, ¬ Twin es j → fld 48 s eb j = 0

theorem Marked.move (a : Marked s eb es) (m : Eqr s t eb (eb+24*es.length)) :
    Marked t eb es :=
  ⟨a.1.congr m,fun j hj h => (fld_congr m hj).trans (a.2 j hj h)⟩

structure Keep (d : WalkPlan) (active : Bool) (s t : MachineState) : Prop where
  rows : Eqr s t 0x40000 0x60000
  lists : ∀ i, 2 ≤ i → i < 2*d.width → ∀ es : List PEnt, es.length ≤ d.capacity i →
    countAt s (stateAddr i) = es.length → Marked s (d.entry i) es →
      Marked t (d.entry i) es ∧ ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j
  copy : active = false → Eqr s t 0x700000 d.limit
  stable : MemEqOutside [(0x60000,0x70000),(0x700000,d.bucket 1),(0xeda000,0xf0a000)] s t

theorem Keep.count (a : Keep d active s t) (ih : i < 2*d.width) :
    countAt t (stateAddr i) = countAt s (stateAddr i) := by
  have b := d.bounds
  unfold countAt
  rw [a.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]

theorem Keep.trans (a : Keep d active s t) (b : Keep d active t u) : Keep d active s u :=
  ⟨fun p l h => (b.rows p l h).trans (a.rows p l h),
    fun i il ih es r c m =>
      let x := a.lists i il ih es r c m
      let y := b.lists i il ih es r ((a.count ih).trans c) x.1
      ⟨y.1,fun j hj => (y.2 j hj).trans (x.2 j hj)⟩,
    fun f p l h => (b.copy f p l h).trans (a.copy f p l h),a.stable.trans b.stable⟩

theorem Keep.same (m : ∀ p, t.getMem p = s.getMem p) : Keep d active s t :=
  ⟨fun _ _ _ => m _,fun _ _ _ _ _ _ h =>
    ⟨h.move (fun _ _ _ => m _),fun _ _ => by unfold fld lw; rw [m]⟩,fun _ _ _ _ => m _,fun p _ => m p⟩

theorem Keep.heap (v : d.Valid) (m : MemEqOutside [(0x60000,0x70000)] s t) :
    Keep d active s t := by
  have b := d.bounds
  refine ⟨Eqr.of_out m (by decide) (by simp),?_,fun _ =>
    Eqr.of_out m (by unfold MEMORY_BYTES; omega) (by simp),fun p hp => m p fun x hx => hp x (by simp at hx; simp [hx])⟩
  intro i il ih es room cnt data
  have lo := (v.1 i il ih).2.1
  have hi := WalkPlan.entry_room v il ih
  have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
  have q : Eqr s t (d.entry i) (d.entry i+24*es.length) :=
    Eqr.of_out m (by unfold MEMORY_BYTES; omega) (by simp; omega)
  exact ⟨data.move q,fun _ hj => fld_congr q hj⟩

theorem Keep.sorted (v : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width) (limit : d.capacity i ≤ 10260)
    (room : es.length ≤ d.capacity i) (cnt : countAt s (stateAddr i) = es.length)
    (a : EntsAt s (d.entry i) es) (b : Marked t (d.entry i) es)
    (links : ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j)
    (mem : MemEqOutside [(0xeda000,0xeda000+8*es.length),(0xef2000,0xef2000+8*es.length),
      (d.entry i,d.entry i+24*es.length)] s t) : Keep d true s t := by
  have bounds := d.bounds
  have low := (v.1 i il ih).2.1
  have stable : MemEqOutside [(0x60000,0x70000),(0x700000,d.bucket 1),(0xeda000,0xf0a000)] s t := by
    have := WalkPlan.entry_room v il ih
    have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
    have size : es.length ≤ 10260 := room.trans limit
    intro p hp
    apply mem
    simp at hp ⊢
    omega
  refine ⟨Eqr.of_out mem (by decide) (by simp; omega),?_,by simp,stable⟩
  intro k kl kh xs size read data
  by_cases eq : i = k
  · subst k
    have len := read.symm.trans cnt
    refine ⟨?_,fun j hj => links j (by omega)⟩
    constructor
    · intro j hj
      have h := a j (by omega)
      have g := b.1 j (by omega)
      have f := data.1 j hj
      exact ⟨⟨g.1.1.trans (h.1.1.symm.trans f.1.1),
        g.1.2.1.trans (h.1.2.1.symm.trans f.1.2.1),f.1.2.2⟩,
        g.2.1.trans (h.2.1.symm.trans f.2.1),f.2.2⟩
    · intro j hj no
      have hj' : j < es.length := by omega
      apply b.2 j hj'
      rw [← Top.dup_iff a hj',← len,Top.dup_iff data.1 hj]
      exact no
  · have := (WalkPlan.bucket_room v (i := 1) le_rfl (by omega)).2
    have high := WalkPlan.entry_room v kl kh
    suffices q : Eqr s t (d.entry k) (d.entry k+24*xs.length) from
      ⟨data.move q,fun _ hj => fld_congr q hj⟩
    refine Eqr.of_out mem (by unfold MEMORY_BYTES; omega) ?_
    simp
    rcases lt_or_gt_of_ne eq with e|e
    · have := WalkPlan.slab_before v il e kh; omega
    · have := WalkPlan.slab_before v kl e ih; omega

structure ListAt (d : WalkPlan) (active : Bool) (s : MachineState) (i : Nat)
    (es : List PEnt) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d.entry i
  high : d.entry i+24*es.length ≤ d.limit
  data : EntsAt s (d.entry i) es
  sort : active = true → es.length ≤ d.capacity i ∧ countAt s (stateAddr i) = es.length ∧
    ∀ j < es.length, ¬ Twin es j → fld 48 s (d.entry i) j = 0

theorem ListAt.move (h : ListAt d active s i es) (v : d.Valid) (il : 2 ≤ i)
    (ih : i < 2*d.width) (f : Keep d active s t) : ListAt d active t i es := by
  have b := d.bounds
  have p := f.rows (stateAddr i+8) (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  refine ⟨by rw [W,p]; exact h.ptr,h.high,?_,?_⟩
  · cases active
    · have lo := (v.1 i il ih).2.1
      exact h.data.congr (fun _ l u => f.copy rfl _ (by omega) (lt_of_lt_of_le u h.high))
    · obtain ⟨r,c,m⟩ := h.sort rfl
      exact (f.lists i il ih es r c ⟨h.data,m⟩).1.1
  · intro eq
    obtain ⟨r,c,m⟩ := h.sort eq
    exact ⟨r,(f.count ih).trans c,(f.lists i il ih es r c ⟨h.data,m⟩).1.2⟩

def mode (active : Bool) : Word := if active then 1 else 0
def charge (active : Bool) (n : Nat) := if active then SFit.sortCost n else 0
def bad (active : Bool) (es : List PEnt) := active && !decide (es.map PEnt.v).Nodup

theorem sort (hc : Link im base) (v : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : ListAt d true s i es)
    (pc : s.pc = base+52) (row : s.getReg .x9 = W (stateAddr i)) (eb : s.getReg .x21 = W (d.entry i)) :
    ∃ t k, k ≤ SFit.sortCost (d.capacity i) ∧ Steps im s k k t ∧
      t.pc = (if bad true es then base+212 else base+80) ∧
      RegsPreserved (.x1 :: .x25 :: leafClob) s t ∧ Keep d true s t ∧
      MemEqOutside [(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)] s t := by
  classical
  have bounds := d.bounds
  obtain ⟨cap,cnt,marks⟩ := a.sort rfl
  obtain ⟨w,rw',pw,gw,mw,ra,len,ta,tc,addr,flag⟩ := call hc pc row (by omega) cnt eb
  have data := a.move v il ih (Keep.same mw)
  obtain ⟨x,n,bill,rx,hit,changed,px,gx,mx⟩ := sort_spec hc.sort
    (geometry v il ih cap (by omega)) pw len ta tc addr flag
  have dup : (∃ j < es.length, Dup (keyAt w (d.entry i)) es.length j) ↔ ∃ j < es.length, Twin es j :=
    ⟨fun ⟨j,hj,h⟩ => ⟨j,hj,(Top.dup_iff data.data hj).mp h⟩,
      fun ⟨j,hj,h⟩ => ⟨j,hj,(Top.dup_iff data.data hj).mpr h⟩⟩
  have fields (j : Nat) (hj : j < es.length) : Top.LwM es j
      (w.getMem (W (d.entry i + 24*j + 16))) (x.getMem (W (d.entry i + 24*j + 16))) := by
    unfold Top.LwM W
    rw [(changed j hj).2.2]
    split
    · exact Or.inr ⟨rfl,(Top.dup_iff data.data hj).mp (by assumption)⟩
    · exact Or.inl BitVec.or_zero
  have marked : Marked x (d.entry i) es := by
    constructor
    · intro j hj
      obtain ⟨lo,hi,_⟩ := changed j hj
      have low : lw x (d.entry i) j % 2^32 = lw w (d.entry i) j % 2^32 := (fields j hj).f32.2
      simpa only [EntAt,Val,lo,hi,low] using data.data j hj
    · intro j hj no
      have same := (fields j hj).resolve_right (fun h => no h.2)
      unfold fld lw
      rw [show x.getMem (BitVec.ofNat 64 (d.entry i + 24*j + 16)) = _ from same]
      exact (data.sort rfl).2.2 j hj no
  obtain ⟨y,ry,py,gy,my⟩ := test hc (px.trans ra)
  have cost := sort_cost cap
  refine ⟨y,_,by omega,(rw'.trans rx).trans ry,?_,?_,?_,?_⟩
  · rw [hit] at py
    by_cases h : ∃ j < es.length, Twin es j
    · obtain ⟨j,hj,twin⟩ := h
      have nd : ¬ (es.map PEnt.v).Nodup := fun g => (Top.nodup_iff es).mp g j hj twin
      simpa [bad,nd,if_pos (dup.mpr ⟨j,hj,twin⟩)] using py
    · have nd := (Top.nodup_iff es).mpr fun j hj tw => h ⟨j,hj,tw⟩
      simpa [bad,if_neg (dup.not.mpr h),nd] using py
  · intro r hr
    have g : RegsPreserved (.x1 :: .x25 :: leafClob) s x := gw.trans gx (by decide) (by decide)
    exact (gy r).trans (g r hr)
  · have f := Keep.sorted v il ih room cap (data.sort rfl).2.1 data.data
      marked (fun j hj => (fields j hj).f32.1) mx
    exact ((Keep.same mw).trans f).trans (Keep.same my)
  · intro p out
    refine (my p).trans ((mx p ?_).trans (mw p))
    simp at out ⊢
    omega

variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}
theorem gate (hc : Link im base) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) (a : ListAt d active s i es)
    (pc : s.pc = base+28) (atRow : At s i) (flag : s.getReg .x26 = mode active) :
    ∃ t k, k ≤ charge active (d.capacity i)+8 ∧ Steps im s k k t ∧
      t.pc = (if bad active es then base+212 else base+80) ∧
      At t i ∧ t.getReg .x26 = mode active ∧ t.getReg .x20 = W (cell i) ∧ t.getReg .x21 = W (d.entry i) ∧
      t.getReg .x2 = s.getReg .x2 ∧ Keep d active s t ∧
      MemEqOutside [(d.entry i,d.entry i+24*d.capacity i),(0xeda000,0xf0a000)] s t := by
  have b := d.bounds
  obtain ⟨v,rv,pv,gv,mv,addr,slot⟩ := visit hc pc atRow
  obtain ⟨w,rw',pw,gw,mw,ptr⟩ := load hc pv (by rw [gv _ (by decide),flag]; cases active <;> simp [mode]) addr (by omega) (eb := d.entry i) (by rw [mv]; exact a.ptr)
  have g : RegsPreserved [.x9,.x20,.x21] s w := gv.trans gw (by decide) (by decide)
  have m (p : Word) := (mw p).trans (mv p)
  have atW : At w i := ⟨(g _ (by decide)).trans atRow.id,(g _ (by decide)).trans atRow.table,
    (g _ (by decide)).trans atRow.heap⟩
  have f := (g _ (by decide : Reg.x26 ∉ [Reg.x9,.x20,.x21])).trans flag
  have x20 := (gw _ (by decide)).trans slot
  rw [gv _ (by decide),flag] at pw
  cases active
  · exact ⟨w,8,le_rfl,rv.trans rw',by simpa [mode,bad] using pw,atW,f,x20,ptr,
      g _ (by decide),Keep.same m,fun p _ => m p⟩
  · obtain ⟨t,k,bill,run,pt,gt,keep,mem⟩ := sort hc h il ih room (a.move h il ih (Keep.same m))
      (by simpa [mode] using pw) ((gw _ (by decide)).trans addr) ptr
    exact ⟨t,_,by unfold charge; simp; omega,(rv.trans rw').trans run,pt,
      ⟨(gt _ (by decide)).trans atW.id,(gt _ (by decide)).trans atW.table,(gt _ (by decide)).trans atW.heap⟩,
      (gt _ (by decide)).trans f,(gt _ (by decide)).trans x20,(gt _ (by decide)).trans ptr,
      (gt _ (by decide)).trans (g _ (by decide)),(Keep.same m).trans keep,fun p hp => (mem p hp).trans (m p)⟩

def RowEnd (base : Word) (s : MachineState) (i j : Nat) (e : PEnt) :=
  Written s i j e.v ∧ At s i ∧ s.getReg .x15 = W e.li ∧ s.getReg .x16 = W e.ri ∧
  s.pc = (if e.ri = 0 then base+112 else base+88)

theorem row (hc : Link im base) (h : d.Valid) (il : 2 ≤ i) (ih : i < 2*d.width)
    (room : d.capacity i ≤ 10260) {tip : Bool}
    (a : ListAt d active s i (es.mapIdx (record tip))) (sel : j < es.length)
    (pc : s.pc = base+28) (atRow : At s i) (flag : s.getReg .x26 = mode active) (ix : Index s i j) :
    ∃ t k, k ≤ charge active (d.capacity i)+27 ∧ Steps im s k k t ∧
      Frame d i s t ∧ Keep d active s t ∧ t.getReg .x26 = mode active ∧
      (if bad active es then t.pc = base+212 else RowEnd base t i j (record tip j (es.getD j default))) := by
  have b := d.bounds
  have low := (h.1 i il ih).2.1
  obtain ⟨y,k,bill,run,py,ay,fy,p20,p21,sp,f,m⟩ := gate hc h il ih room a pc atRow flag
  have same : (es.mapIdx (record tip)).map PEnt.v = es.map PEnt.v := by
    apply List.ext_getElem <;> simp [record]
  rw [bad,same] at py
  change y.pc = (if bad active es then base+212 else base+80) at py
  have spend : MemEqOutside (edits d i) s y :=
    fun p hp => m p fun r hr => hp r (List.mem_cons_of_mem _ hr)
  split
  next dup =>
    exact ⟨y,_,by omega,run,Frame.of_row h il ih sp spend,f,fy,by rw [if_pos dup] at py; exact py⟩
  next uniq =>
    rw [if_neg uniq] at py
    have data := a.move h il ih f
    have ent : EntAt y (d.entry i) j (record tip j (es.getD j default)) := by
      have e := data.data j (by simpa using sel)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem sel] using e
    have idx : Index y i j := by
      unfold Index
      rw [m]
      · exact ix
      · rw [W,bv_ofNat_toNat_of_lt (by unfold cell; omega)]
        simp [cell]; omega
    obtain ⟨t,r1,p1,g1,m1,done,li,ri⟩ := unpackWrite hc py (by omega) p20 p21 idx (h.1 i il ih).1
      (by have hi := a.high; rw [List.length_mapIdx] at hi; unfold MEMORY_BYTES; omega) ent
    have keep (q : Reg) (hq : q = .x2 ∨ q = .x8 ∨ q = .x18 ∨ q = .x19 ∨ q = .x26) :
        t.getReg q = y.getReg q := by
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> exact g1 _ (by decide)
    have fh : Keep d active y t := Keep.heap h (Top.out_sub m1 (by
      simp only [List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
        implies_true,and_true,false_and,exists_false,or_false,cell]; omega))
    refine ⟨t,_,by omega,run.trans r1,
      Frame.of_row h il ih ((keep _ (.inl rfl)).trans sp) ?_,
      f.trans fh,(keep _ (by simp)).trans fy,
      done,⟨(keep _ (by simp)).trans ay.id,(keep _ (by simp)).trans ay.table,(keep _ (by simp)).trans ay.heap⟩,
      li,ri,p1⟩
    exact fun p hp => (m1 p (fun r hr => hp r (by simp at hr; simp [hr]))).trans (spend p hp)

variable {im : Image} {base : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {active : Bool} {es : List PEnt}

def budget (active : Bool) (tr : Tr) :=
  (if active then SFit.sortTree false tr else 0) + 48*nodes tr

def Walk (im : Image) (base : Word) (d : WalkPlan) (active : Bool) (orig : MachineState)
    (tr : Tr) (i : Nat) (st : PSt) (j : Nat) :=
  ∀ s, s.pc = base+28 → At s i → Index s i j → s.getReg .x26 = mode active → Keep d active orig s →
    ∃ t k, k ≤ budget active tr ∧ Steps im s k k t ∧ Frame d i s t ∧ Keep d active s t ∧
      t.getReg .x26 = mode active ∧ (if active && st.twins then t.pc = base+212 else
        t.pc = base+112 ∧ At t i ∧ Placed t (st.pick j) i)

theorem pair (hc : Link im base) {tl tr : Tr} {l r : PSt} {x y : Nat}
    (il : 1 ≤ i) (ih : i < d.width)
    (L : Walk im base d active orig tl (2*i) l x) (R : Walk im base d active orig tr (2*i+1) r y)
    (pc : s.pc = base+28) (a : At s (2*i)) (ix : Index s (2*i) x) (iy : Index s (2*i+1) y)
    (flag : s.getReg .x26 = mode active) (keep : Keep d active orig s) :
    ∃ t k, k ≤ budget active tl + budget active tr + 12 ∧ Steps im s k k t ∧ Frame d i s t ∧
      Keep d active s t ∧ t.getReg .x26 = mode active ∧ Slot s t i ∧
      (if active && (l.twins || r.twins) then t.pc = base+212 else
        t.pc = base+112 ∧ At t i ∧ Placed t (l.pick x) (2*i) ∧ Placed t (r.pick y) (2*i+1)) := by
  have b := d.bounds
  obtain ⟨v,n,bn,rn,fn,kn,fv,out⟩ := L s pc a ix flag keep
  have sn := fn.heap i (by omega) (by intro sub; have := sub.geZ; omega)
  rw [Bool.and_or_distrib_left]
  cases eq : active && l.twins
  · rw [eq,if_neg (by decide)] at out
    obtain ⟨u,ru,pu,au,su,xu,mu⟩ := back hc out.1 (b := 0) (by decide) il (by omega) out.2.1
    have fu := fn.trans (Frame.same su mu)
    have ku := kn.trans (Keep.same mu)
    have sy := (fu.heap (2*i+1) (by omega) (fun g => Sub.neZ il g (Sub.reflZ _))).index iy
    obtain ⟨w,m,bm,rm,fm,km,fw,res⟩ := R u pu au sy (xu.trans fv) (keep.trans ku)
    have f := (fu.up (e := 0) (by decide)).trans (fm.up (by decide))
    have sm : Slot s w i := fun p a b =>
      (fm.heap i (by omega) (by intro sub; have := sub.geZ; omega) p a b).trans
        ((mu _).trans (sn p a b))
    have both := (rn.trans ru).trans rm
    cases er : active && r.twins
    · rw [er,if_neg (by decide)] at res
      obtain ⟨t,rt,pt,at',st,xt,mt⟩ := back hc res.1 (b := 1) (by decide) il (by omega) res.2.1
      refine ⟨t,_,by omega,both.trans rt,f.trans (Frame.same st mt),
        (ku.trans km).trans (Keep.same mt),xt.trans fw,fun p l h => (mt _).trans (sm p l h),?_⟩
      simp only [Bool.false_or,Bool.false_eq_true,if_false]
      refine ⟨pt,at',out.2.2.move ?_,res.2.2.move fun _ _ _ _ _ _ => mt _⟩
      intro k kh g p lo hi
      exact (mt _).trans ((fm.heap k kh (Sub.neZ il g) p lo hi).trans (mu _))
    · rw [er,if_pos rfl] at res
      exact ⟨w,_,by omega,both,f,ku.trans km,fw,sm,res⟩
  · rw [eq,if_pos rfl] at out
    simp only [Bool.true_or,if_true]
    exact ⟨v,n,by omega,rn,fn.up (e := 0) (by decide),kn,fv,sn,out⟩

def Source (d : WalkPlan) (active : Bool) (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip n, i, .tip es => i < 2*d.width ∧ d.capacity i = n ∧ ListAt d active s i (es.mapIdx (record true))
  | .join _ n tl tr, i, .join es l r _ _ =>
    i < d.width ∧ d.capacity i = n ∧ ListAt d active s i (es.mapIdx (record false)) ∧
      Source d active s tl (2*i) l ∧ Source d active s tr (2*i+1) r
  | _,_,_ => False

theorem check (hc : Link im base) (h : d.Valid) {tr : Tr} {st : PSt}
    (data : Source d active orig tr i st)
    (wf : Wf tr st) (room : Room tr) (il : 2 ≤ i)
    (sel : j < st.es.length) : Walk im base d active orig tr i st j := by
  have b := d.bounds
  induction tr generalizing i j st with
  | tip n =>
    cases st with
    | join => exact data.elim
    | tip es =>
      intro s pc atRow ix flag keep
      obtain ⟨ih,cap,src⟩ := data
      obtain ⟨t,q,bill,run,frame,kt,ft,res⟩ := row hc h il ih (cap.symm ▸ room.cap)
        (src.move h il ih keep) sel pc atRow flag ix
      rw [cap] at bill
      refine ⟨t,q,?_,run,frame,kt,ft,?_⟩
      · cases active <;> simp [budget,charge,SFit.sortTree,SFit.sortNode,nodes] at bill ⊢ <;> omega
      rw [PSt.twins]; unfold bad at res
      split at res <;> rename_i cond
      · rw [if_pos cond]; exact res
      · rw [if_neg cond,PSt.pick]
        exact ⟨res.2.2.2.2,res.2.1,by omega,res.1⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      intro s pc atRow ix flag keep
      obtain ⟨hi,cap,src,sl,sr⟩ := data
      have ih : i < 2*d.width := by omega
      obtain ⟨t,q,bill,run,frame,kt,ft,res⟩ := row hc h il ih (cap.symm ▸ room.1)
        (src.move h il ih keep) sel pc atRow flag ix
      rw [cap] at bill
      have cost : budget active (.join m n l r) =
          charge active n + budget active l + budget active r + 48 := by
        cases active <;> simp [budget,charge,SFit.sortTree,SFit.sortNode,nodes] <;> omega
      rw [cost]
      have cond : (active && (PSt.join es u v step qs).twins) =
          (bad active es || active && (u.twins || v.twins)) := by
        simp only [PSt.twins,bad,Bool.or_assoc,Bool.and_or_distrib_left]
      rw [cond]
      cases dup : bad active es
      · rw [dup,if_neg (by decide)] at res
        obtain ⟨wr,here,li,ri,pt⟩ := res
        let e := es.getD j default
        have ref := (wf.1 e (getD_mem sel)).2
        obtain ⟨w,pre,pw,aw,sp,xw,mem,xl,xr⟩ := descend hc (i := i) (l := e.li) (r := e.ri)
          (by simpa [record] using pt) here (by omega) li ri
        have fw := frame.addRefs (by omega) hi sp mem
        have kw : Keep d active s w := kt.trans (Keep.heap h (Top.out_sub mem (by
          simp only [List.forall_mem_cons,List.exists_mem_cons_iff,List.not_mem_nil,false_implies,
            implies_true,and_true,false_and,exists_false,or_false,cell]; omega)))
        have wri : Written w i j e.v := by
          apply wr.move
          intro p lo up
          apply mem
          unfold cell at *
          rw [bv_ofNat_toNat_of_lt (by omega)]
          simp; omega
        have lc := hl sl wf.2.2.1 room.2.1 (by omega) ref.1
        have rc := hr sr wf.2.2.2 room.2.2 (by omega) ref.2
        obtain ⟨z,k',bound,go,f,kz,fz,slot,out⟩ := pair hc (i := i) (by omega) hi lc rc pw aw xl xr
          (xw.trans ft) (keep.trans kw)
        refine ⟨z,_,by omega,(run.trans pre).trans go,fw.trans f,kw.trans kz,fz,?_⟩
        rw [Bool.false_or]
        split at out <;> rename_i branch
        · rw [if_pos branch]; exact out
        · rw [if_neg branch,PSt.pick]
          exact ⟨out.1,out.2.1,by omega,⟨j,wri.move slot⟩,out.2.2⟩
      · rw [dup,if_pos rfl] at res
        simp only [Bool.true_or,if_true]
        exact ⟨t,q,by omega,run,frame,kt,ft,res⟩

open Packed.Setup (d3)
variable {stop : Word} {m : Nat} {l r : Tr} {ys : List (List Node)}

def rootTail : List (BitVec 32) := [
  0x00000513#32,0xe69ff06f#32,0x00060c13#32,0x00038c93#32,0x00000d13#32,0xd91ff06f#32]

def code (ret : BitVec 32) (tail : List (BitVec 32)) :=
  (body ++ ([ret,0x2440006f#32] ++ (CODE_sort ++ (batchMatchCodeP5 ++ (rootTail ++ (twinsUnpack ++ (pubSub ++ ownerHoleS2))))))) ++ tail

theorem code_length (ret : BitVec 32) (tail : List (BitVec 32)) :
    (code ret tail).length = 198 + tail.length := List.length_append

def Return (base stop : Word) (w : BitVec 32) :=
  ∃ off, decodeInstruction w = some (.base (.JAL .x0 off)) ∧ base+208+signExtend21 off = stop

/-- Yukon R-t1 + P5a: the selector with both exit words as parameters (`S-MOD-SELECT` + `S-TWINS-16W` + `pubSub` + `ownerHoleS2`). -/
def codeW (ret bat : BitVec 32) (tail : List (BitVec 32)) :=
  (body ++ ([ret,bat] ++ (CODE_sort ++ (batchMatchCodeP5 ++ (rootTail ++ (twinsUnpack ++ (pubSub ++ ownerHoleS2))))))) ++ tail

theorem codeW_length (ret bat : BitVec 32) (tail : List (BitVec 32)) :
    (codeW ret bat tail).length = 198 + tail.length := List.length_append

/-- Yukon R-t1: an exit word reaches `q` (keygen: one jump; signer: jump and sp dispatcher), for sp ≥ 0xfa0000. -/
def Exit (im : Image) (p q : Word) : Prop :=
  ∀ s : MachineState, s.pc = p → 0xfa0000 ≤ (s.getReg .x2).toNat →
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = q ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a

structure Installed (im : Image) (base stop : Word) : Prop extends Link im base where
  leave : Exit im (base+208) stop
  batch : Exit im (base+212) (base+792)
  root : CodeAt im (base+504) batchMatchCodeP5
  last : CodeAt im (base+612) rootTail
  lb : CodeAt im (base+2932) leftBodyP5

theorem installW {r b : BitVec 32} {tail : List (BitVec 32)}
    (disp : CodeAt im (base+1208) rootDisp) (site : CodeAt im (base+1216) visitLoad) (hc : CodeAt im base (codeW r b tail)) (lb : CodeAt im (base+2932) leftBodyP5)
    (leave : CodeAt im (base+208) [r] → Exit im (base+208) stop)
    (batch : CodeAt im (base+212) [b] → Exit im (base+212) (base+792)) :
    Installed im base stop ∧ CodeAt im (base+792) tail := by
  obtain ⟨prefixCode,rest⟩ := Survive.Fold91.split_code hc
  have main := CodeAt.sub prefixCode 0 52 (by change _ ≤ 198; decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at main
  exact ⟨⟨⟨disp,site,main,CodeAt.sub prefixCode 54 72 (by change _ ≤ 198; decide),
    CodeAt.sub prefixCode 159 17 (by change _ ≤ 198; decide)⟩,
    leave (CodeAt.sub prefixCode 52 1 (by change _ ≤ 198; decide)),
    batch (CodeAt.sub prefixCode 53 1 (by change _ ≤ 198; decide)),
    CodeAt.sub prefixCode 126 27 (by change _ ≤ 198; decide),
    CodeAt.sub prefixCode 153 6 (by change _ ≤ 198; decide),lb⟩,rest⟩

theorem linkW {r b : BitVec 32} {tail : List (BitVec 32)} (disp : CodeAt im (base+1208) rootDisp) (site : CodeAt im (base+1216) visitLoad) (hc : CodeAt im base (codeW r b tail)) :
    Link im base ∧ CodeAt im (base+208) [r] ∧ CodeAt im (base+212) [b] ∧ CodeAt im (base+792) tail := by
  obtain ⟨prefixCode,rest⟩ := Survive.Fold91.split_code hc
  have main := CodeAt.sub prefixCode 0 52 (by change _ ≤ 198; decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at main
  exact ⟨⟨disp,site,main,CodeAt.sub prefixCode 54 72 (by change _ ≤ 198; decide),
    CodeAt.sub prefixCode 159 17 (by change _ ≤ 198; decide)⟩,
    CodeAt.sub prefixCode 52 1 (by change _ ≤ 198; decide),CodeAt.sub prefixCode 53 1 (by change _ ≤ 198; decide),rest⟩

theorem exit_of_jump {w : BitVec 32} (c : CodeAt im (base+208) [w]) (ret : Return base stop w) :
    Exit im (base+208) stop := by
  intro s pc _
  obtain ⟨off,dec,target⟩ := ret
  have read := (CodeAt.fetch_at c 0 w rfl s (by simpa using pc)).trans dec
  have go : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC stop) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
    exact congrArg s.setPC target
  exact ⟨_,1,by decide,Steps.step read go (Steps.refl _),rfl,fun _ _ => rfl,fun _ => rfl⟩

shrincs_block bbatch := symRun {} [0x2440006f#32] 0x1000#64 1
shrincs_block bfail := symRun {} (rootTail.take 2) 0x1000#64 2
shrincs_block bhit := symRun {} (rootTail.drop 2) 0x1000#64 4

theorem batch_of_jump (c : CodeAt im (base+212) [0x2440006f#32]) : Exit im (base+212) (base+792) :=
  fun s pc _ => ⟨_,1,by decide,symRun_reloc bbatch rfl c s pc trivial,bv_reloc_off base 212 4676 792 rfl,
    fun r _ => SymState.regsPreserved (clob := []) rfl s _ r (by simp),fun _ => rfl⟩

theorem install {w : BitVec 32} {tail : List (BitVec 32)}
    (disp : CodeAt im (base+1208) rootDisp) (site : CodeAt im (base+1216) visitLoad) (hc : CodeAt im base (code w tail)) (lb : CodeAt im (base+2932) leftBodyP5) (ret : Return base stop w) :
    Installed im base stop ∧ CodeAt im (base+792) tail :=
  installW disp site hc lb (fun c => exit_of_jump c ret) batch_of_jump

theorem leave (hc : Installed im base stop) (pc : s.pc = base+208) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = stop ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  hc.leave s pc hi

theorem enter_batch (hc : Installed im base stop) (pc : s.pc = base+212) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 4 ∧ Steps im s n n t ∧ t.pc = base+792 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ p, t.getMem p = s.getMem p := by
  obtain ⟨t,n,le,run,pt,g,m⟩ := hc.batch s pc hi
  exact ⟨t,n,le,run,pt,g _ (by simp),m⟩

theorem miss (hc : Installed im base stop) (pc : s.pc = base+504+108) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 6 ∧ Steps im s n n t ∧ Picked stop (s.getReg .x2) t none ∧ ∀ p, t.getMem p = s.getMem p := by
  have no := symRun_reloc bfail rfl (CodeAt.sub hc.last 0 2 (by decide)) s
    (by rw [BitVec.add_assoc] at pc; simpa using pc) trivial
  let w := bfail.res.st.toState s (bfail.res.pc.eval s + ((base+612+0#64)-4096#64))
  have pw : w.pc = base+208 := by
    unfold w
    rw [SymState.toState_pc,BitVec.add_zero]
    exact bv_reloc_off base 612 3692 208 rfl
  obtain ⟨t,n,le,run,pt,g,m⟩ := leave hc pw (show 0xfa0000 ≤ (w.getReg .x2).toNat from hi)
  exact ⟨t,2+n,by omega,no.trans run,⟨pt,(g _ (by simp)).trans rfl,(g _ (by simp)).trans rfl⟩,
    fun a => (m a).trans rfl⟩

theorem hit (hc : Installed im base stop) (pc : s.pc = base+504+116) {x y : Nat}
    (xl : s.getReg .x12 = W (x+1)) (yr : (s.getReg .x7).toNat = y+1) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = base+8 ∧ t.getReg .x24 = W (x+1) ∧ t.getReg .x25 = W (y+1) ∧
      t.getReg .x26 = mode false ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p : s.pc = base+612+8 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc base 612]; rfl
  refine ⟨_,symRun_reloc bhit rfl (CodeAt.sub hc.last 2 4 (by decide)) s p trivial,?_,?_,?_,rfl,rfl,fun _ => rfl⟩
  · rw [SymState.toState_pc,BitVec.add_assoc base]
    exact bv_reloc_off base 620 3484 8 rfl
  · exact xl
  · change s.getReg .x7 = _
    rw [← yr]; simp [W]

theorem start (hc : Link im base) (pc : s.pc = base) :
    ∃ t k, k ≤ 2 ∧ Steps im s k k t ∧ t.getReg .x2 = s.getReg .x2 ∧
      (∀ p, t.getMem p = s.getMem p) ∧
      (if s.getReg .x24 = 0 then t.pc = base+212 else
        t.pc = base+8 ∧ t.getReg .x26 = mode true ∧ t.getReg .x24 = s.getReg .x24 ∧
        t.getReg .x25 = s.getReg .x25) := by
  have read := CodeAt.sub hc.code 0 1 (by decide)
  rw [show BitVec.ofNat 64 (4*0) = 0#64 from rfl,BitVec.add_zero] at read
  have go := symRun_reloc bgate rfl read s pc trivial
  let v := bgate.res.st.toState s (bgate.res.pc.eval s + (base-4096#64))
  have pv : v.pc = if s.getReg .x24 = 0 then base+212 else base+4 := by
    change (if s.getReg .x24 == 0#64 then 4308#64 else 4100#64) + _ = _
    by_cases h : s.getReg .x24 = 0
    · simpa [h] using bv_reloc_pc0 base 212
    · simpa [show s.getReg .x24 ≠ 0#64 from h] using bv_reloc_pc0 base 4
  by_cases h : s.getReg .x24 = 0
  · rw [if_pos h] at pv
    exact ⟨v,1,by decide,go,rfl,fun _ => rfl,by rw [if_pos h]; exact pv⟩
  · rw [if_neg h] at pv
    have set := symRun_reloc bmode rfl (CodeAt.sub hc.code 1 1 (by decide)) v pv trivial
    exact ⟨_,2,le_rfl,go.trans set,rfl,fun _ => rfl,by rw [if_neg h]; exact
      ⟨bv_reloc_off base 4 4100 8 rfl,rfl,rfl,rfl⟩⟩

theorem init (hc : Link im base) (pc : s.pc = base+8) {x y : Nat}
    (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1)) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = base+28 ∧ At t 2 ∧ Index t 2 x ∧ Index t 3 y ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x26 = s.getReg .x26 ∧
      MemEqOutside [(0x60040,0x60080)] s t := by
  have run := symRun_reloc binit rfl (CodeAt.sub hc.code 2 5 (by decide)) s pc (by
    simp only [Result.obligs,binit.res,Oblig.all])
  refine ⟨_,run,bv_reloc_off base 8 4116 28 rfl,⟨rfl,rfl,rfl⟩,xl,yr,rfl,rfl,?_⟩
  intro p hp
  have le : p.toNat < 0x60040 ∨ 0x60080 ≤ p.toNat := hp _ (List.mem_cons_self ..)
  have a : p ≠ 0x60058#64 := by rintro rfl; revert le; decide
  have b : p ≠ 0x60078#64 := by rintro rfl; revert le; decide
  simp only [SymState.toState_getMem,binit.res,memEval,Addr.eval,E.eval]
  change (if p = 0x60078#64 then _ else if p = 0x60058#64 then _ else _) = _
  rw [if_neg b,if_neg a]

theorem success (hc : Installed im base stop) (pc : s.pc = base+112) (a : At s 1)
    (flag : s.getReg .x26 = 0 ∨ s.getReg .x26 = 1) (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t n, n ≤ 8 ∧ Steps im s n n t ∧ t.pc = stop ∧ t.getReg .x10 = 1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ p, t.getMem p = s.getMem p := by
  have p := symRun_reloc bdone rfl (CodeAt.sub hc.code 28 2 (by decide)) s pc trivial
  let v := bdone.res.st.toState s (bdone.res.pc.eval s + ((base+112)-4096#64))
  have pv : v.pc = base+1208 := by
    simp only [v,SymState.toState_pc,bdone.res,E.eval,CmpOp.eval,a.id]
    exact bv_reloc_off base 112 5192 1208 rfl
  have hdp := symRun_reloc broot rfl (by simpa using CodeAt.sub hc.dispSite 0 1 (by decide)) v pv trivial
  let v2 := broot.res.st.toState v (broot.res.pc.eval v + ((base+1208)-4096#64))
  have pv2 : v2.pc = base+204 := by
    have v26 : v.getReg .x26 = s.getReg .x26 := rfl
    simp only [v2,SymState.toState_pc,broot.res,E.eval,CmpOp.eval,v26]
    rcases flag with hf | hf <;> rw [hf] <;> exact bv_reloc_off base 1208 3092 204 rfl
  have q := symRun_reloc bsuccess rfl (CodeAt.sub hc.code 51 1 (by decide)) v2 pv2 trivial
  let x := bsuccess.res.st.toState v2 (bsuccess.res.pc.eval v2 + ((base+204)-4096#64))
  have px : x.pc = base+208 := bv_reloc_off base 204 4100 208 rfl
  obtain ⟨t,n,le,run,pt,g,m⟩ := leave hc px (show 0xfa0000 ≤ (x.getReg .x2).toNat from hi)
  exact ⟨t,4+n,by omega,((p.trans hdp).trans q).trans run,pt,(g _ (by simp)).trans rfl,(g _ (by simp)).trans rfl,
    fun a => (m a).trans rfl⟩

theorem rooms (shape : htShape 3 = .join m n l r) :
    Room l ∧ Room r ∧ nodes l + nodes r ≤ 1022 := by
  have loc : Located 3 (.join m n l r) 1 9 0 := shape ▸ located_top
  have b := node_bound loc
  rw [nodes] at b
  have eq : Tr.join (mMod 3 1) (mTop 3)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
      (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r := shape
  obtain ⟨_,_,ll,rr⟩ := Tr.join.inj eq
  refine ⟨?_,?_,by omega⟩
  · rw [← ll]; exact shape_room (z := 3) (by decide) _ _ _ (by decide)
  · rw [← rr]; exact shape_room (z := 3) (by decide) _ _ _ (by decide)

def fee (active : Bool) (l r : Tr) :=
  (if active then SFit.sortTree false l + SFit.sortTree false r else 0) + 50000

theorem select (hc : Installed im base stop) {a b : PSt} {x y : Nat}
    (shape : htShape 3 = .join m n l r) (wl : Wf l a) (wr : Wf r b)
    (sl : Source d3.top active orig l 2 a) (sr : Source d3.top active orig r 3 b)
    (ix : x < a.es.length) (iy : y < b.es.length)
    (pc : s.pc = base+8) (xl : s.getReg .x24 = W (x+1)) (yr : s.getReg .x25 = W (y+1))
    (flag : s.getReg .x26 = mode active) (keep : Keep d3.top active orig s)
    (hi : 0xfa0000 ≤ (s.getReg .x2).toNat) :
    ∃ t k, k ≤ fee active l r ∧ Steps im s k k t ∧ t.getReg .x2 = s.getReg .x2 ∧
      MemEqOutside (ranges d3.top) s t ∧
      (if active && (a.twins || b.twins) then t.pc = base+792 ∧ Keep d3.top active orig t
       else Picked stop (s.getReg .x2) t (some (a.pick x,b.pick y))) := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  obtain ⟨rl,rr,size⟩ := rooms shape
  obtain ⟨v,pre,pv,av,xv,yv,sp,fv,mv⟩ := init hc.toLink pc xl yr
  have kv : Keep d3.top active s v := Keep.heap valid (Top.out_sub mv (by simp))
  have left := check hc.toLink valid sl wl rl (by decide) ix
  have right := check hc.toLink valid sr wr rr (by decide) iy
  obtain ⟨w,n',cost,run,fr,kw,w26,_,out⟩ := pair hc.toLink (i := 1) le_rfl (by decide) left right
    pv av xv yv (fv.trans flag) (keep.trans kv)
  have charge' : n'+13 ≤ fee active l r := by
    cases active <;> simp [budget,fee] at cost ⊢ <;> omega
  have mem : MemEqOutside (ranges d3.top) s w :=
    (Top.out_sub (r₂ := ranges d3.top) mv (by simp [ranges,cell]; decide)).trans fr.mem
  have hw : 0xfa0000 ≤ (w.getReg .x2).toNat := by rw [fr.sp,sp]; exact hi
  split at out <;> rename_i cond
  · obtain ⟨t,n0,le0,go,pt,st,mt⟩ := enter_batch hc out hw
    refine ⟨t,_,by omega,(pre.trans run).trans go,st.trans (fr.sp.trans sp),
      fun p hp => (mt p).trans (mem p hp),?_⟩
    rw [if_pos cond]
    exact ⟨pt,((keep.trans kv).trans kw).trans (Keep.same mt)⟩
  · obtain ⟨t,n0,le0,go,pt,flag',st,mt⟩ := success hc out.1 out.2.1 (by cases active <;> simp [mode] at w26 <;> simp [w26]) hw
    have stack := st.trans (fr.sp.trans sp)
    refine ⟨t,_,by omega,(pre.trans run).trans go,stack,fun p hp => (mt p).trans (mem p hp),?_⟩
    rw [if_neg cond]
    exact ⟨pt,stack,flag',Placed.output (out.2.2.1.move fun _ _ _ _ _ _ => mt _),
      Placed.output (out.2.2.2.move fun _ _ _ _ _ _ => mt _)⟩

theorem Keep.inputs (keep : Keep d active s t) : RowFrame d s t := by
  have b := d.bounds
  constructor
  · intro j hj off ho _
    exact keep.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
  · intro z lo hi
    apply keep.stable
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp
    omega

theorem Keep.links (keep : Keep d active s t) {tr : Tr} {st : PSt} {k x : Nat}
    (rows : Rows d s ys tr i k x) (data : Packed.TreeAt d s tr i st)
    (ev : Even tr st) (il : 2 ≤ i) :
    ∀ j < st.es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j := by
  have list {es : List PEnt} {tip : Bool} (hi : i < 2*d.width)
      (cnt : countAt s (stateAddr i) = es.length) (saved : Saved s (d.entry i) tip es)
      (cap : es.length ≤ d.capacity i) :
      ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j := by
    have read := keep.lists i il hi (es.mapIdx (record tip)) (by simpa using cap)
      (by simpa using cnt) ⟨saved.1,fun j hj _ => saved.2 j hj⟩
    simpa using read.2
  cases tr <;> cases st
  · exact list rows.2.1 data.1 data.2 (rows.2.2.1.symm ▸ ev)
  · exact data.elim
  · exact data.elim
  · exact list (by have := rows.2.1; omega) data.1 data.2.1 (rows.2.2.1.symm ▸ ev.1)

theorem Keep.queues (keep : Keep d active s t) (v : d.Valid)
    {k side : Nat} (kl : 1 ≤ k) (kh : k < d.width) (hs : side < 2)
    (q : Queues s (d.bucket k) (d.modulus k) side (d.entry i) es es.length)
    (links : ∀ j < es.length, fld 32 t (d.entry i) j = fld 32 s (d.entry i) j) :
    Queues t (d.bucket k) (d.modulus k) side (d.entry i) es es.length := by
  have b := d.bounds
  have ⟨lo,hi⟩ := WalkPlan.bucket_room v kl kh
  have align := (v.2 k kl kh).1
  have low := (v.1 2 le_rfl (by omega)).2.1
  have room := WalkPlan.entry_room v (i := 2) le_rfl (by omega)
  intro x hx
  have read (z : Nat) (hz : z ≤ 2) :
      t.getHalfword (W (Packed.slot (d.bucket k) x side+z)) = s.getHalfword (W (Packed.slot (d.bucket k) x side+z)) := by
    rw [MachineState.getHalfword,keep.stable]
    · rfl
    unfold W Packed.slot
    rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]
    simp
    omega
  exact ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (q x hx).1,
    (congrArg BitVec.toNat (read 2 (by decide))).trans (q x hx).2.1,
    Chain.congr (fun j hj => links j (List.mem_range.mp (List.mem_filter.mp hj).1)) (q x hx).2.2⟩

theorem Keep.cursor (keep : Keep d active s t) {st : Nat} {q : List (Nat × Nat)}
    {a b : PSt} (hi : i < d.width) (cq : Cursor d s i st q)
    (pairs : ∀ p ∈ q, p.1 < a.es.length ∧ p.2 < b.es.length)
    (left : ∀ j < a.es.length, fld 32 t (d.entry (2*i)) j = fld 32 s (d.entry (2*i)) j)
    (right : ∀ j < b.es.length, fld 32 t (d.entry (2*i+1)) j = fld 32 s (d.entry (2*i+1)) j) :
    Cursor d t i st q := by
  have bounds := d.bounds
  obtain ⟨sel,xs,hd,ch,eq⟩ := cq
  refine ⟨by rw [keep.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),sel],
    xs,by rw [keep.rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),hd],
    Chain.congr ?_ ch,eq⟩
  intro j hj
  rw [eq] at pairs
  have h := pairs _ (List.mem_map_of_mem (f := fun k =>
    if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [e,Nat.add_zero]
    rw [if_neg (by omega)] at h
    exact left j h.1
  · rw [e]
    rw [if_pos (by omega)] at h
    exact right j h.2

def Restored (d : WalkPlan) (t : MachineState) : Tr → Nat → PSt → Prop
  | .tip _, i, .tip es =>
    countAt t (stateAddr i) = es.length ∧ Marked t (d.entry i) (es.mapIdx (record true))
  | .join m _ tl tr, i, .join es a b st q =>
    countAt t (stateAddr i) = es.length ∧ Marked t (d.entry i) (es.mapIdx (record false)) ∧
    Cursor d t i st q ∧ Packed.Children d t i m a b ∧
    Restored d t tl (2*i) a ∧ Restored d t tr (2*i+1) b
  | _,_,_ => False

theorem Keep.resume (keep : Keep d active s t) (v : d.Valid)
    {tr : Tr} {st : PSt} {k x : Nat} (rows : Rows d s ys tr i k x)
    (data : Packed.TreeAt d s tr i st) (ev : Even tr st) (wf : Wf tr st) (il : 2 ≤ i) :
    Restored d t tr i st := by
  have list {i : Nat} {es : List PEnt} {tip : Bool} (lo : 2 ≤ i) (hi : i < 2*d.width)
      (cnt : countAt s (stateAddr i) = es.length) (saved : Saved s (d.entry i) tip es)
      (cap : es.length ≤ d.capacity i) :
      countAt t (stateAddr i) = es.length ∧ Marked t (d.entry i) (es.mapIdx (record tip)) :=
    ⟨(keep.count hi).trans cnt,(keep.lists i lo hi _ (by simpa using cap)
      (by simpa using cnt) ⟨saved.1,fun j hj _ => saved.2 j hj⟩).1⟩
  induction tr generalizing i st k x with
  | tip =>
    cases st with
    | join => exact data.elim
    | tip es => exact list il rows.2.1 data.1 data.2 (rows.2.2.1.symm ▸ ev)
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es a b step q =>
      obtain ⟨lo,hi,cap,md,_,_,_,rl,rr⟩ := rows
      obtain ⟨cnt,saved,cur,qq,left,right⟩ := data
      have al := keep.links rl left ev.2.2.2.1 (by omega)
      have ar := keep.links rr right ev.2.2.2.2 (by omega)
      obtain ⟨count,marked⟩ := list il (by omega) cnt saved (cap.symm ▸ ev.1)
      subst m
      exact ⟨count,marked,keep.cursor hi cur wf.2.1 al ar,
        ⟨keep.queues v lo hi (by decide) qq.1 al,keep.queues v lo hi (by decide) qq.2 ar⟩,
        hl rl left ev.2.2.2.1 wf.2.2.1 (by omega),hr rr right ev.2.2.2.2 wf.2.2.2 (by omega)⟩

variable {v a : MachineState} {fill : Word} {h : HalfP} {sp : Word}

theorem lazy_source {tr : Tr} {st : PSt} {k x : Nat} (valid : d.Valid)
    (hd : d.Descriptors orig ys) (rows : Rows d orig ys tr i k x)
    (data : Packed.TreeAt d orig tr i st) (ev : Even tr st) (il : 2 ≤ i) :
    Source d true orig tr i st := by
  have b := d.bounds
  have list {i : Nat} (lo : 2 ≤ i) (hi : i < 2*d.width) {tip : Bool} {es : List PEnt}
      (cnt : countAt orig (stateAddr i) = es.length) (saved : Saved orig (d.entry i) tip es)
      (cap : es.length ≤ d.capacity i) : ListAt d true orig i (es.mapIdx (record tip)) := by
    have := WalkPlan.entry_room valid lo hi
    have := (WalkPlan.bucket_room valid (i := 1) le_rfl (by omega)).2
    exact ⟨(hd.2 i lo hi).2,by rw [List.length_mapIdx]; omega,saved.1,
      fun _ => ⟨by simpa using cap,by simpa using cnt,fun j hj _ => saved.2 j hj⟩⟩
  induction tr generalizing i st k x with
  | tip =>
    cases st with
    | join => exact data.elim
    | tip es =>
      obtain ⟨_,hi,cap,_⟩ := rows
      exact ⟨hi,cap,list il hi data.1 data.2 (cap.symm ▸ ev)⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es u v step qs =>
      obtain ⟨_,hi,cap,_,_,_,_,sl,sr⟩ := rows
      exact ⟨hi,cap,list il (by omega) data.1 data.2.1 (cap.symm ▸ ev.1),
        hl sl data.2.2.2.2.1 ev.2.2.2.1 (by omega),hr sr data.2.2.2.2.2 ev.2.2.2.2 (by omega)⟩

def writes := [(0x1000,0x1060),(0x40000,0x100000),(0x700000,0xfa0000)]

theorem widen (h : MemEqOutside (ranges d) s t) : MemEqOutside writes s t := by
  have b := d.bounds
  intro p out
  apply h
  simp [ranges,cell,writes] at out ⊢
  omega

theorem before (entered : Setup.Entered s v 0 ys) (ready : Top.LazyReady fill d3 ys m n l r v u h)
    (route : Routed base u a h) : MemEqOutside writes s a ∧ a.getReg .x2 = s.getReg .x2 := by
  refine ⟨?_,(route.regs _ (by decide)).trans (ready.stack.trans entered.sp)⟩
  intro p out
  have old := entered.mem.trans ready.mem
  exact (route.mem p).trans (old p (by simp [writes,Setup.ranges] at out ⊢; omega))

def rootCostP5 (l r : Tr) := 55*r.cap+40*l.cap+10

def RootExitP5 (pc : Word) (d : Plan) (m : Nat) (l r : PSt) (L R : List Nat)
    (s t : MachineState) : Prop :=
  RegsPreserved [.x4,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28,.x29,.x30] s t ∧
  MemEqOutside [(d.entry 3,d.entry 3+24*r.es.length),(d.bucket 1,d.bucket 1+8*m)] s t ∧
  Payload s t (d.entry 3) r.es.length ∧
  match (pairsP m l r L R).head? with
  | none => t.pc = pc+108
  | some p => t.pc = pc+116 ∧ t.getReg .x12 = BitVec.ofNat 64 (p.1+1) ∧
      (t.getReg .x7).toNat = p.2+1

def allowance (tr : Tr) (st : PSt) :=
  960*tr.hardAt + (SFit.sortTree true tr - SFit.sortTree false tr) + 3650000 - 192*tot st

theorem child_room (shape : htShape 3 = .join m n l r)
    (el : Even l h.l) (er : Even r h.r) :
    allowance l h.l + allowance r h.r + rootCostP5 l r + 50004 +
      fee true l r + 12 + 192*(tot h.l + tot h.r) ≤ topBudget := by
  have le (t : Tr) : SFit.sortTree false t ≤ SFit.sortTree true t := by
    induction t <;> simp only [SFit.sortTree,SFit.sortNode,Bool.false_eq_true,if_false,if_true] <;> omega
  have eq := Wk.sum_tab (k := 3) (by decide)
  change (130+512+14*32)*(htShape 3).hard + SFit.sortBelow true (htShape 3) + 8000000 +
    2000000 = 190510096 at eq
  have hard := room3.1
  rw [shape,SFit.sortBelow] at eq
  rw [shape] at hard
  change l.hardAt+r.hardAt = 111744 at hard
  rw [show (Tr.join m n l r).hard = 111744 from hard] at eq
  have := Top.tot_hard el
  have := Top.tot_hard er
  have := le l
  have := le r
  have hcaps : l.cap = 7260 ∧ r.cap = 7260 := by
    have hinj := Tr.join.inj
      (show Tr.join (mMod 3 1) (mTop 3)
        (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
        (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r from shape)
    exact ⟨by rw [← hinj.2.2.1]; rfl, by rw [← hinj.2.2.2]; rfl⟩
  simp only [allowance,rootCostP5,fee,if_true,topBudget]
  omega

theorem fee_room (shape : htShape 3 = .join m n l r)
    (el : Even l h.l) (er : Even r h.r) :
    12 + fee true l r + 192*(tot h.l + tot h.r) ≤ topBudget := by
  have := child_room shape el er
  omega

structure Restart (base sp : Word) (s u t : MachineState) : Prop where
  pc : t.pc = base+792
  stack : t.getReg .x2 = sp
  mem : MemEqOutside writes s t
  data : Keep d3.top true u t

def result (base stop sp : Word) (s u t : MachineState) (h : HalfP) : Prop :=
  match h.q with
  | [] => Restart base sp s u t
  | p::_ =>
    if h.l.twins || h.r.twins then Restart base sp s u t else
      Picked stop sp t (some (h.l.pick p.1,h.r.pick p.2)) ∧ MemEqOutside writes s t

theorem lazy_run (hc : Installed im base stop) (hsp : 0xfa0000 ≤ sp.toNat) (shape : htShape 3 = .join m n l r)
    (entered : Setup.Entered s v 0 ys) (ready : Top.LazyReady fill d3 ys m n l r v u h)
    (route : Routed base u a h) (stack : s.getReg .x2 = sp) :
    ∃ t k, Steps im a k k t ∧ k ≤ fee true l r + 2 ∧ result base stop sp s u t h := by
  obtain ⟨prior,sa⟩ := before entered ready route
  obtain ⟨w,j,small,go,sw,mw,pw⟩ := start hc.toLink route.pc
  have kept : Keep d3.top true u w := Keep.same (fun p => (mw p).trans (route.mem p))
  have spw := sw.trans (sa.trans stack)
  have old : MemEqOutside writes s w := fun p hp => (mw p).trans (prior p hp)
  have idx := route.indices
  unfold result
  cases eq : h.q with
  | nil =>
    rw [eq] at idx
    rw [if_pos idx.1] at pw
    obtain ⟨t,n0,le0,run,pt,st,mt⟩ := enter_batch hc pw (by rw [spw]; exact hsp)
    exact ⟨t,_,go.trans run,by simp [fee]; omega,pt,st.trans spw,
      fun p hp => (mt p).trans (old p hp),kept.trans (Keep.same mt)⟩
  | cons p q =>
    rw [eq] at idx
    have valid : d3.top.Valid := Setup.plan_valid 3 0
    have rows : Rows d3.top u ys (.join m n l r) 1 9 0 := shape ▸ ready.rows.1
    obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
    have sl := lazy_source valid ready.rows rl ready.tree.2.2.2.2.1 ready.evenL (by decide)
    have sr := lazy_source valid ready.rows rr ready.tree.2.2.2.2.2 ready.evenR (by decide)
    obtain ⟨x,y⟩ := ready.pairs p (by rw [eq]; exact List.mem_cons_self)
    have cap := (Z.Even.capZ ready.evenL).trans (rooms shape).1.cap
    have ne : a.getReg .x24 ≠ 0 := by
      rw [idx.1,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,show (0 : Word).toNat = 0 from rfl]; omega
    rw [if_neg ne] at pw
    obtain ⟨pt,flag,xl,yr⟩ := pw
    obtain ⟨t,k,bill,run,st,mem,out⟩ := select hc shape ready.goodL ready.goodR sl sr x y
      pt (xl.trans idx.1) (yr.trans idx.2) flag kept (by rw [spw]; exact hsp)
    refine ⟨t,_,go.trans run,by omega,?_⟩
    have final := old.trans (widen mem)
    simp only [Bool.true_and] at out
    simp only
    split at out <;> rename_i cond
    · rw [if_pos cond]; exact ⟨out.1,st.trans spw,final,out.2⟩
    · rw [if_neg cond]
      rw [spw] at out
      exact ⟨out,final⟩

theorem Restart.read (restart : Restart base sp s u t) (shape : htShape 3 = .join m n l r)
    (ready : Top.LazyReady fill d3 ys m n l r v u h) :
    d3.top.Descriptors t ys ∧ Restored d3.top t l 2 h.l ∧ Restored d3.top t r 3 h.r := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have rows : Rows d3.top u ys (.join m n l r) 1 9 0 := shape ▸ ready.rows.1
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  exact ⟨restart.data.inputs.descriptors ready.rows,
    restart.data.resume valid rl ready.tree.2.2.2.2.1 ready.evenL ready.goodL (by decide),
    restart.data.resume valid rr ready.tree.2.2.2.2.2 ready.evenR ready.goodR (by decide)⟩

def Batch (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip n, i, .tip es => i < 2*d3.top.width ∧ d3.top.capacity i = n ∧
    4 ≤ i ∧ d3.entry i + 24*es.length ≤ d3.bucket 1 ∧
    ListAt d3.top false s i (es.mapIdx (record true))
  | .join _ n tl tr, i, .join es l r _ _ =>
    i < d3.top.width ∧ d3.top.capacity i = n ∧ d3.entry i + 24*es.length ≤ d3.bucket 1 ∧
    ListAt d3.top false s i (es.mapIdx (record false)) ∧ Batch s tl (2*i) l ∧ Batch s tr (2*i+1) r
  | _,_,_ => False

structure PairData (sp : Word) (s u : MachineState) (l r : Tr) (a b : PSt) : Prop where
  stack : u.getReg .x2 = sp
  mem : MemEqOutside writes s u
  left : Batch u l 2 a
  right : Batch u r 3 b
  next : d3.entry 3+24*b.es.length ≤ d3.entry 4

variable {A B : PSt} {L R : List Nat} {start : Nat}

theorem after_root {tr : Tr} {st : PSt} (data : Batch u tr i st)
    (il : 2 ≤ i) (next : d3.entry 3+24*B.es.length ≤ d3.entry 4)
    (out : RootExitP5 (base+504) d3 m A B L R u v)
    (root : i < 4 → EntsAt v (d3.entry i) (st.es.mapIdx (record false))) :
    Source d3.top false v tr i st := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have rows : Eqr u v 0x40000 0x60000 := Eqr.of_out out.2.1 (by decide)
    (by simp; exact ⟨Or.inl (by decide),Or.inl (by decide)⟩)
  have update {es : List PEnt} {i : Nat} {tip : Bool} (hi : i < 2*d3.top.width)
      (end' : d3.entry i+24*es.length ≤ d3.bucket 1)
      (read : ListAt d3.top false u i (es.mapIdx (record tip)))
      (head : i < 4 → EntsAt v (d3.entry i) (es.mapIdx (record tip))) :
      ListAt d3.top false v i (es.mapIdx (record tip)) := by
    have := d3.top.bounds
    refine ⟨?_,read.high,?_,by simp⟩
    · rw [W,rows _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]
      exact read.ptr
    by_cases small : i < 4
    · exact head small
    have ge : d3.entry 4 ≤ d3.entry i := by
      rcases eq_or_lt_of_le (Nat.le_of_not_gt small) with rfl | lt
      · exact le_rfl
      exact (Nat.le_add_right ..).trans (WalkPlan.slab_before valid (by decide) lt hi)
    refine read.data.congr (Eqr.of_out out.2.1 ?_ ?_)
    · rw [List.length_mapIdx]
      exact end'.trans (by decide)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_mapIdx]
      rintro _ (rfl|rfl)
      · exact Or.inr (next.trans ge)
      · exact Or.inl end'
  induction tr generalizing i st with
  | tip =>
    cases st with
    | join => exact data.elim
    | tip es =>
      obtain ⟨hi,cap,lo,end',read⟩ := data
      exact ⟨hi,cap,update hi end' read (by omega)⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact data.elim
    | join es x y _ _ =>
      obtain ⟨hi,cap,end',read,left,right⟩ := data
      exact ⟨hi,cap,update (by omega) end' read root,
        hl left (by omega) (by omega),hr right (by omega) (by omega)⟩

theorem finish (hc : Installed im base stop) (hsp : 0xfa0000 ≤ sp.toNat) (shape : htShape 3 = .join m n l r)
    (data : PairData sp s u l r A B) (wl : Wf l A) (wr : Wf r B)
    (vl : ∀ j ∈ L, j < A.es.length) (vr : ∀ j ∈ R, j < B.es.length)
    (args : Top.RootInputAt (base+504) d3 m start A B L R u)
    (out : RootExitP5 (base+504) d3 m A B L R u v) :
    ∃ t n k, Steps im v n k t ∧ k ≤ 50004 ∧
      Picked stop sp t ((pairsP m A B L R).head?.map fun p => (A.pick p.1,B.pick p.2)) ∧
      MemEqOutside writes s t := by
  have stack := (out.1 .x2 (by decide)).trans data.stack
  have mem : MemEqOutside writes s v := by
    apply data.mem.trans
    have eq : Tr.join (mMod 3 1) (mTop 3)
        (ShrincsGolfCandidate.S2769.shape 3 312 8 1 0)
        (ShrincsGolfCandidate.S2769.shape 3 312 8 1 1) = .join m n l r := shape
    have me : m = 524288 := (Tr.join.inj eq).1.symm
    have lo : 0x700000 ≤ d3.entry 3 := by decide
    have := Setup.top_bounds.1
    have := args.rightEnd
    intro p hp
    apply out.2.1
    simp [writes] at hp ⊢
    omega
  have ex := out.2.2.2
  cases eq : (pairsP m A B L R).head? with
  | none =>
    rw [eq] at ex
    obtain ⟨t,n0,le0,run,pick,last⟩ := miss hc (s := v) ex (by rw [stack]; exact hsp)
    rw [stack] at pick
    exact ⟨t,_,_,run,by omega,pick,fun p hp => (last p).trans (mem p hp)⟩
  | some p =>
    rw [eq] at ex
    obtain ⟨x,y⟩ := pairs_mem (List.mem_of_head? eq)
    have left : EntsAt v (d3.entry 2) (A.es.mapIdx (record false)) := by
      have := args.leftEnd; have := args.rightEnd; have := args.bucketEnd
      refine args.leftData.congr (Eqr.of_out out.2.1 (by rw [List.length_mapIdx]; omega) ?_)
      simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_mapIdx]
      rintro _ (rfl|rfl) <;> exact Or.inl (by omega)
    have right : EntsAt v (d3.entry 3) (B.es.mapIdx (record false)) := by
      intro k hk
      obtain ⟨e0,e1,e2,_⟩ := out.2.2.1 k (by simpa using hk)
      simpa only [EntAt,Val,e0,e1,e2] using args.rightData k hk
    have sl := after_root data.left (by decide) data.next out (fun _ => left)
    have sr := after_root data.right (by decide) data.next out (fun _ => right)
    obtain ⟨w,run,pc,xl,yr,flag,sw,mw⟩ := hit hc (s := v) (x := p.1) (y := p.2) ex.1 ex.2.1 ex.2.2
    obtain ⟨t,k,bill,go,_,mt,pick⟩ := select hc shape wl wr sl sr (vl _ x) (vr _ y)
      pc xl yr flag (Keep.same mw) (by rw [sw,stack]; exact hsp)
    simp only [Bool.false_and,Bool.false_eq_true,if_false,sw,stack] at pick
    simp only [fee,Bool.false_eq_true,if_false] at bill
    exact ⟨t,_,_,run.trans go,by omega,pick,fun q hq =>
      ((widen mt q hq).trans (mw q)).trans (mem q hq)⟩

theorem Marked.payload (h : Marked s eb es) (g : Payload s t eb es.length) : Marked t eb es := by
  constructor
  · intro j hj
    obtain ⟨a,b,c,_⟩ := g j hj
    simp only [EntAt,Val,a,b,c]
    exact h.1 j hj
  · exact fun j hj no => (g j hj).2.2.2 (h.2 j hj no)

theorem Marked.extend {tip : Bool} {e : PEnt}
    (h : Marked s eb (es.mapIdx (record tip))) (g : Payload s t eb es.length)
    (ent : EntAt t eb es.length (record tip es.length e)) (z : fld 48 t eb es.length = 0) :
    Marked t eb ((es++[e]).mapIdx (record tip)) := by
  have he := h.payload (by simpa using g)
  rw [List.mapIdx_append]
  simp only [List.mapIdx_cons,List.mapIdx_nil,Nat.zero_add]
  constructor
  · intro j hj
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · have hlt : j < (es.mapIdx (record tip)).length := by simpa using hj'
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
      exact he.1 j hlt
    · have ej : j = es.length := by omega
      subst j
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ent
  · intro j hj no
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · have hlt : j < (es.mapIdx (record tip)).length := by simpa using hj'
      exact he.2 j hlt (fun twin => no (Twin.append hlt twin))
    · rwa [show j = es.length by omega]

shrincs_block popMarked := symRun {} popMarkedCode 0x1000#64 2

variable {pc : Word}
theorem pop_marked_run (hc : CodeAt im pc popMarkedCode) (s : MachineState) (hp : s.pc = pc)
    (a other side j : Nat) (ha : a%8 = 0) (az : a+64 ≤ 0x60000)
    (oa : other%8 = 0) (ol : 0x700000 ≤ other)
    (ds : List PEnt) (oz : other+24*ds.length ≤ MEMORY_BYTES)
    (p : Nat × Nat) (q : List (Nat × Nat))
    (pending : Pending s a side j other (p::q))
    (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (idx : Nat) (ix : idx = if side = 0 then p.2 else p.1) (lt : idx < ds.length)
    (ptr : s.getReg .x29 = BitVec.ofNat 64 (other+24*idx)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(a+32,a+40)] s t ∧ Pending t a side j other q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨sel,xs,_,links,eq⟩ := pending
  cases xs with
  | nil => simp [partners] at eq
  | cons i xs =>
    simp only [partners,List.map_cons,List.cons.injEq] at eq
    have xi : idx = i := by rw [ix,eq.1]; split <;> rfl
    subst i
    have link :
        ((extractHalfword (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 2).zeroExtend 32).toNat =
          hd1 xs := by
      rw [← links.1]
      simp [extractHalfword,fld,lw,Nat.shiftRight_eq_div_pow]
      omega
    have step := symRun_reloc popMarked rfl hc s hp (by
      simp only [Result.obligs,popMarked.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,base]
      simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    let t := popMarked.res.st.toState s (popMarked.res.pc.eval s + (pc - 4096#64))
    have mem (r : Word) : t.getMem r =
        if r = BitVec.ofNat 64 (a+32) then
          replaceWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0
            ((extractHalfword (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 2).zeroExtend 32)
        else s.getMem r := by
      simp only [t,SymState.toState_getMem,popMarked.res,memEval,Addr.eval,E.eval,BinOp.eval,
        StoreKind.merge,base,ptr,bv_ofNat_add a 32,bv_ofNat_add (other+24*idx) 16]
      simp [UnOp.eval,LoadKind.fromWord]
    have same (r : Nat) (hz : r < MEMORY_BYTES) (ne : r ≠ a+32) :
        t.getMem (BitVec.ofNat 64 r) = s.getMem (BitVec.ofNat 64 r) := by
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      exact ne
    refine ⟨t,step,bv_reloc_pc0 pc 8,SymState.regsPreserved rfl s _,?_,
      by rw [same _ (by omega) (by omega),sel],xs,?_,Chain.congr ?_ links.2,eq.2⟩
    · intro r hr
      have hh : r.toNat < a+32 ∨ a+40 ≤ r.toNat := hr _ (List.mem_cons_self ..)
      rw [mem,if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    · rw [mem,if_pos rfl]
      have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [extractWord32,replaceWord32,hi]
      rw [h,link]
    · intro i hi
      have bound := Z.chain_lt links i hi
      unfold fld lw
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega

/-! Yukon K18 L2 (idea: RKursatV, submission 979dcf0d (change 18)): the K18 keygen walk entry.
The boot's 0x169c becomes `jal x0,0x1988`; the walk's word 106 (0x1988) `jal x1,0x1728` sets x1 = 0x198c
(its word 107) and enters the search arguments. Word 105 (0x1984) jumps to the stub at 0x1ff4
(`or x7,x24,x7; sd x7,16(x6); jalr x0,0(x1)`), so a walk put returns to word 107 while x1 = 0x198c:
the walk is a `WalkW` with `xp = 2`, `ra = 0x198c`. Word 64 (0x18e0) is the `lhu` pop. -/

shrincs_block kgSaveHeadB := symRun { noAlias := true } kgSaveHead 0x1978#64 4
shrincs_block kgStubB := symRun { noAlias := true } kgStub 0x1ff4#64 3
shrincs_block kgHopInB := symRun {} kgHopIn 0x169c#64 1

def Children (im : Image) (base sp : Word) : Prop :=
  ∀ {s v u w : MachineState} {ys : List (List Node)} {m n : Nat} {l r : Tr} {fill : Word} {h : HalfP},
    htShape 3 = .join m n l r → Setup.Entered s v 0 ys → Top.LazyReady fill d3 ys m n l r v u h →
    (h.q = [] ∨ (h.l.twins || h.r.twins) = true) → Restart base sp s u w →
    ∃ (wl wr start : Nat) (left : MachineState → Top.Child → Prop),
      wl+wr+rootCostP5 l r+50004 + fee true l r + 12 + 192*(tot h.l+tot h.r) ≤ topBudget ∧
      (Amt im w (batchP (htCtx 3 0 ys) l 8 0 h.l) wl fun t a _ calls =>
        left t a ∧ calls + tot h.l ≤ l.hardAt) ∧
      ∀ t a, left t a → Wf l a.1 → (∀ j ∈ a.2.2, j < a.1.es.length) → a.2.2.length ≤ l.cap →
        Amt im t (batchP (htCtx 3 0 ys) r 8 1 h.r) wr fun z b _ calls =>
          PairData sp s z l r a.1 b.1 ∧
          Top.RootInputAt (base+504) d3 m start a.1 b.1 a.2.2 b.2.2 z ∧
          calls + tot h.r ≤ r.hardAt

def Runs (im : Image) (base entry sp : Word) : Prop :=
  ∀ {w : MachineState} {ys : List (List Node)} {m n : Nat} {l r : Tr} {a b : PSt},
    htShape 3 = .join m n l r → w.pc = entry → w.getReg .x2 = sp →
    d3.top.Descriptors w ys → Even l a → Even r b → Wf l a → Wf r b → Pd l a → Pd r b →
    Restored d3.top w l 2 a → Restored d3.top w r 3 b →
    ∃ (start : Nat) (left : MachineState → Top.Child → Prop),
      (Amt im w (batchP (htCtx 3 0 ys) l 8 0 a) (allowance l a - 1) fun t A _ calls =>
        left t A ∧ calls + tot a ≤ l.hardAt) ∧
      ∀ t A, left t A → Wf l A.1 → (∀ j ∈ A.2.2, j < A.1.es.length) → A.2.2.length ≤ l.cap →
        Amt im t (batchP (htCtx 3 0 ys) r 8 1 b) (allowance r b) fun z B _ calls =>
          PairData sp w z l r A.1 B.1 ∧
          Top.RootInputAt (base+504) d3 m start A.1 B.1 A.2.2 B.2.2 z ∧
          calls + tot b ≤ r.hardAt

theorem Runs.children {entry : Word} (runs : Runs im base entry sp)
    (jump : ∀ w : MachineState, w.pc = base+792 →
      ∃ k, Steps im w k k (w.setPC entry) ∧ k ≤ 1) : Children im base sp := by
  intro s v u w ys m n l r fill h shape _ ready _ restart
  obtain ⟨k,go,small⟩ := jump w restart.pc
  have moved : Restart (entry-792) sp s u (w.setPC entry) :=
    ⟨by rw [BitVec.sub_add_cancel]; rfl,restart.stack,restart.mem,
      restart.data.trans (Keep.same (fun _ => rfl))⟩
  obtain ⟨desc,rl,rr⟩ := moved.read shape ready
  obtain ⟨start,left,first,second⟩ := runs (ys := ys) (w := w.setPC entry) shape rfl restart.stack
    desc ready.evenL ready.evenR ready.goodL ready.goodR ready.pdL ready.pdR rl rr
  refine ⟨allowance l h.l,allowance r h.r,start,left,
    child_room shape ready.evenL ready.evenR,?_,?_⟩
  · have := Top.tot_hard ready.evenL
    exact (Amt.steps (k1 := 1) go small small first).mono (by unfold allowance; omega)
      (fun _ _ _ _ _ res => res)
  · intro t A ls wf valid size
    refine (second t A ls wf valid size).mono le_rfl ?_
    rintro z B _ _ _ ⟨saved,args,bill⟩
    exact ⟨⟨saved.stack,moved.mem.trans saved.mem,saved.left,saved.right,saved.next⟩,args,bill⟩

theorem signer_children (jump : CodeAt im 0x3740 [0x2240006f#32])
    (runs : Runs im 0x3428 0x3964 sp) : Children im 0x3428 sp := by
  apply runs.children
  intro w pc
  change w.pc = 0x3740 at pc
  have read : ShrincsGolf.Riscv.fetch im w = some (.base (.JAL .x0 548#21)) :=
    (CodeAt.fetch_at jump 0 _ rfl w (by simpa using pc)).trans rfl
  have go : ordinaryStep w (.base (.JAL .x0 548#21)) = some (w.setPC 0x3964) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,pc]
    rfl
  exact ⟨1,Steps.step read go (Steps.refl _),le_rfl⟩

/-! Yukon R-t1: the signer's selector at 0x3428 also runs the lower search's twins check, so its
two exit words jump to sp dispatchers in the lower copy's old words: `retCode` (0x34f8) to `d2Code`
(0x2618: the selector to 0x3424, the lower search to 0x26d0) and `failCode` (0x34fc) to `dfailCode`
(0x260c: the selector to 0x3740, the lower search to 0x2334). -/
def retCode : List (BitVec 32) := [0x920ff06f#32]
def failCode : List (BitVec 32) := [0x910ff06f#32]
def dfailCode : List (BitVec 32) := [0x00fa0337#32,0xd26162e3#32,0x12c0106f#32]
def d2Code : List (BitVec 32) := [0x00fa0337#32,0x0a616a63#32,0x6050006f#32]

shrincs_block hopRet := symRun {} retCode 0x34f8#64 1
shrincs_block hopFail := symRun {} failCode 0x34fc#64 1
shrincs_block dfTest := symRun {} (dfailCode.take 2) 0x260c#64 2
shrincs_block dfBack := symRun {} (dfailCode.drop 2) 0x2614#64 1
shrincs_block d2Test := symRun {} (d2Code.take 2) 0x2618#64 2
shrincs_block d2Back := symRun {} (d2Code.drop 2) 0x2620#64 1

theorem fail_test (c : CodeAt im 0x260c dfailCode) (hp : s.pc = 0x260c) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then 0x2334 else 0x2614) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c2 : CodeAt im 0x260c (dfailCode.take 2) := by simpa using CodeAt.sub c 0 2 (by decide)
  refine ⟨_,symRun_sound dfTest c2 s hp trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9012#64 else 9748#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem ret_test (c : CodeAt im 0x2618 d2Code) (hp : s.pc = 0x2618) :
    ∃ t, Steps im s 2 2 t ∧
      t.pc = (if (s.getReg .x2).ult 0xfa0000#64 then 0x26d0 else 0x2620) ∧
      RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c2 : CodeAt im 0x2618 (d2Code.take 2) := by simpa using CodeAt.sub c 0 2 (by decide)
  refine ⟨_,symRun_sound d2Test c2 s hp trivial,?_,SymState.regsPreserved rfl s _,
    SymState.memEq_of_nil rfl s _⟩
  rw [Result.toState,SymState.toState_pc]
  change (if (s.getReg .x2).ult 0xfa0000#64 then 9936#64 else 9760#64) = _
  by_cases h : (s.getReg .x2).ult 0xfa0000#64 = true
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem fail_hi (j : CodeAt im 0x34fc failCode) (c : CodeAt im 0x260c dfailCode) :
    Exit im (0x3428+212) (0x3428+792) := by
  intro s hp sp
  have ru := symRun_sound hopFail j s (by rw [hp]; rfl) trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := fail_test c (s := hopFail.res.toState s) rfl
  have gu : RegsPreserved [] s (hopFail.res.toState s) := SymState.regsPreserved rfl s _
  have nl : ¬ ((hopFail.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_neg nl] at pv
  have rw' := symRun_sound dfBack (CodeAt.sub c 2 1 (by decide)) v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (dfBack.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · exact fun a => ((SymState.memEq_of_nil rfl v _) a).trans ((mv a).trans (SymState.memEq_of_nil rfl s _ a))

theorem ret_hi (j : CodeAt im 0x34f8 retCode) (c : CodeAt im 0x2618 d2Code) :
    Exit im (0x3428+208) 0x3424 := by
  intro s hp sp
  have ru := symRun_sound hopRet j s (by rw [hp]; rfl) trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := ret_test c (s := hopRet.res.toState s) rfl
  have gu : RegsPreserved [] s (hopRet.res.toState s) := SymState.regsPreserved rfl s _
  have nl : ¬ ((hopRet.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_neg nl] at pv
  have rw' := symRun_sound d2Back (CodeAt.sub c 2 1 (by decide)) v pv trivial
  refine ⟨_,4,le_rfl,(ru.trans rv).trans rw',rfl,?_,?_⟩
  · have gw : RegsPreserved [] v (d2Back.res.toState v) := SymState.regsPreserved rfl v _
    exact fun r hr => (gw r (by simp)).trans ((gv r hr).trans (gu r (by simp)))
  · exact fun a => ((SymState.memEq_of_nil rfl v _) a).trans ((mv a).trans (SymState.memEq_of_nil rfl s _ a))

theorem fail_lo (j : CodeAt im 0x34fc failCode) (c : CodeAt im 0x260c dfailCode) (hp : s.pc = 0x34fc)
    (sp : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x2334 ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ru := symRun_sound hopFail j s hp trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := fail_test c (s := hopFail.res.toState s) rfl
  have gu : RegsPreserved [] s (hopFail.res.toState s) := SymState.regsPreserved rfl s _
  have lt : ((hopFail.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_pos lt] at pv
  exact ⟨v,ru.trans rv,pv,fun r hr => (gv r hr).trans (gu r (by simp)),
    fun a => (mv a).trans (SymState.memEq_of_nil rfl s _ a)⟩

theorem ret_lo (j : CodeAt im 0x34f8 retCode) (c : CodeAt im 0x2618 d2Code) (hp : s.pc = 0x34f8)
    (sp : (s.getReg .x2).toNat < 0xfa0000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = 0x26d0 ∧ RegsPreserved [.x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ru := symRun_sound hopRet j s hp trivial
  obtain ⟨v,rv,pv,gv,mv⟩ := ret_test c (s := hopRet.res.toState s) rfl
  have gu : RegsPreserved [] s (hopRet.res.toState s) := SymState.regsPreserved rfl s _
  have lt : ((hopRet.res.toState s).getReg .x2).ult 0xfa0000#64 = true := by
    rw [gu _ (by simp)]; simp [BitVec.ult]; omega
  rw [if_pos lt] at pv
  exact ⟨v,ru.trans rv,pv,fun r hr => (gv r hr).trans (gu r (by simp)),
    fun a => (mv a).trans (SymState.memEq_of_nil rfl s _ a)⟩

end Sr.TopE.Select

namespace Sr.TopE.Select.Fallback
open Packed UO UO.Retry.Twins
open Packed.Setup (d3)
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxHeartbeats 900000
set_option maxRecDepth 8000

variable {im : Image} {pc : Word} {s t u orig : MachineState} {i j eb n : Nat}
  {d : WalkPlan} {es : List PEnt} {ys : List (List Node)} {k x cap : Nat}
  {m : Nat} {l r : Tr} {st nl nr : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
  {L R : PSt} {aux : MachineState → Nat → Prop}

def enterCode : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x00001b37#32,0x08700b93#32,
  0x0284bd83#32,0x000b3423#32,0x180d8a63#32]
def limitCode : List (BitVec 32) := [0x0184e303#32,0x0004e383#32,0x18737663#32]
def partnerCode : List (BitVec 32) :=
  [0x000a0c13#32,0x00030c93#32,0x00c0006f#32,0x00030c13#32,0x000a0c93#32]
def completeCode := enterCode ++ limitCode ++ [0x000d8393#32] ++ leafCode ++
  selectCode ++ partnerCode ++ ptrCode ++ flipCode ++ popMarkedCode ++
  packetCode ++ askCode ++ ecallCode ++ reduceCode ++ countCode ++ saveCode ++ [0xe60d9ae3#32]

theorem shared (hc : CodeAt im pc completeCode) : JoinBlocks im pc :=
  ⟨CodeAt.sub hc 66 14 (by decide),CodeAt.sub hc 80 4 (by decide),
   CodeAt.sub hc 84 1 (by decide),CodeAt.sub hc 85 8 (by decide)⟩

shrincs_block enterBlock := symRun {} (enterCode.take 5) 0x1000#64 5
shrincs_block kindBlock := symRun {} (enterCode.drop 5) 0x1000#64 3
shrincs_block limitBlock := symRun {} limitCode 0x1000#64 3
shrincs_block tipPtr := symRun {} [0x000d8393#32] 0x1000#64 1
shrincs_block againBlock := symRun {} [0xe60d9ae3#32] 0x1000#64 1

structure Context (s : MachineState) (i : Nat) : Prop extends Here s i where
  buf : s.getReg .x22 = 0x1000
  radix : s.getReg .x23 = 135
  tree : s.getMem 0x1008 = 0
  kind : s.getReg .x27 = s.getMem (W (stateAddr i+40))

theorem enter_at (hc : CodeAt im pc completeCode) : CodeAt im pc (enterCode.take 5) := by
  rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 5 (by decide)

theorem dispatch (hc : CodeAt im pc completeCode) {v : MachineState} (pv : v.pc = pc+20)
    (hi : i < 2048) (id : v.getReg .x8 = W i) (row : v.getReg .x9 = W (stateAddr i))
    (tbl : v.getReg .x18 = 0x40000) (buf : v.getReg .x22 = 0x1000#64)
    (rad : v.getReg .x23 = 135) :
    ∃ t, Steps im v 3 3 t ∧
      t.pc = (if v.getMem (W (stateAddr i+40)) = 0 then pc+432 else pc+32) ∧ Context t i ∧
      RegsPreserved [.x27] v t ∧ MemEqOutside [(0x1008,0x1010)] v t := by
  have far : BitVec.ofNat 64 (stateAddr i+40) ≠ 4104#64 := by
    intro he; have := congrArg BitVec.toNat he; simp [stateAddr] at this; omega
  have c : CodeAt im (pc+20) (enterCode.drop 5) := CodeAt.sub hc 5 3 (by decide)
  have step := symRun_reloc kindBlock rfl c v pv (by
    simp only [Result.obligs,kindBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,buf,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    norm_num; omega)
  let t := kindBlock.res.st.toState v (kindBlock.res.pc.eval v + (pc+20-4096#64))
  have gt : RegsPreserved [.x27] v t := SymState.regsPreserved rfl v _
  have mem (j : Word) : t.getMem j = if j = 4104#64 then 0 else v.getMem j := by
    simp [t,SymState.toState_getMem,kindBlock.res,memEval,Addr.eval,E.eval,buf]
  have kind : v.getMem (v.getReg .x9 + 40#64) = v.getMem (W (stateAddr i+40)) := by
    unfold W at row ⊢
    rw [row,bv_ofNat_add (stateAddr i) 40]
  refine ⟨t,step,?_,⟨⟨id,row,tbl⟩,buf,rad,?_,?_⟩,gt,?_⟩
  · rw [show t.pc = _ from SymState.toState_pc ..]
    change (if v.getMem (v.getReg .x9+40#64) == 0#64 then 4508#64 else 4108#64) + (pc+20-4096#64) = _
    rw [kind]
    by_cases h : v.getMem (W (stateAddr i+40)) = 0#64
    · simpa [h] using bv_reloc_off pc 20 4508 432 rfl
    · simpa [h] using bv_reloc_off pc 20 4108 32 rfl
  · simp [mem]
  · rw [mem,if_neg far]; exact kind
  · intro j hj
    rw [mem,if_neg]
    intro e; subst j; exact absurd (hj _ (List.mem_cons_self ..)) (by decide)

theorem point (hc : CodeAt im pc completeCode) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) :
    ∃ v, Steps im s 5 5 v ∧ v.pc = pc+20 ∧ Here v i ∧ v.getReg .x22 = 0x1000#64 ∧
      v.getReg .x23 = 135 ∧ RegsPreserved [.x9,.x18,.x22,.x23] s v ∧
      ∀ p, v.getMem p = s.getMem p := by
  have link := enter_at hc
  have run := symRun_reloc enterBlock rfl link s hp trivial
  let v := enterBlock.res.st.toState s (enterBlock.res.pc.eval s + (pc-4096#64))
  have pv : v.pc = pc+20 := bv_reloc_pc0 pc 20
  have gv : RegsPreserved [.x9,.x18,.x22,.x23] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  exact ⟨v,run,pv,⟨id,row,rfl⟩,rfl,rfl,gv,fun _ => rfl⟩

theorem enter (hc : CodeAt im pc completeCode) (hp : s.pc = pc)
    (hi : i < 2048) (id : s.getReg .x8 = W i) :
    ∃ t, Steps im s 8 8 t ∧
      t.pc = (if s.getMem (W (stateAddr i+40)) = 0 then pc+432 else pc+32) ∧ Context t i ∧
      RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t ∧ MemEqOutside [(0x1008,0x1010)] s t := by
  obtain ⟨v,run,pv,hv,buf,rad,gv,mv⟩ := point hc hp id
  obtain ⟨t,step,pt,ctx,gt,mt⟩ := dispatch hc pv hi hv.id hv.row hv.base buf rad
  rw [mv] at pt
  exact ⟨t,run.trans step,pt,ctx,gv.trans gt (by decide) (by decide),
    fun j hj => (mt j hj).trans (mv j)⟩

theorem gate (hc : CodeAt im pc completeCode) (hp : s.pc = pc+32)
    (hi : i < 2048) (a : Context s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+44 else pc+436) ∧
      t.getReg .x6 = W n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have c : CodeAt im (pc+32) limitCode := CodeAt.sub hc 8 3 (by decide)
  have step := symRun_reloc limitBlock rfl c s hp (by
    simp only [Result.obligs,limitBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,a.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [a.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w; unfold W at limit
    rw [a.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4500#64 else 4108#64) + (pc + 32 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 32 4108#64 44 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 32 4500#64 436 rfl

theorem again (hc : CodeAt im pc completeCode) (hp : s.pc = pc+428) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if s.getReg .x27 = 0 then pc+432 else pc+32) ∧
      RegsPreserved [] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc againBlock rfl (CodeAt.sub hc 107 1 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getReg .x27 != 0#64 then 3700#64 else 4100#64) + _ = _
  by_cases h : s.getReg .x27 = 0
  · simpa [h] using bv_reloc_off pc 428 4100 432 rfl
  · simpa [show s.getReg .x27 ≠ 0#64 from h] using bv_reloc_off pc 428 3700 32 rfl

private theorem leaf_oblig (s : MachineState) (i x : Nat) (hi : i < 2048)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 x)
    (ax : x%8 = 0) (lx : 0xd4000 ≤ x) (bx : x+72 ≤ MEMORY_BYTES) :
    leafBlock.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,leafBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,ptr,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)
private theorem leaf_mem (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (leafState s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [leafBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem leaf_words (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := leafState s z
    let x := s.getReg .x7
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ||| (s.getReg .x6 <<< 33) |||
      (s.getMem (x+16#64) <<< 40) ||| (s.getMem (x+40#64) <<< 41) |||
        (s.getMem (x+64#64) <<< 42) ∧
    t.getMem 4112#64 = s.getMem x ∧ t.getMem 4120#64 = s.getMem (x+8#64) ∧
    t.getMem 4128#64 = s.getMem (x+24#64) ∧ t.getMem 4136#64 = s.getMem (x+32#64) ∧
    t.getMem 4144#64 = s.getMem (x+48#64) ∧ t.getMem 4152#64 = s.getMem (x+56#64) := by
  simp [leafState,SymState.toState_getMem,leafBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

private theorem leaf_mask (a b c : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) <<< 40) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 41) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 42) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40 := by
  rw [← Z.mask3,BitVec.shiftLeft_or_distrib,BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add,← BitVec.shiftLeft_add]

theorem packet_leaf (code : CodeAt im (pc+48) leafCode) (s : MachineState) (hp : s.pc = pc+48)
    {i lf n treeId : Nat} {layer : Fin 4} (hi : i < 2048) (hl : lf < 1024) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 (0xd4000+72*lf))
    (hdr : s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = Z.leafHdr layer lf)
    (a b c : Node) (ha : NodeAt s (s.getReg .x7) a)
    (hb : NodeAt s (s.getReg .x7+24#64) b) (hd : NodeAt s (s.getReg .x7+48#64) c) :
    ∃ t, Steps im s 28 28 t ∧ t.pc = pc+320 ∧
      t.getReg .x24 = BitVec.ofNat 64 (n+1) ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25,.x28,.x29,.x30] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      Packet t (Fold.wireFoldLeaf layer treeId lf n [a,b,c]) := by
  have st := symRun_reloc leafBlock rfl code s hp (leaf_oblig s i _ hi node base ptr
    (by omega) (by omega) (by unfold MEMORY_BYTES; omega))
  let z := leafBlock.res.pc.eval s + (pc+48-4096#64)
  have mem := leaf_mem s z base
  refine ⟨leafState s z,st,bv_reloc_off pc 48 4368 320 rfl,
    (congrArg (· + 1#64) nonce).trans (bv_ofNat_add n 1),rfl,
    SymState.regsPreserved rfl s _,mem,?_⟩
  obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := leaf_words s z base
  obtain ⟨a0,a1,a2⟩ := ha
  obtain ⟨b0,b1,b2⟩ := hb
  obtain ⟨c0,c1,c2⟩ := hd
  rw [BitVec.add_assoc] at b1 b2 c1 c2
  change s.getMem (s.getReg .x7+40#64) = _ at b2
  change s.getMem (s.getReg .x7+64#64) = _ at c2
  rw [node.row,bv_ofNat_add (stateAddr i) 16,hdr,nonce,a2,b2,c2,
    BitVec.or_assoc (Z.leafHdr layer lf ||| _),BitVec.or_assoc (Z.leafHdr layer lf ||| _),
    leaf_mask,BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 n <<< 33),← BitVec.or_assoc,
    Z.header3 layer.isLt (by omega) hn] at w0
  unfold Fold.wireFoldLeaf wireCircuit
  refine ⟨_,rfl,?_⟩
  intro j hj
  interval_cases j
  · exact w0
  · exact (mem 4104#64 (by decide)).trans tree
  exacts [w2.trans a0,w3.trans a1,w4.trans b0,w5.trans b1,w6.trans c0,w7.trans c1]

theorem query_leaf (hc : JoinBlocks im pc) (code : CodeAt im (pc+48) leafCode) (s : MachineState) (hp : s.pc = pc+48)
    {d : WalkPlan} {ends : List (List Node)} {i k x cap n : Nat}
    (rows : Rows d s ends (.tip cap) i k x)
    (ht : k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40))) :
    Amt im s (tipP (htCtx d.layer d.tree ends) k x n) 43 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true n e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  have bounds := d.bounds
  let lf := leafAtIdx d.layer k x
  obtain ⟨_,hi,_,hl,hdr,addr,len,nds⟩ := rows
  rw [addr] at ptr
  have ends3 : ∃ a b c, ends.getD lf [] = [a,b,c] := by
    change (ends.getD lf []).length = 3 at len
    generalize ends.getD lf [] = es at len ⊢
    obtain ⟨a,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨b,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨c,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    simp at len
    exact ⟨a,b,c,by rw [len]⟩
  obtain ⟨a,b,c,h3⟩ := ends3
  unfold lf at h3
  rw [h3] at nds
  obtain ⟨u,ru,pu,lu,rr,gu,mu,pkt⟩ := packet_leaf (layer := d.layer) (lf := lf) code s hp (by omega) (by omega) hn node base tree nonce ptr hdr
    a b c (by rw [ptr]; exact nds 0 (by decide))
    (by rw [ptr,bv_ofNat_add _ 24]; exact nds 1 (by decide))
    (by rw [ptr,bv_ofNat_add _ 48]; exact nds 2 (by decide))
  have p := hash_core hc u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m) pkt
  simp only [tipP,htCtx,if_pos ht,h3,pure_bind]
  refine Amt.steps (k1 := 28) (K := 15) ru le_rfl le_rfl (Amt.bind p le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans lu,
    (gt _ (by decide)).trans rr,by simp [record]; omega⟩,
    gu.trans gt (by decide) (by decide),?_⟩
  intro a ha
  rw [mt,mu]
  all_goals
    simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
    omega

def clearFrom (s : MachineState) (eb j n : Nat) :=
  ∀ k, j ≤ k → k < n → fld 32 s eb k = 0

theorem clearFrom.move {start : Nat} (h : clearFrom s eb start n)
    (same : Eqr s t eb (eb+24*n)) : clearFrom t eb start n :=
  fun k lo hi => (fld_congr same hi).trans (h k lo hi)

theorem clearFrom.cons (z : fld 32 s eb j = 0)
    (tail : clearFrom t eb (j+1) n) (same : Eqr s t eb (eb+24*(j+1))) :
    clearFrom t eb j n := by
  intro k lo hi
  by_cases e : k = j
  · subst k
    exact (fld_congr same (show j < j+1 by omega)).trans z
  exact tail k (by omega) hi

def changes (i eb j n : Nat) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+32),(eb+24*j,eb+24*n)]

structure Slab (s : MachineState) (i eb cap : Nat) (tip : Bool) (es : List PEnt) : Prop where
  high : i < 2048
  align : eb%8 = 0
  lo : 0x700000 ≤ eb
  room : eb+24*cap ≤ MEMORY_BYTES
  small : cap < 65535
  len : es.length ≤ cap
  count : countAt s (stateAddr i) = es.length
  limit : (extractWord32 (s.getMem (W (stateAddr i))) 0).toNat = cap
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb
  data : Marked s eb (es.mapIdx (record tip))

variable {tip : Bool}

theorem Slab.move (a : Slab s i eb cap tip es)
    (same : ∀ j, 0x40000 ≤ j → j < MEMORY_BYTES → t.getMem (W j) = s.getMem (W j)) :
    Slab t i eb cap tip es := by
  have := a.high
  have := a.lo
  have := a.room
  have := a.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  refine ⟨a.high,a.align,a.lo,a.room,a.small,a.len,?_,?_,?_,a.data.move ?_⟩
  · unfold countAt; unfold W at same
    rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)]; exact a.count
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),a.ptr]
  · intro j lo hi
    rw [List.length_mapIdx] at hi
    exact same j (by omega) (by omega)

theorem changes.rows (hi : i < 2048) (lo : 0x700000 ≤ eb)
    (h : MemEqOutside (changes i eb j n) s t) : RowFrame d s t := by
  have bounds := d.bounds
  constructor
  · intro y hy o ho side
    apply h
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro y yl yh
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem changes.trans {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c)
    (h : MemEqOutside (changes i eb a b) s t) (h' : MemEqOutside (changes i eb b c) t u) :
    MemEqOutside (changes i eb a c) s u := by
  intro p hp
  rw [h',h]
  all_goals
    simp only [changes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
    omega

def modified := [.x15,.x16] ++ askClob

theorem Context.keep {rs : List Reg} (a : Context s i) (g : RegsPreserved rs s t)
    (cl : rs ⊆ modified) (tree : t.getMem 0x1008 = s.getMem 0x1008)
    (kind : t.getMem (W (stateAddr i+40)) = s.getMem (W (stateAddr i+40))) :
    Context t i := by
  have h : RegsPreserved modified s t := fun r hr => g r (fun e => hr (cl e))
  exact ⟨a.toHere.keep h (by decide),(h _ (by decide)).trans a.buf,
    (h _ (by decide)).trans a.radix,tree.trans a.tree,
    (h _ (by decide)).trans (a.kind.trans kind.symm)⟩

theorem append (hc : CodeAt im pc completeCode) (hp : s.pc = pc+372)
    (ctx : Context s i) (a : Slab s i eb cap tip es)
    (lt : es.length < cap) (e : PEnt) (ready : Ready s tip es.length e) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = (if s.getReg .x27 = 0 then pc+432 else pc+32) ∧
      Context t i ∧ Slab t i eb cap tip (es++[e]) ∧ fld 32 t eb es.length = 0 ∧
      RegsPreserved modified s t ∧
      extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr i+24))) 1 ∧
      MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
  have := a.small
  have := a.high
  have := a.lo
  have := a.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  have ca : CodeAt im (pc+372) countCode := CodeAt.sub hc 93 9 (by decide)
  have cb : CodeAt im (pc+408) saveCode := CodeAt.sub hc 102 5 (by decide)
  obtain ⟨v,run,pv,gv,ptr,_,_,cnt,sel,mv⟩ := count_run ca s hp (stateAddr i) eb es.length
    (by unfold stateAddr; omega) (by unfold stateAddr; omega) ctx.row a.count a.ptr (by omega)
  obtain ⟨w,step,pw,gw,mw,ent,link,zero⟩ := save_run cb v
    (by rw [pv,BitVec.add_assoc]; rfl) eb es.length a.align (by omega)
    (record tip es.length e) ptr ((gv _ (by decide)).trans ready.low)
    ((gv _ (by decide)).trans ready.high) ready.top ((gv _ (by decide)).trans ready.left)
    ((gv _ (by decide)).trans ready.right) ready.tags.1 ready.tags.2
  obtain ⟨t,back,pt,gt,mt⟩ := again (s := w) hc (by rw [pw,BitVec.add_assoc]; rfl)
  have reg : RegsPreserved modified s w := gv.trans gw (by decide) (by decide)
  rw [reg _ (by decide)] at pt
  have regs : RegsPreserved modified s t := reg.trans gt (by decide) (by decide)
  have mem : MemEqOutside [(stateAddr i+24,stateAddr i+32),(eb+24*es.length,eb+24*(es.length+1))] s t := by
    intro p h
    rw [mt,mw,mv] <;> simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢ <;> tauto
  have same (j : Nat) (hj : j < MEMORY_BYTES) (h1 : j < stateAddr i+24 ∨ stateAddr i+32 ≤ j)
      (h2 : j < eb+24*es.length) : t.getMem (W j) = s.getMem (W j) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp [h1,h2]
  have equal : t.getMem (W (stateAddr i+24)) = v.getMem (W (stateAddr i+24)) := by
    rw [mt]; apply mw
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    omega
  have g : Payload s w eb es.length := by
    apply payload_of_mem
    intro j h1 h2
    rw [← mt]
    exact same j (by omega) (by unfold stateAddr; omega) h2
  have data := a.data.extend (e := e) g ent zero
  refine ⟨t,(run.trans step).trans back,pt,ctx.keep regs (fun _ x => x) ?_ ?_,
    ⟨a.high,a.align,a.lo,a.room,a.small,by simp; omega,?_,?_,?_,data.move (fun _ _ _ => mt _)⟩,
    by unfold fld lw; rw [mt]; exact link,regs,by rw [equal]; exact sel,mem⟩
  · apply mem
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · exact same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega)
  · unfold W at equal
    simp only [countAt,equal,List.length_append,List.length_singleton]
    exact cnt
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by omega) (by unfold stateAddr; omega),a.ptr]

theorem tip_pointer (rows : Rows d s ys (.tip cap) i k x) :
    s.getMem (W (stateAddr i+40)) ≠ 0 := by
  have b := d.bounds
  obtain ⟨_,_,_,hl,_,ptr,_⟩ := rows
  unfold W
  rw [ptr]
  intro eq
  have z := congrArg BitVec.toNat eq
  rw [bv_ofNat_toNat_of_lt (by omega)] at z
  change _ = 0 at z
  omega

theorem question (hc : CodeAt im pc completeCode) (hp : s.pc = pc+32)
    (ctx : Context s i) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) (loc : Located 3 (.tip cap) i k x)
    (lt : es.length < cap) :
    Amt im s (tipP (htCtx 3 0 ys) k x es.length) 47 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true es.length e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  obtain ⟨v,run,pv,nonce,gv,mv⟩ := gate hc hp a.high ctx a.count a.limit
  rw [if_pos lt] at pv
  have c : CodeAt im (pc+44) [0x000d8393#32] := CodeAt.sub hc 11 1 (by decide)
  have step := symRun_reloc tipPtr rfl c v pv trivial
  let w := tipPtr.res.st.toState v (tipPtr.res.pc.eval v + (pc+44-4096#64))
  have pw : w.pc = pc+48 := bv_reloc_off pc 44 4100 48 rfl
  have gw : RegsPreserved [.x7] v w := SymState.regsPreserved rfl v _
  have g : RegsPreserved askClob s w := gv.trans gw (by decide) (by decide)
  have mw : RowFrame d3.top s w := ⟨fun _ _ _ _ _ => mv _,fun _ _ _ => mv _⟩
  have cw := ctx.keep g (by decide) (mv _) (mv _)
  have ptr : w.getReg .x7 = w.getMem (W (stateAddr i+40)) := by
    change v.getReg .x27 = _
    rw [gv _ (by decide),ctx.kind]
    exact (mv _).symm
  have five : cap = 5 := loc.tip.1
  have code : CodeAt im (pc+48) leafCode := CodeAt.sub hc 12 28 (by decide)
  have q := query_leaf (shared hc) code w pw (mw.rows rows) loc.tip.2 (n := es.length)
    (by omega) cw.toHere cw.buf cw.radix cw.tree nonce ptr
  refine Amt.steps (k1 := 4) (K := 43) (run.trans step) le_rfl le_rfl (q.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,ready,gt,mt⟩
  exact ⟨calls,pt,ready,g.trans gt (by decide) (by decide),fun j hj => (mt j hj).trans (mv j)⟩

theorem tips_run (hc : CodeAt im pc completeCode)
    (loc : Located 3 (.tip cap) i k x) (m : Nat) (len : es.length+m = cap)
    (hp : s.pc = pc+32) (ctx : Context s i) (a : Slab s i eb cap true es)
    (rows : Rows d3.top s ys (.tip cap) i k x) :
    Amt im s (tipsP (htCtx 3 0 ys) k x m es) (62*m+3) fun t F _ calls =>
      calls = m ∧ F.length = cap ∧ t.pc = pc+436 ∧ Slab t i eb cap true F ∧
      clearFrom t eb es.length cap ∧ RegsPreserved modified s t ∧ MemEqOutside (changes i eb es.length cap) s t := by
  induction m generalizing s es with
  | zero =>
    obtain ⟨t,run,pt,_,gt,mt⟩ := gate hc hp a.high ctx a.count a.limit
    rw [if_neg (by omega)] at pt
    rw [tipsP]
    exact Amt.steps (k1 := 3) (K := 0) run le_rfl le_rfl
      (Amt.pure ⟨rfl,by omega,pt,a.move (fun _ _ _ => mt _),fun _ _ _ => by omega,fun r hr => gt r
        (fun h => hr ((by decide : [Reg.x6,.x7] ⊆ modified) h)),fun j _ => mt j⟩)
  | succ m ih =>
    have lt : es.length < cap := by omega
    rw [tipsP]
    refine Amt.bind (question hc hp ctx a rows loc lt) (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,ready,gu,mu⟩
    have same (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
        u.getMem (W j) = s.getMem (W j) := by
      apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
      simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    have hi := a.high
    have cu := ctx.keep gu (by decide) (mu _ (by decide))
      (same _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega))
    obtain ⟨v,step,pv,cv,av,zv,gv,_,mv⟩ := append hc pu cu (a.move same) lt e ready
    have nz : u.getReg .x27 ≠ 0 := by rw [gu _ (by decide),ctx.kind]; exact tip_pointer rows
    rw [if_neg nz] at pv
    have mem : MemEqOutside (changes i eb es.length (es++[e]).length) s v := by
      intro p h
      rw [mv,mu]
      all_goals
        simp only [changes,askRange,List.length_append,List.length_singleton,List.forall_mem_cons,
          List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
        omega
    have len' : (es++[e]).length + m = cap := by simp; omega
    have tail := ih len' pv cv av ((changes.rows hi a.lo mem).rows rows)
    refine Amt.mono (K := 15+(62*m+3)) ?_ (by omega) (fun _ _ _ _ _ res => res)
    refine Amt.steps (k1 := 15) step le_rfl le_rfl (tail.mono le_rfl ?_)
    rintro t F _ _ _ ⟨calls,lenF,pt,atF,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at zt mt
    have old : Eqr v t eb (eb+24*(es.length+1)) := by
      have := a.lo
      have := a.room
      intro j lo hi
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [changes,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    exact ⟨by omega,lenF,pt,atF,clearFrom.cons zv zt old,(gu.trans gv (by decide) (by decide) :
      RegsPreserved modified s v).trans gt (by decide) (by decide),
      changes.trans (b := es.length+1) (by omega) (by omega) (by simpa using mem) mt⟩

theorem restore_slab {tip : Bool} (hd : d3.top.Descriptors s ys) (il : 2 ≤ i)
    (ih : i < 2*d3.top.width) (capEq : d3.capacity i = cap) (len : es.length ≤ cap)
    (cnt : countAt s (stateAddr i) = es.length)
    (data : Marked s (d3.entry i) (es.mapIdx (record tip))) :
    Slab s i (d3.entry i) cap tip es := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  obtain ⟨al,lo,_,small,_⟩ := v.1 i il ih
  have hi := WalkPlan.entry_room v il ih
  obtain ⟨limit,ptr⟩ := hd.2 i il ih
  have bound : d3.bucket 1 ≤ MEMORY_BYTES := by rw [Setup.top_bounds.1]; decide
  have := d3.top.bounds
  subst cap
  exact ⟨by omega,al,lo,hi.trans bound,small,len,cnt,limit,ptr,data⟩

def CompletedTip (i cap : Nat) (t : MachineState) (a : Top.Child) : Prop :=
  ∃ F, a = (.tip F,cap,loneP F (List.range cap)) ∧ F.length = cap ∧
    Slab t i (d3.entry i) cap true F ∧ Batch t (.tip cap) i (.tip F)

theorem batch_tip (hc : CodeAt im pc completeCode) (hp : s.pc = pc)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (11+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+436 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have bounds := d3.top.bounds
  have il := rows.1
  have ih := rows.2.1
  have size := rows.2.2.1
  have slab := restore_slab hd (by omega) ih size ev rest.1 rest.2
  obtain ⟨u,go,pu,ctx,gu,mu⟩ := enter hc hp slab.high id
  rw [if_neg (tip_pointer rows)] at pu
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES) :
      u.getMem (W j) = s.getMem (W j) := by
    apply mu
    unfold W; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hi; omega)]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have ru : RowFrame d3.top s u := by
    constructor
    · intro y hy o ho _
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr MEMORY_BYTES; omega)
    · intro z lo hi
      exact high z (by omega) (by unfold MEMORY_BYTES; omega)
  have := slab.len
  have run := tips_run hc loc (cap-es.length) (by omega) pu ctx (slab.move high) (ru.rows rows)
  rw [batchP,show 11+62*(cap-es.length) = 8+(62*(cap-es.length)+3) by omega]
  refine Amt.steps (k1 := 8) go le_rfl le_rfl (Amt.bind run le_rfl ?_)
  rintro t F _ _ _ ⟨calls,len,pt,atF,zt,gt,mt⟩
  have mem : MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
    intro p h
    rw [mt p h,mu]
    simp only [changes,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at h ⊢
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have room : d3.entry i+24*F.length ≤ d3.bucket 1 := by
    rw [len,← size]
    exact WalkPlan.entry_room valid (by omega) ih
  have data : ListAt d3.top false t i (F.mapIdx (record true)) := by
    refine ⟨atF.ptr,?_,atF.data.1,by simp⟩
    rw [List.length_mapIdx]
    exact room.trans (by rw [Setup.top_bounds.1]; decide)
  refine Amt.pure ⟨by omega,pt,(gt _ (by decide)).trans (gu _ (by decide)),
    (gt _ (by decide)).trans ctx.id,(changes.rows slab.high slab.lo mem).descriptors hd,
    ⟨F,by rw [len],len,atF,ih,size,by omega,room,data⟩,zt,mem⟩

theorem side_run (hc : CodeAt im pc completeCode) (s : MachineState) (hp : s.pc = pc+160)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if st%2 = 0 then pc+188 else pc+176) ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      RegsPreserved [.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+160) selectCode := CodeAt.sub hc 40 4 (by decide)
  have step := symRun_reloc selectBlock rfl c s hp (by
    simp only [Result.obligs,selectBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  refine ⟨_,step,?_,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    change (if v == 0#64 then 4124#64 else 4112#64) + (pc + 160 - 4096#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    by_cases z : v = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 160 4124 188 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 160 4112 176 rfl
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

private theorem ref_addr (base : Word) (eb j : Nat) (h : base.toNat = eb) :
    base + (((BitVec.ofNat 64 (j+1) <<< 1) + BitVec.ofNat 64 (j+1)) <<< 3) +
      18446744073709551592#64 = BitVec.ofNat 64 (eb+24*j) := by
  rw [show base = BitVec.ofNat 64 eb by rw [← h]; simp,t24,bv_ofNat_add,
    show eb+24*(j+1) = eb+24*j+24 by omega,← bv_ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem addresses (hc : CodeAt im pc completeCode) (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have c : CodeAt im (pc+196) ptrCode := CodeAt.sub hc 49 14 (by decide)
  have step := symRun_reloc ptrBlock rfl c s hp (by
    simp only [Result.obligs,ptrBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let u := ptrBlock.res.st.toState s (ptrBlock.res.pc.eval s + (pc+196-4096#64))
  have g : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addr
    rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addr
    rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then pc+256 else pc+252 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (pc+196-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 196 4156 256 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 196 4152 252 rfl
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    exact ⟨u,14,Or.inl rfl,step,up,ul,ur,by rw [if_neg (by omega)]; exact ul,g,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have f : CodeAt im (pc+252) flipCode := CodeAt.sub hc 63 1 (by decide)
    have z := symRun_reloc flipBlock rfl f u up trivial
    have gt := SymState.regsPreserved (st := flipBlock.res.st) (clob := [.x29]) rfl u
      (flipBlock.res.pc.eval u + (pc+252-4096#64))
    exact ⟨_,15,Or.inr rfl,step.trans z,bv_reloc_off pc 252 4100 256 rfl,ul,ur,
      by rw [if_pos e]; exact ur,g.trans gt (by decide) (by decide),fun _ => rfl⟩

shrincs_block leftPartner := symRun {} (partnerCode.take 3) 0x1000#64 3
shrincs_block rightPartner := symRun {} (partnerCode.drop 3) 0x1000#64 2

theorem partners_run (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (hi : i < 1024) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (idx : s.getReg .x20 = W ((st-1)/2+1)) :
    ∃ t n, n ≤ 7 ∧ Steps im s n n t ∧ t.pc = pc+196 ∧
      t.getReg .x7 = W (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,base,v,gu,mu⟩ := side_run hc s hp (st := st) hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : u.getReg .x6 = W (headAt s i) := by
    rw [gu _ (by decide),← head]; simp [W]
  have active : u.getReg .x20 = W ((st-1)/2+1) := (gu _ (by decide)).trans idx
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e,Nat.zero_ne_one,ite_false] at opp own
    have c : CodeAt im (pc+188) (partnerCode.drop 3) := CodeAt.sub hc 47 2 (by decide)
    have step := symRun_reloc rightPartner rfl c u pu trivial
    have g := SymState.regsPreserved (st := rightPartner.res.st) (clob := [.x24,.x25]) rfl u
      (rightPartner.res.pc.eval u + (pc + 188 - 4096#64))
    exact ⟨_,6,by decide,ru.trans step,bv_reloc_off pc 188 4104 196 rfl,base,v,
      by rw [opp]; exact num,by rw [own]; exact active,gu.trans g (by decide) (by decide),mu⟩
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    have c : CodeAt im (pc+176) (partnerCode.take 3) := CodeAt.sub hc 44 3 (by decide)
    have step := symRun_reloc leftPartner rfl c u pu trivial
    have g := SymState.regsPreserved (st := leftPartner.res.st) (clob := [.x24,.x25]) rfl u
      (leftPartner.res.pc.eval u + (pc + 176 - 4096#64))
    exact ⟨_,7,by decide,ru.trans step,bv_reloc_off pc 176 4116 196 rfl,base,v,
      by rw [own]; exact active,by rw [opp]; exact num,gu.trans g (by decide) (by decide),mu⟩

structure ChildAt (s : MachineState) (i : Nat) (a : PSt) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  high : d3.entry i + 24*a.es.length ≤ d3.bucket 1
  data : ∃ tip, EntsAt s (d3.entry i) (a.es.mapIdx (record tip))

theorem ChildAt.read (a : ChildAt s i L) (il : 2 ≤ i) (ih : i < 824) (lt : j < L.es.length) :
    let b := d3.entry i
    b%8 = 0 ∧ 0x700000 ≤ b ∧ b+24*L.es.length ≤ MEMORY_BYTES ∧
    Val s (b+24*j) (L.at' j) := by
  have v : d3.top.Valid := Setup.plan_valid 3 0
  obtain ⟨al,lo,_⟩ := v.1 i il ih
  obtain ⟨tip,d⟩ := a.data
  have hl := a.high
  rw [Setup.top_bounds.1] at hl
  have entry : d3.top.entry i = d3.entry i := rfl
  rw [entry] at lo
  have val := (d j (by simpa using lt)).1
  refine ⟨al,lo,by unfold MEMORY_BYTES; omega,?_⟩
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,lt,record,PSt.at'] using val

theorem take_pair (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (il : 2 ≤ i) (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i) (idx : s.getReg .x20 = W ((st-1)/2+1))
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length) :
    ∃ t k, k ≤ 24 ∧ Steps im s k k t ∧ t.pc = pc+264 ∧
      t.getReg .x24 = W (p.1+1) ∧ t.getReg .x25 = W (p.2+1) ∧
      t.getReg .x13 = W (d3.entry (2*i)+24*p.1) ∧
      t.getReg .x14 = W (d3.entry (2*i+1)+24*p.2) ∧
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d3 t i st q := by
  obtain ⟨u,n,hn,ru,pu,base,v,x,y,gu,mu⟩ := partners_run hc hp (by omega) node cur head idx
  obtain ⟨w,m,hm,rw',pw,z,w',ptr,gw,mw⟩ := addresses hc u pu (d := d3) (p := p) (by omega)
    base v x y (by rw [mu]; exact a.ptr) (by rw [mu]; exact b.ptr)
  have mem (r : Word) : w.getMem r = s.getMem r := (mw r).trans (mu r)
  have hw := (node.keep gu (by decide)).keep gw (by decide)
  have link : CodeAt im (pc+256) popMarkedCode := CodeAt.sub hc 64 2 (by decide)
  have pop : ∃ t, Steps im w 2 2 t ∧ t.pc = pc+256+8 ∧ RegsPreserved [.x29] w t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] w t ∧ Cursor d3 t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · obtain ⟨al,lo,bound,_⟩ := a.read (by omega) (by omega) lt.1
      have c := cur.same (t := w) mem
      simp only [Cursor,e,Nat.add_zero,Nat.zero_ne_one,ite_false] at c ptr ⊢
      exact pop_marked_run link w pw _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo L.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.1 ptr
    · obtain ⟨al,lo,bound,_⟩ := b.read (by omega) (by omega) lt.2
      have c := cur.same (t := w) mem
      simp only [Cursor,e,ite_true] at c ptr ⊢
      exact pop_marked_run link w pw _ _ _ _ (by unfold stateAddr; omega)
        (by unfold stateAddr; omega) al lo R.es bound p q c hw.row _ (by simp [show (st+1)%2 = 1-st%2 by omega,e]) lt.2 ptr
  obtain ⟨t,rt,pt,gt,mt,ct⟩ := pop
  refine ⟨t,_,by show n+m+2 ≤ 24; omega,(ru.trans rw').trans rt,
    by rw [pt,BitVec.add_assoc]; rfl,?_,?_,(gt _ (by decide)).trans z,
    (gt _ (by decide)).trans w',?_,fun a ha => (mt a ha).trans (mem a),ct⟩
  · rw [gt _ (by decide),gw _ (by decide),x]
  · rw [gt _ (by decide),gw _ (by decide),y]
  · exact (gu.trans gw (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s w).trans gt
      (by decide) (by decide)

theorem query_join (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i) (idx : s.getReg .x20 = W ((st-1)/2+1))
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (lt : p.1 < L.es.length ∧ p.2 < R.es.length)
    (small : p.1 < 65535 ∧ p.2 < 65535) (j : Nat) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 53 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t false j e ∧ ixs e = p ∧
      RegsPreserved askClob s t ∧ MemEqOutside (joinRange i) s t ∧ Cursor d3 t i st q := by
  have hi : i < 412 := rows.2.1
  obtain ⟨u,n,hn,ru,pu,ux,uy,pl,pr,gu,mu,cq⟩ :=
    take_pair hc hp il hi ctx.toHere cur head idx a b lt
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨ax,lx,bx,vl⟩ := a.read (by omega) (by omega) lt.1
  obtain ⟨ay,ly,by',vr⟩ := b.read (by omega) (by omega) lt.2
  have read (j : Nat) (hj : j < MEMORY_BYTES) (outside : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) :
      u.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) :=
    Z.outN mu hj (by simpa using outside)
  have val {j : Nat} {v : Node} (lo : 0x700000 ≤ j) (up : j+16 ≤ MEMORY_BYTES) (z : Val s j v) :
      Val u j v :=
    ⟨(read _ (by omega) (by unfold stateAddr; omega)).trans z.1,
     (read _ (by omega) (by unfold stateAddr; omega)).trans z.2.1,z.2.2⟩
  have word : i ≠ 1 → u.getMem (W (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 x (k-1) 0 0 := by
    intro ne
    have hdr : s.getMem (W (stateAddr i+16)) = W (512+3*4096+x*65536+(k-1)*2^28) :=
      rows.2.2.2.2.2.2.1 ne
    have := loc.1
    have := loc.2.1
    unfold W at hdr ⊢
    rw [read _ (by unfold stateAddr; omega) (by omega),hdr]
    simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (by omega : x < 4096),
      Nat.mod_eq_of_lt (by omega : k-1 < 32)]
  have tree : u.getMem 0x1008 = 0 :=
    (read 0x1008 (by decide) (by unfold stateAddr; omega)).trans ctx.tree
  obtain ⟨v,rv,pv,gv,mv,pkt⟩ := packet_core (shared hc) u pu hi (ctx.toHere.keep gu (by decide))
    ((gu _ (by decide)).trans ctx.buf) pl pr (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) tree (val (by omega) (by omega) vl)
    (val (by omega) (by omega) vr) (k := k) (j := x) word
  have ne : i ≠ 1 := by omega
  rw [if_neg ne] at pv
  have g : RegsPreserved askClob s v := gu.trans gv (by decide) (by decide)
  have z := hash_core (shared hc) v pv ((g _ (by decide)).trans ctx.buf)
    ((g _ (by decide)).trans ctx.radix) (pkt ne)
  have notTip : ¬ (k = 0 ∨ k = 1 ∧ htDeep 3 ≤ 2*x) := loc.join.2.1
  simp only [askP,htCtx,if_neg notTip,pure_bind]
  refine Amt.steps (k1 := 38) (K := 15) (ru.trans rv) (by omega) (by omega) (Amt.bind z le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,
    (gt _ (by decide)).trans ((gv _ (by decide)).trans ux),
    (gt _ (by decide)).trans ((gv _ (by decide)).trans uy),by simp [record]; omega⟩,
    rfl,g.trans gt (by decide) (by decide),?_,?_⟩
  · intro j hj
    rw [mt,mv,mu]
    all_goals
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega
  · apply Cursor.frameHash (d := d3.top) cq (Setup.plan_valid 3 0) (by omega) hi
    intro j lo up
    rw [mt,mv] <;> rw [bv_ofNat_toNat_of_lt up] <;>
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] <;> omega

def update (i eb j n : Nat) :=
  [(0x1000,0x1008),(0x1010,0x1060),(stateAddr i+24,stateAddr i+40),(eb+24*j,eb+24*n)]

theorem moved (a : Slab s i eb cap false es) (mem : MemEqOutside (joinRange i) s t) :
    Slab t i eb cap false es := by
  have := a.high
  have := a.lo
  have := a.room
  have := a.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  have same (j : Nat) (lo : 0x40000 ≤ j) (hi : j < MEMORY_BYTES)
      (far : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) : t.getMem (W j) = s.getMem (W j) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  refine ⟨a.high,a.align,a.lo,a.room,a.small,a.len,?_,?_,?_,a.data.move ?_⟩
  · unfold countAt; unfold W at same
    rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega) (by omega)]
    exact a.count
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega) (by omega),a.limit]
  · rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega) (by omega),a.ptr]
  · intro j lo hi
    rw [List.length_mapIdx] at hi
    exact same j (by omega) (by omega) (by unfold stateAddr; omega)

theorem cursor_after (hi : i < 412) (il : 2 ≤ i)
    (cur : Cursor d3 s i st q) (size : d3.capacity i = cap)
    (a : ChildAt orig (2*i) L) (b : ChildAt orig (2*i+1) R)
    (pairs : ∀ p ∈ q, p.1 < L.es.length ∧ p.2 < R.es.length)
    (sel : extractWord32 (t.getMem (W (stateAddr i+24))) 1 =
        extractWord32 (s.getMem (W (stateAddr i+24))) 1)
    (lt : n < cap)
    (mem : MemEqOutside [(stateAddr i+24,stateAddr i+32),
      (d3.entry i+24*n,d3.entry i+24*(n+1))] s t) : Cursor d3 t i st q := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (valid.1 i il (by change i < 824; omega)).2.1
  have links {j len : Nat} (ij : i < j) (jh : j < 824)
      (bound : d3.entry j+24*len ≤ d3.bucket 1) (k : Nat) (hk : k < len) :
      fld 32 t (d3.entry j) k = fld 32 s (d3.entry j) k := by
    have before : d3.entry i+24*d3.capacity i ≤ d3.entry j := WalkPlan.slab_before valid il ij jh
    rw [size] at before
    rw [Setup.top_bounds.1] at bound
    unfold fld lw
    rw [mem]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  obtain ⟨side,xs,hd,ch,eq⟩ := cur
  unfold W at sel
  refine ⟨by rw [sel,side],xs,?_,Chain.congr ?_ ch,eq⟩
  · rw [mem,hd]
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro j hj
    rw [eq] at pairs
    have h := pairs _ (List.mem_map_of_mem (f := fun k =>
      if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · rw [e,Nat.add_zero]
      rw [if_neg (by omega)] at h
      exact links (by omega) (by omega) a.high j h.1
    · rw [e]
      rw [if_pos (by omega)] at h
      exact links (by omega) (by omega) b.high j h.2

theorem pending_run (hc : CodeAt im pc completeCode) (hp : s.pc = pc+160)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i) (idx : s.getReg .x20 = W ((st-1)/2+1))
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 68 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+432 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved modified s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pair := mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))
  have run := query_join hc hp il ctx cur head idx a b loc rows (by omega) (by omega) es.length
  rw [← bind_pure (askP _ _ _ _ _ _)]
  refine Amt.bind run (by decide) ?_
  rintro u e cost calls fee ⟨rfl,pu,ready,eq,gu,mu,cq⟩
  have cu : Context u i := by
    apply ctx.keep gu (by decide)
    · apply mu
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
      omega
    · apply mu
      unfold W; rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
      omega
  obtain ⟨t,step,pt,ct,atF,zt,gt,sel,mt⟩ := append hc pu cu (moved slab mu) lt e ready
  have zero : u.getReg .x27 = 0 := (gu _ (by decide)).trans (ctx.kind.trans rows.2.2.2.2.2.1)
  rw [if_pos zero] at pt
  have next := mi.ask lt eq
  have tail : Cursor d3 t i st q := by
    refine cursor_after hi il cq rows.2.2.1 a b ?_ sel lt mt
    intro z hz
    have := next.rng z (List.mem_append_right _ hz)
    omega
  refine (Amt.steps (k1 := 15) (K := 0) step le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ res => res)
  refine ⟨rfl,pt,eq,ct,tail,next,atF,zt,gu.trans gt (by decide) (by decide),?_⟩
  intro j hj
  rw [mt,mu]
  all_goals
    simp only [update,joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at hj ⊢
    omega

def flowCode : List (BitVec 32) := [
  0x0080006f#32,0x0240006f#32,0x0184e303#32,0x0004e383#32,0x00737c63#32,
  0x0204e303#32,0x00030a63#32,0x001d0a13#32,0x001a5a13#32,0xecdff06f#32]
def code := completeCode ++ flowCode
theorem code_length : code.length = 118 := rfl
theorem first (hc : CodeAt im pc code) : CodeAt im pc completeCode :=
  (Survive.Fold91.split_code hc).1

shrincs_block skip := symRun {} (flowCode.take 1) 0x1000#64 1
shrincs_block returnTip := symRun {} ((flowCode.drop 1).take 1) 0x1000#64 1
shrincs_block checkFull := symRun {} ((flowCode.drop 2).take 3) 0x1000#64 3
shrincs_block checkHead := symRun {} ((flowCode.drop 5).take 2) 0x1000#64 2
shrincs_block pairIndex := symRun {} (flowCode.drop 7) 0x1000#64 3

theorem full (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (ctx : Context s i) (a : Slab s i eb cap false es) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if es.length < cap then pc+452 else pc+472) ∧
      RegsPreserved [.x6,.x7] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  have one : CodeAt im (pc+432) (flowCode.take 1) := CodeAt.sub hc 108 1 (by decide)
  have ru := symRun_reloc skip rfl one s hp trivial
  let u := skip.res.st.toState s (skip.res.pc.eval s + (pc+432-4096#64))
  have pu : u.pc = pc+440 := bv_reloc_off pc 432 4104 440 rfl
  have c : CodeAt im (pc+440) ((flowCode.drop 2).take 3) := CodeAt.sub hc 110 3 (by decide)
  have hi := a.high
  have row : u.getReg .x9 = BitVec.ofNat 64 (stateAddr i) := ctx.row
  have step := symRun_reloc checkFull rfl c u pu (by
    simp only [Result.obligs,checkFull.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (u.getMem (u.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (u.getMem (u.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = es.length := by
    unfold v
    rw [row,bv_ofNat_add (stateAddr i) 24,← a.count,countAt]
    change ((extractWord32 (s.getMem _) 0).zeroExtend 64).toNat = _
    simp; omega
  have wc : w.toNat = cap := by
    unfold w
    rw [row,← a.limit]
    change ((extractWord32 (s.getMem _) 0).zeroExtend 64).toNat = _
    simp [W]; omega
  have g : RegsPreserved [.x6,.x7] u
      (checkFull.res.st.toState u (checkFull.res.pc.eval u+(pc+440-4096#64))) :=
    SymState.regsPreserved rfl u _
  have g0 : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  refine ⟨_,ru.trans step,?_,g0.trans g (by decide) (by decide),fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4128#64 else 4108#64) + (pc+440-4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ es.length < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : es.length < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 440 4108#64 452 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 440 4128#64 472 rfl

theorem queue (hc : CodeAt im pc code) (hp : s.pc = pc+452)
    (hi : i < 412) (node : Here s i) (cur : Cursor d3 s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+476 else pc+460) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+452) ((flowCode.drop 5).take 2) := CodeAt.sub hc 113 2 (by decide)
  have step := symRun_reloc checkHead rfl c s hp (by
    simp only [Result.obligs,checkHead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 32#64)) 0).zeroExtend 64
  have val : v.toNat = headAt s i := by
    unfold v headAt
    rw [node.row,bv_ofNat_add (stateAddr i) 32]
    simp; omega
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if v == 0#64 then 4120#64 else 4104#64) + (pc+452-4096#64) = _
  have eq : v = 0#64 ↔ q = [] := by rw [← BitVec.toNat_inj,val]; exact cur.head.1
  by_cases z : v = 0#64
  · simpa [z,eq.mp z] using bv_reloc_off pc 452 4120 476 rfl
  · simpa [z,mt eq.mpr z] using bv_reloc_off pc 452 4104 460 rfl
theorem set_index (hc : CodeAt im pc code) (hp : s.pc = pc+460)
    (index : s.getReg .x26 = W st) (pos : 0 < st) (small : st < 2^32) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+160 ∧ t.getReg .x20 = W ((st-1)/2+1) ∧
      RegsPreserved [.x20] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+460) (flowCode.drop 7) := CodeAt.sub hc 115 3 (by decide)
  refine ⟨_,symRun_reloc pairIndex rfl c s hp trivial,bv_reloc_off pc 460 3796 160 rfl,
    ?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (s.getReg .x26+1#64) >>> 1 = _
  rw [index]
  apply BitVec.eq_of_toNat_eq
  simp [W,Nat.shiftRight_eq_div_pow]
  omega

theorem tip_run (hc : CodeAt im pc code) (hp : s.pc = pc)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (12+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+472 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have run := batch_tip (first hc) hp loc id hd rows ev rest
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro t a k calls fee ⟨cnt,pt,sp,id,desc,done,zt,mem⟩
  have link : CodeAt im (pc+436) ((flowCode.drop 1).take 1) := CodeAt.sub hc 109 1 (by decide)
  have last := symRun_reloc returnTip rfl link t pt trivial
  let v := returnTip.res.st.toState t (returnTip.res.pc.eval t + (pc+436-4096#64))
  have vpc : v.pc = pc+472 := bv_reloc_off pc 436 4132 472 rfl
  refine (Amt.steps (k1 := 1) (K := 0) last le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  have vr : RowFrame d3.top t v := ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨F,eq,len,slab,hi,size,il,room,data⟩ := done
  exact ⟨cnt,vpc,sp,id,vr.descriptors desc,⟨F,eq,len,slab.move (fun _ _ _ => rfl),hi,size,il,
    room,⟨data.ptr,data.high,fun j h => data.data j h,by simp⟩⟩,zt.move (fun _ _ _ => rfl),mem⟩

def drain (c : Ctx) (cap k x : Nat) (L R : PSt) :
    List PEnt → List (Nat × Nat) → OracleComp HashSpec (List PEnt)
  | es, [] => pure es
  | es, p::q => if cap ≤ es.length then pure es else do
      let e ← askP c k x L R p
      drain c cap k x L R (es++[e]) q

theorem moreP_drain (c : Ctx) (m cap k x : Nat) (L R : PSt) (X Y : List PEnt)
    (st fuel : Nat) (es : List PEnt) (q : List (Nat × Nat)) :
    moreP c m cap k x L R X Y (fuel+(cap-es.length)) es st q =
      (do let F ← drain c cap k x L R es q
          if cap ≤ F.length then pure F
          else moreP c m cap k x L R X Y (fuel+(cap-F.length)) F st []) := by
  induction q generalizing es with
  | nil =>
    rw [drain,pure_bind]
    by_cases h : cap ≤ es.length
    · rw [if_pos h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
      cases fuel <;> simp only [moreP,h,if_true]
    · rw [if_neg h]
  | cons p q ih =>
    rw [drain]
    by_cases h : cap ≤ es.length
    · rw [if_pos h,pure_bind,if_pos h,Nat.sub_eq_zero_of_le h,Nat.add_zero]
      cases fuel <;> simp only [moreP,h,if_true]
    · rw [if_neg h,bind_assoc,show fuel+(cap-es.length) = fuel+(cap-(es.length+1))+1 by omega,
        moreP,if_neg h]
      congr 1
      funext e
      simpa only [List.length_append,List.length_singleton] using ih (es++[e])

def clob : List Reg := .x20 :: modified

theorem update.rows (hi : i < 412) (lo : 0x700000 ≤ eb)
    (h : MemEqOutside (update i eb j n) s t) : RowFrame d3.top s t := by
  constructor
  · intro y hy o ho side
    change y < 824 at hy
    apply h
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro y yl yh
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem ChildAt.after {j : Nat} {a : PSt}
    (h : MemEqOutside (update i (d3.entry i) n cap) s t)
    (il : 2 ≤ i) (hi : i < 412) (ij : i < j) (jh : j < 824) (le : cap ≤ d3.capacity i)
    (a' : ChildAt s j a) : ChildAt t j a := by
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (valid.1 i il (by change i < 824; omega)).2.1
  have before : d3.entry i+24*d3.capacity i ≤ d3.entry j := WalkPlan.slab_before valid il ij jh
  have high := a'.high
  rw [Setup.top_bounds.1] at high
  obtain ⟨tip,data⟩ := a'.data
  refine ⟨?_,a'.high,tip,data.congr ?_⟩
  · unfold W
    rw [(update.rows hi lo h).row j jh 8 (by decide) (by decide)]
    exact a'.ptr
  · intro y yl yh
    rw [List.length_mapIdx] at yh
    apply h
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem turn (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st (p::q))
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st (p::q)) (lt : es.length < cap) :
    Amt im s (askP (htCtx 3 0 ys) k x L R p) 77 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+432 ∧ ixs e = p ∧ Context t i ∧ Cursor d3 t i st q ∧
      MoreI cap nl nr (es++[e]) st q ∧ Slab t i (d3.entry i) cap false (es++[e]) ∧
      fld 32 t (d3.entry i) es.length = 0 ∧ RegsPreserved clob s t ∧
      MemEqOutside (update i (d3.entry i) es.length (es.length+1)) s t := by
  have hi : i < 412 := rows.2.1
  have pos := (mi.rng p (List.mem_append_right _ (List.mem_cons_self ..))).1
  obtain ⟨v,run,pv,gv,mv⟩ := full hc hp ctx slab
  rw [if_pos lt] at pv
  obtain ⟨u,step,pu,head,gu,mu⟩ := queue hc pv hi (ctx.toHere.keep gv (by decide)) (cur.same mv)
  rw [if_neg (by simp)] at pu
  obtain ⟨w,back,pw,idx,gw,mw⟩ := set_index hc pu
    ((gu _ (by decide)).trans ((gv _ (by decide)).trans index)) (by omega) bound
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans ((mu _).trans (mv _))
  have g : RegsPreserved modified s u := gv.trans gu (by decide) (by decide)
  have f : RegsPreserved clob s w := g.trans gw (by decide) (by decide)
  have cw : Context w i :=
    ⟨ctx.toHere.keep f (by decide),(f _ (by decide)).trans ctx.buf,
     (f _ (by decide)).trans ctx.radix,(mem _).trans ctx.tree,
     (f _ (by decide)).trans (ctx.kind.trans (mem _).symm)⟩
  have frame : RowFrame d3.top s w := ⟨fun _ _ _ _ _ => mem _,fun _ _ _ => mem _⟩
  have child {j : Nat} {A : PSt} (a : ChildAt s j A) : ChildAt w j A := by
    obtain ⟨ptr,high,tip,z⟩ := a
    exact ⟨by rw [mem,ptr],high,tip,z.congr (fun _ _ _ => mem _)⟩
  have num : (w.getReg .x6).toNat = headAt w i := by
    rw [gw _ (by decide),head,headAt,headAt,mw,mu]
  have pay := pending_run (first hc) pw il cw (cur.same mem) num idx (child a) (child b)
    loc (frame.rows rows) (slab.move (fun _ _ _ => mem _)) ls rs small mi lt
  refine Amt.steps (k1 := 9) (K := 68) ((run.trans step).trans back) le_rfl le_rfl (pay.mono le_rfl ?_)
  rintro t e _ _ _ ⟨calls,pt,eq,ct,cq,next,atF,zt,gt,mt⟩
  exact ⟨calls,pt,eq,ct,cq,next,atF,zt,f.trans gt (by decide) (by decide),
    fun j hj => (mt j hj).trans (mem j)⟩

def Drained (pc : Word) (i cap nl nr st start : Nat) (s t : MachineState) (F : List PEnt)
    (cost calls : Nat) : Prop :=
  F.length = start+calls ∧ cost ≤ 77*calls+6 ∧ Context t i ∧
  Slab t i (d3.entry i) cap false F ∧ MoreI cap nl nr F st [] ∧
  (if cap ≤ F.length then t.pc = pc+472 else t.pc = pc+476 ∧ Cursor d3 t i st []) ∧
  clearFrom t (d3.entry i) start F.length ∧
  RegsPreserved clob s t ∧ MemEqOutside (update i (d3.entry i) start F.length) s t

theorem done (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (hi : i < 412) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (slab : Slab s i (d3.entry i) cap false es)
    (mi : MoreI cap nl nr es st q) (stop : cap ≤ es.length ∨ q = []) :
    Amt im s (pure es) (77*(cap-es.length)+6)
      (Drained pc i cap nl nr st es.length s) := by
  obtain ⟨v,run,pv,gv,mv⟩ := full hc hp ctx slab
  have empty : MoreI cap nl nr es st [] := by
    refine ⟨mi.len,?_,?_⟩
    · rw [List.append_nil]; exact (List.nodup_append.mp mi.nodup).1
    · rw [List.append_nil]
      exact fun p h => mi.rng p (List.mem_append_left _ h)
  by_cases lt : es.length < cap
  · rw [if_pos lt] at pv
    have eq := stop.resolve_left (by omega)
    subst q
    obtain ⟨t,step,pt,_,gt,mt⟩ := queue hc pv hi (ctx.toHere.keep gv (by decide)) (cur.same mv)
    rw [if_pos rfl] at pt
    have mem (j : Word) : t.getMem j = s.getMem j := (mt _).trans (mv _)
    have g : RegsPreserved modified s t := gv.trans gt (by decide) (by decide)
    refine (Amt.steps (k1 := 6) (K := 0) (run.trans step) le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,le_rfl,ctx.keep g (by decide) (mem _) (mem _),slab.move (fun _ _ _ => mem _),
      empty,by rw [if_neg (by omega)]; exact ⟨pt,cur.same mem⟩,
      fun _ _ _ => by omega,gv.trans gt (by decide) (by decide),fun j _ => mem j⟩
  · rw [if_neg lt] at pv
    refine (Amt.steps (k1 := 4) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ h => h)
    exact ⟨rfl,by decide,ctx.keep gv (by decide) (mv _) (mv _),slab.move (fun _ _ _ => mv _),
      empty,by rw [if_pos (by omega)]; exact pv,fun _ _ _ => by omega,fun r h => gv r
        (fun hr => h ((by decide : [Reg.x6,.x7] ⊆ clob) hr)),fun j _ => mv j⟩

theorem drain_run (hc : CodeAt im pc code) (hp : s.pc = pc+432)
    (il : 2 ≤ i) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (bound : st < 2^32)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (loc : Located 3 (.join m cap l r) i k x)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (mi : MoreI cap nl nr es st q) :
    Amt im s (drain (htCtx 3 0 ys) cap k x L R es q) (77*(cap-es.length)+6)
      (Drained pc i cap nl nr st es.length s) := by
  have hi : i < 412 := rows.2.1
  induction q generalizing s es with
  | nil => rw [drain]; exact done hc hp hi ctx cur slab mi (.inr rfl)
  | cons p q ih =>
    rw [drain]
    by_cases full : cap ≤ es.length
    · rw [if_pos full]; exact done hc hp hi ctx cur slab mi (.inl full)
    rw [if_neg full]
    have lt : es.length < cap := by omega
    refine Amt.bind (turn hc hp il ctx cur index bound a b loc rows slab ls rs small mi lt)
      (by omega) ?_
    rintro u e cost calls fee ⟨rfl,pu,_,cu,cq,next,au,zu,gu,mu⟩
    have le : es.length+1 ≤ d3.capacity i := by
      have z : d3.capacity i = cap := rows.2.2.1
      omega
    have tail := ih pu cu cq ((gu _ (by decide)).trans index)
      (a.after mu il hi (by omega) (by omega) le) (b.after mu il hi (by omega) (by omega) le)
      ((update.rows hi slab.lo mu).rows rows) au next
    refine tail.mono (by simp only [List.length_append,List.length_singleton]; omega) ?_
    rintro t F c h _ ⟨len,price,ct,atF,inv,exit,zt,gt,mt⟩
    simp only [List.length_append,List.length_singleton] at len zt mt
    have old : Eqr u t (d3.entry i) (d3.entry i+24*(es.length+1)) := by
      have := slab.lo
      have := slab.room
      intro j lo hi'
      apply mt
      rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at *; omega)]
      simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]
      omega
    refine ⟨by omega,by omega,ct,atF,inv,exit,clearFrom.cons zu zt old,gu.trans gt (by decide) (by decide),?_⟩
    intro j hj
    rw [mt,mu]
    all_goals
      simp only [update,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega

shrincs_block emptyTest := symRun {} [0xff5d7ee3#32] 0x1000#64 1

theorem at_end (link : CodeAt im (pc+476) [0xff5d7ee3#32]) (hp : s.pc = pc+476)
    (num : s.getReg .x26 = W st) (total : s.getReg .x21 = W n)
    (small : st < 2^32) (bound : n < 2^32) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = (if st < n then pc+480 else pc+472) ∧
      RegsPreserved [] s t ∧ ∀ j, t.getMem j = s.getMem j := by
  refine ⟨_,symRun_reloc emptyTest rfl link s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !(s.getReg .x26).ult (s.getReg .x21) then 4092#64 else 4100#64) +
    (pc+476-4096#64) = _
  have lt : (!(s.getReg .x26).ult (s.getReg .x21)) = true ↔ ¬ st < n := by
    unfold W at num total
    simp [num,total,BitVec.ult]; omega
  simp only [lt]
  by_cases e : st < n
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 476 4100#64 480 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 476 4092#64 472 rfl

structure Prefix (aux : MachineState → Nat → Prop) (i cap nl nr : Nat)
    (s : MachineState) (es : List PEnt) (st : Nat) : Prop where
  ctx : Context s i
  slab : Slab s i (d3.entry i) cap false es
  pairs : MoreI cap nl nr es st []
  num : s.getReg .x26 = W st
  total : s.getReg .x21 = W (nl+nr)
  keep : aux s st

def Stable (aux : MachineState → Nat → Prop) (i cap : Nat) : Prop :=
  ∀ {s t : MachineState} {j n st : Nat}, j ≤ n → n ≤ cap → aux s st →
    RegsPreserved clob s t → MemEqOutside (update i (d3.entry i) j n) s t → aux t st

def Advance (im : Image) (pc : Word) (aux : MachineState → Nat → Prop)
    (ys : List (List Node)) (i k x m cap : Nat) (l r : Tr) (L R : PSt) (nl nr : Nat) : Prop :=
  ∀ {s : MachineState} {es : List PEnt} {st : Nat}, s.pc = pc+480 →
    Prefix aux i cap nl nr s es st → Cursor d3 s i st [] →
    ChildAt s (2*i) L → ChildAt s (2*i+1) R → Rows d3.top s ys (.join m cap l r) i k x →
    es.length < cap → st < nl+nr →
    ∃ t steps cycles, Steps im s steps cycles t ∧ steps ≤ cycles ∧ cycles ≤ 160 ∧
      t.pc = pc+432 ∧ Context t i ∧ Slab t i (d3.entry i) cap false es ∧
      Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) ∧
      t.getReg .x26 = W (st+1) ∧ t.getReg .x21 = W (nl+nr) ∧ aux t (st+1) ∧
      ChildAt t (2*i) L ∧ ChildAt t (2*i+1) R ∧ Rows d3.top t ys (.join m cap l r) i k x

def StableWrites (aux : MachineState → Nat → Prop) (i cap start : Nat) : Prop :=
  ∀ {s t : MachineState} {j n st : Nat}, start ≤ j → j ≤ n → n ≤ cap → aux s st →
    countAt s (stateAddr i) = j → countAt t (stateAddr i) = n →
    clearFrom t (d3.entry i) j n →
    RegsPreserved clob s t → MemEqOutside (update i (d3.entry i) j n) s t → aux t st

theorem more_loop_writes (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (seed remaining : Nat) (len : st+remaining = nl+nr)
    (hp : s.pc = pc+432) (ctx : Context s i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr)) (keep : aux s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (seed+remaining+(cap-es.length)) es st q) (77*(cap-es.length)+167*remaining+7)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  induction remaining using Nat.strong_induction_on generalizing s st es q with
  | h remaining ih =>
    rw [moreP_drain]
    have hi : i < 412 := rows.2.1
    have d := drain_run hc hp il ctx cur index (by omega) a b loc rows slab ls rs small mi
    refine Amt.bind d (by omega) ?_
    rintro u F cost calls _ ⟨flen,price,cu,au,inv,exit,zu,gu,mu⟩
    have ku := stable lower (by omega : es.length ≤ F.length) au.len keep slab.count au.count zu gu mu
    have num := (gu _ (by decide : Reg.x26 ∉ clob)).trans index
    have sum := (gu _ (by decide : Reg.x21 ∉ clob)).trans total
    by_cases full : cap ≤ F.length
    · rw [if_pos full] at exit ⊢
      exact Amt.pure ⟨exit,flen,st,cu,au,inv,num,sum,ku⟩
    rw [if_neg full] at exit ⊢
    obtain ⟨v,run,pv,gv,mv⟩ := at_end link exit.1 num sum (by omega) (by omega)
    have mem : MemEqOutside (update i (d3.entry i) es.length F.length) s v :=
      fun j hj => (mv _).trans (mu j hj)
    have pref : Prefix aux i cap nl nr v F st :=
      ⟨cu.keep gv (by decide) (mv _) (mv _),au.move (fun _ _ _ => mv _),inv,
        (gv _ (by decide)).trans num,(gv _ (by decide)).trans sum,
        stable lower (by omega : es.length ≤ F.length) au.len keep slab.count
          (au.move (t := v) (fun _ _ _ => mv _)).count (zu.move (fun _ _ _ => mv _)) (gu.trans gv (by decide) (by decide)) mem⟩
    have sz := au.len
    rw [show seed+remaining+(cap-F.length) = seed+remaining+(cap-F.length-1)+1 by omega,
      moreP,if_neg full,List.length_take,List.length_take,min_eq_left ls,min_eq_left rs]
    by_cases h : st < nl+nr
    · rw [if_pos h] at pv ⊢
      have le : F.length ≤ d3.capacity i := by
        have z : d3.capacity i = cap := rows.2.2.1
        omega
      obtain ⟨w,n,c,step,nc,bill,pw,cw,aw,cq,num',sum',kw,lw,rw',rows'⟩ :=
        advance pv pref (exit.2.same mv) (a.after mem il hi (by omega) (by omega) le)
          (b.after mem il hi (by omega) (by omega) le) ((update.rows hi slab.lo mem).rows rows)
          (by omega) h
      have next : MoreI cap nl nr F (st+1) (newP m (L.es.take nl) (R.es.take nr) st) := by
        have a1 : (L.es.take nl).length = nl := by simp [ls]
        have b1 : (R.es.take nr).length = nr := by simp [rs]
        have z : MoreI cap (L.es.take nl).length (R.es.take nr).length F st [] := by rwa [a1,b1]
        simpa only [a1,b1] using z.read (b := m)
      have recRun := ih (remaining-1) (by omega) (by omega) (by omega) pw cw cq num' sum' kw lw rw' rows' aw next
      rw [show seed+remaining+(cap-F.length-1) = seed+(remaining-1)+(cap-F.length) by omega]
      refine Amt.mono (K := 161+(77*(cap-F.length)+167*(remaining-1)+7)) ?_
        (by omega) (fun _ _ _ _ _ z => z)
      refine Amt.steps (k1 := 161) (run.trans step) (by omega) (by omega) (recRun.mono le_rfl ?_)
      rintro t G _ _ _ ⟨pt,size,post⟩
      exact ⟨pt,by omega,post⟩
    · rw [if_neg h] at pv ⊢
      exact (Amt.steps (k1 := 1) (K := 0) run le_rfl le_rfl (Amt.pure
        (Q := fun t G _ count => t.pc = pc+472 ∧ G.length = es.length+(calls+count) ∧
          ∃ step, Prefix aux i cap nl nr t G step) ⟨pv,flen,st,pref⟩)).mono
        (by omega) (fun _ _ _ _ _ z => z)

theorem more_run_writes (hc : CodeAt im pc code) (link : CodeAt im (pc+476) [0xff5d7ee3#32])
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    {start : Nat} (stable : StableWrites aux i cap start) (lower : start ≤ es.length)
    (advance : Advance im pc aux ys i k x m cap l r L R nl nr)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (keep : ∀ t, RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t →
      MemEqOutside [(0x1008,0x1010)] s t → aux t st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (77*(cap-es.length)+167*(nl+nr-st)+15)
      fun t F _ calls => t.pc = pc+472 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix aux i cap nl nr t F step := by
  obtain ⟨v,run,pv,ctx,gv,mv⟩ := enter (first hc) hp slab.high id
  rw [if_pos (show s.getMem (W (stateAddr i+40)) = 0 from rows.2.2.2.2.2.1)] at pv
  have high (j : Nat) (lo : 0x40000 ≤ j) (hi : j < 2^64) :
      v.getMem (W j) = s.getMem (W j) := by
    apply mv
    unfold W; rw [bv_ofNat_toNat_of_lt hi]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have valid : d3.top.Valid := Setup.plan_valid 3 0
  have frame : RowFrame d3.top s v := by
    constructor
    · intro y hy o ho _
      change y < 824 at hy
      exact high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega)
    · intro z lo hi
      exact high z (by omega) (by omega)
  have cq := Cursor.frameHash (d := d3.top) cur valid (by omega) rows.2.1 high
  have child {j : Nat} {A : PSt} (jl : 2 ≤ j) (jh : j < 824) (h : ChildAt s j A) :
      ChildAt v j A := by
    obtain ⟨ptr,room,tip,data⟩ := h
    rw [Setup.top_bounds.1] at room
    have low : 0x700000 ≤ d3.entry j := (valid.1 j jl jh).2.1
    refine ⟨?_,by rw [Setup.top_bounds.1]; exact room,tip,data.congr ?_⟩
    · rw [high _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),ptr]
    · intro z l h
      rw [List.length_mapIdx] at h
      exact high z (by omega) (by omega)
  have hi : i < 412 := rows.2.1
  have loop := more_loop_writes hc link il loc ls rs small @stable lower @advance (es.length+st) (nl+nr-st)
    (by omega) pv ctx cq ((gv _ (by decide)).trans index) ((gv _ (by decide)).trans total)
    (keep _ gv mv) (child (by omega) (by omega) a) (child (by omega) (by omega) b)
    (frame.rows rows) (slab.move (fun j lo hi => high j lo (by unfold MEMORY_BYTES at hi; omega))) mi
  have := mi.len
  rw [show cap+nl+nr = es.length+st+(nl+nr-st)+(cap-es.length) by omega,
    show 77*(cap-es.length)+167*(nl+nr-st)+15 = 8+(77*(cap-es.length)+167*(nl+nr-st)+7) by omega]
  exact Amt.steps (k1 := 8) run le_rfl le_rfl loop

def chooseCode : List (BitVec 32) := [
  0x001d7893#32,0x001d5793#32,0x001d0d13#32,0x00000393#32,
  0x00018313#32,0x00088463#32,0x00020313#32,0x0a67fa63#32]
def loadNextCode : List (BitVec 32) := [
  0x00741313#32,0x01230333#32,0x00689393#32,0x00730333#32,0x00836803#32,
  0x00179313#32,0x00f30333#32,0x00331313#32,0x00680333#32,
  0x00033683#32,0x00833703#32,0x00178793#32]
def advanceCode := chooseCode ++ loadNextCode ++ readPublishCode ++
  [0xf05ff06f#32] ++ stateCode ++ [0xef5ff06f#32]

shrincs_block chooseBlock := symRun {} (chooseCode.take 6) 0x1000#64 6
shrincs_block otherBlock := symRun {} [0x00020313#32] 0x1000#64 1
shrincs_block pastBlock := symRun {} [0x0a67fa63#32] 0x1000#64 1

def nextRegs := [Reg.x6,.x7,.x15,.x17,.x26]

theorem choose (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+480)
    (num : s.getReg .x26 = W st) (ls : s.getReg .x3 = W nl) (rs : s.getReg .x4 = W nr)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (lt : st < nl+nr) :
    ∃ t n, n ≤ 8 ∧ Steps im s n n t ∧
      t.pc = (if st/2 < (if st%2 = 0 then nl else nr) then pc+512 else pc+688) ∧
      t.getReg .x17 = W (st%2) ∧ t.getReg .x15 = W (st/2) ∧ t.getReg .x26 = W (st+1) ∧
      t.getReg .x7 = 0 ∧ RegsPreserved nextRegs s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+480) (chooseCode.take 6) := by
    rw [← BitVec.add_zero (pc+480)]; exact CodeAt.sub hc 0 6 (by decide)
  have run := symRun_reloc chooseBlock rfl c s hp trivial
  let v := chooseBlock.res.st.toState s (chooseBlock.res.pc.eval s + (pc+480-4096#64))
  have gv : RegsPreserved nextRegs s v := SymState.regsPreserved rfl s _
  have par : (s.getReg .x26 &&& 1#64) = W (st%2) := by
    rw [num,show 1#64 = W (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_and,BitVec.toNat_ofNat]
    norm_num
    omega
  have index : v.getReg .x15 = W (st/2) := by
    change s.getReg .x26 >>> 1 = _
    apply BitVec.eq_of_toNat_eq
    simp [num,W,Nat.shiftRight_eq_div_pow]; omega
  have step : v.getReg .x26 = W (st+1) := by
    change s.getReg .x26 + 1#64 = _
    unfold W at num ⊢
    rw [num,bv_ofNat_add st 1]
  have z : W (st%2) = 0#64 ↔ st%2 = 0 := by
    rw [← BitVec.toNat_inj]; simp [W]; omega
  have pv : v.pc = if st%2 = 0 then pc+508 else pc+504 := by
    change (if (s.getReg .x26 &&& 1#64) == 0#64 then 4124#64 else 4120#64) +
      (pc+480-4096#64) = _
    by_cases h : st%2 = 0
    · simpa [par,z,h] using bv_reloc_off pc 480 4124 508 rfl
    · simpa [par,z,h] using bv_reloc_off pc 480 4120 504 rfl
  let len := if st%2 = 0 then nl else nr
  have pick : ∃ u k, k ≤ 7 ∧ Steps im s k k u ∧ u.pc = pc+508 ∧
      u.getReg .x6 = W len ∧ u.getReg .x17 = W (st%2) ∧ u.getReg .x15 = W (st/2) ∧
      u.getReg .x26 = W (st+1) ∧ u.getReg .x7 = 0 ∧ RegsPreserved nextRegs s u ∧
      ∀ p, u.getMem p = s.getMem p := by
    by_cases h : st%2 = 0
    · rw [if_pos h] at pv
      exact ⟨v,6,by decide,run,pv,by unfold len; rw [if_pos h]; exact ls,par,index,step,rfl,gv,fun _ => rfl⟩
    rw [if_neg h] at pv
    have link : CodeAt im (pc+504) [0x00020313#32] := by
      have a := CodeAt.sub hc 6 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    have r := symRun_reloc otherBlock rfl link v pv trivial
    have g := SymState.regsPreserved (st := otherBlock.res.st) (clob := [.x6]) rfl v
      (otherBlock.res.pc.eval v + (pc+504-4096#64))
    exact ⟨_,7,le_rfl,run.trans r,bv_reloc_off pc 504 4100 508 rfl,
      by unfold len; rw [if_neg h]; exact rs,par,index,step,rfl,gv.trans g (by decide) (by decide),fun _ => rfl⟩
  obtain ⟨u,k,hk,r,pu,size,side,ix,nxt,zero,g,mem⟩ := pick
  have link : CodeAt im (pc+508) [0x0a67fa63#32] := by
    have a := CodeAt.sub hc 7 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,k+1,by omega,r.trans (symRun_reloc pastBlock rfl link u pu trivial),?_,side,ix,nxt,zero,g.trans (SymState.regsPreserved (clob := []) rfl u _) (by decide) (by decide),fun z => mem z⟩
  rw [SymState.toState_pc]
  change (if !(u.getReg .x15).ult (u.getReg .x6) then 4276#64 else 4100#64) +
    (pc+508-4096#64) = (if st/2 < len then _ else _)
  have test : (!(u.getReg .x15).ult (u.getReg .x6)) = true ↔ ¬ st/2 < len := by
    have hl : len ≤ 65535 := by unfold len; split <;> omega
    simp [ix,size,W,BitVec.ult]; omega
  simp only [test]
  by_cases e : st/2 < len
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 508 4100#64 512 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 508 4276#64 688 rfl

shrincs_block nextBase := symRun {} (loadNextCode.take 4) 0x1000#64 4
shrincs_block nextRead := symRun {} [0x00836803#32] 0x1000#64 1
shrincs_block nextValue := symRun {} (loadNextCode.drop 5) 0x1000#64 7
shrincs_block backHit := symRun {} [0xf05ff06f#32] 0x1000#64 1
shrincs_block backSkip := symRun {} [0xef5ff06f#32] 0x1000#64 1

theorem value_next (hc : CodeAt im (pc+480) advanceCode) (pu : s.pc = pc+532)
    {v : Node} (base : s.getReg .x16 = W eb) (ix : s.getReg .x15 = W j)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 7 7 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x13,.x14,.x15] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have cp : CodeAt im (pc+532) (loadNextCode.drop 5) := by
    have a := CodeAt.sub hc 13 7 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have loc : s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) =
      W (eb+24*j) := by rw [base,ix]; unfold W; rw [t24,bv_ofNat_add]
  have hm : MEMORY_BYTES = 2^24 := rfl
  have load := symRun_reloc nextValue rfl cp s pu (by
    simp only [Result.obligs,nextValue.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,
      show (1#64).toNat % 64 = 1 by rfl,show (3#64).toNat % 64 = 3 by rfl,loc]
    simp only [W,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let t := nextValue.res.st.toState s (nextValue.res.pc.eval s + (pc+532-4096#64))
  have gt : RegsPreserved [.x6,.x13,.x14,.x15] s t := SymState.regsPreserved rfl s _
  refine ⟨t,load,bv_reloc_off pc 532 4124 560 rfl,base,?_,?_,?_,
    gt,fun _ => rfl⟩
  · change s.getReg .x15 + 1#64 = _
    rw [ix]; unfold W; rw [bv_ofNat_add j 1]
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3)) = _
    rw [loc]; exact val.1
  · change s.getMem (s.getReg .x16 + (((s.getReg .x15 <<< 1) + s.getReg .x15) <<< 3) + 8#64) = _
    rw [loc]; unfold W; rw [bv_ofNat_add _ 8]; exact val.2.1

theorem read_base (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+528)
    (hi : j < 824) (reg : s.getReg .x6 = W (stateAddr j))
    (ptr : (extractWord32 (s.getMem (W (stateAddr j+8))) 0).toNat = eb) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+528) [0x00836803#32] := by
    have a := CodeAt.sub hc 12 1 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  refine ⟨_,symRun_reloc nextRead rfl c s hp (by
    simp only [Result.obligs,nextRead.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg,W,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega),bv_reloc_off pc 528 4100 532 rfl,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (extractWord32 (s.getMem (s.getReg .x6 + 8#64)) 0).zeroExtend 64 = _
  rw [reg]; unfold W; rw [bv_ofNat_add (stateAddr j) 8,← ptr]
  apply BitVec.eq_of_toNat_eq
  simp [W]

theorem load_base (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+512)
    {side : Nat} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+532 ∧ t.getReg .x16 = W eb ∧
      RegsPreserved [.x6,.x7,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have c : CodeAt im (pc+512) (loadNextCode.take 4) := by
    have a := CodeAt.sub hc 8 4 (by decide)
    rw [BitVec.add_assoc] at a; exact a
  have addr : ((s.getReg .x8 <<< 7) + s.getReg .x18) + (s.getReg .x17 <<< 6) =
      W (stateAddr (2*i+side)) := by
    have high : W i <<< 7 = W (128*i) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    have low : W side <<< 6 = W (64*side) := by
      apply BitVec.eq_of_toNat_eq
      simp only [W,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq]; omega
    rw [id,tbl,par,high,low]
    unfold W
    rw [show (0x40000 : Word) = 0x40000#64 by rfl,bv_ofNat_add (128*i) 0x40000,bv_ofNat_add]
    congr 1; unfold stateAddr; omega
  have step := symRun_reloc nextBase rfl c s hp trivial
  let u := nextBase.res.st.toState s (nextBase.res.pc.eval s + (pc+512-4096#64))
  have g : RegsPreserved [.x6,.x7] s u := SymState.regsPreserved rfl s _
  have pu : u.pc = pc+528 := bv_reloc_off pc 512 4112 528 rfl
  have h : u.getReg .x6 = W (stateAddr (2*i+side)) := addr
  obtain ⟨t,r,pt,base,gt,mt⟩ := read_base hc pu (by omega : 2*i+side < 824) h (eb := eb) ptr
  exact ⟨t,step.trans r,pt,base,g.trans gt (by decide) (by decide),fun z => mt z⟩

theorem load_next (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+512)
    {side : Nat} {v : Node} (hi : i < 412) (hs : side < 2)
    (id : s.getReg .x8 = W i) (tbl : s.getReg .x18 = 0x40000)
    (par : s.getReg .x17 = W side) (idx : s.getReg .x15 = W j)
    (ptr : (extractWord32 (s.getMem (W (stateAddr (2*i+side)+8))) 0).toNat = eb)
    (ea : eb%8 = 0) (room : eb+24*(j+1) ≤ MEMORY_BYTES) (val : Val s (eb+24*j) v) :
    ∃ t, Steps im s 12 12 t ∧ t.pc = pc+560 ∧ t.getReg .x16 = W eb ∧
      t.getReg .x15 = W (j+1) ∧ t.getReg .x13 = nodeLo0 v ∧ t.getReg .x14 = nodeLo1 v ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x15,.x16] s t ∧ ∀ z, t.getMem z = s.getMem z := by
  obtain ⟨u,step,pu,base,g,mem⟩ := load_base hc hp hi hs id tbl par ptr
  have vu : Val u (eb+24*j) v := by unfold Val; rw [mem,mem]; exact val
  obtain ⟨t,r,pt,b,idx',lo,high,gt,mt⟩ := value_next hc pu base ((g _ (by decide)).trans idx) ea room vu
  exact ⟨t,step.trans r,pt,b,idx',lo,high,g.trans gt (by decide) (by decide),fun z => (mt z).trans (mem z)⟩

theorem back (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+684 ∨ s.pc = pc+700) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc+432 ∧ RegsPreserved [] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  rcases hp with h|h
  · have c : CodeAt im (pc+684) [0xf05ff06f#32] := by
      have a := CodeAt.sub hc 51 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    exact ⟨_,symRun_reloc backHit rfl c s h trivial,bv_reloc_off pc 684 3844 432 rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · have c : CodeAt im (pc+700) [0xef5ff06f#32] := by
      have a := CodeAt.sub hc 55 1 (by decide)
      rw [BitVec.add_assoc] at a; exact a
    exact ⟨_,symRun_reloc backSkip rfl c s h trivial,bv_reloc_off pc 700 3828 432 rfl,
      SymState.regsPreserved rfl s _,fun _ => rfl⟩

def leftN (st nl : Nat) := min ((st+1)/2) nl
def rightN (st nr : Nat) := min (st/2) nr

structure Front (i m : Nat) (L R : PSt) (nl nr : Nat) (s : MachineState) (st : Nat) : Prop where
  left : Queues s (d3.bucket i) m 0 (d3.entry (2*i)) L.es (leftN st nl)
  right : Queues s (d3.bucket i) m 1 (d3.entry (2*i+1)) R.es (rightN st nr)
  zl : clearFrom s (d3.entry (2*i)) (leftN st nl) nl
  zr : clearFrom s (d3.entry (2*i+1)) (rightN st nr) nr

theorem Front.move (f : Front i m L R nl nr s st)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (a : d3.entry (2*i)+24*nl ≤ d3.bucket 1) (b : d3.entry (2*i+1)+24*nr ≤ d3.bucket 1)
    (eq : ∀ p : Word, d3.entry (2*i) ≤ p.toNat → p.toNat < 0xdad2a0 →
      t.getMem p = s.getMem p) : Front i m L R nl nr t st := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have ⟨lo,up⟩ := Plan.bucket_room v (by omega) hi
  rw [md] at up
  have ab : d3.entry (2*i) ≤ d3.entry (2*i+1) :=
    (Nat.le_add_right ..).trans (WalkPlan.slab_before (d := d3.top) v (by omega : 2 ≤ 2*i)
      (by omega : 2*i < 2*i+1) (by change 2*i+1 < 824; omega))
  have move {side eb n : Nat} {xs : List PEnt} (le : d3.entry (2*i) ≤ eb) (hs : side < 2)
      (room : eb+24*n ≤ d3.bucket 1) (q : Queues s (d3.bucket i) m side eb xs n) :
      Queues t (d3.bucket i) m side eb xs n := by
    intro x hx
    have read (z : Nat) (hz : z ≤ 2) :
        t.getHalfword (W (Packed.slot (d3.bucket i) x side+z)) =
          s.getHalfword (W (Packed.slot (d3.bucket i) x side+z)) := by
      have al : d3.bucket i%8 = 0 := (v.2 i (by omega) hi).1
      rw [MachineState.getHalfword,MachineState.getHalfword,eq]
      all_goals unfold W Packed.slot; rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega)]; omega
    refine ⟨(congrArg BitVec.toNat (read 0 (by decide))).trans (q x hx).1,
      (congrArg BitVec.toNat (read 2 (by decide))).trans (q x hx).2.1,Chain.congr ?_ (q x hx).2.2⟩
    intro j hj
    have := List.mem_range.mp (List.mem_filter.mp hj).1
    unfold fld lw
    rw [eq] <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have clear {eb j n : Nat} (le : d3.entry (2*i) ≤ eb) (room : eb+24*n ≤ d3.bucket 1)
      (z : clearFrom s eb j n) : clearFrom t eb j n := by
    intro k h klt
    rw [← z k h klt]
    unfold fld lw
    rw [eq] <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  exact ⟨move le_rfl (by decide) (by unfold leftN; omega) f.left,
    move ab (by decide) (by unfold rightN; omega) f.right,clear le_rfl a f.zl,clear ab b f.zr⟩

def linksArea (i m nl nr : Nat) := [(stateAddr i+24,stateAddr i+40),
  (d3.entry (2*i),d3.entry (2*i)+24*nl),(d3.entry (2*i+1),d3.entry (2*i+1)+24*nr),
  (d3.bucket i,d3.bucket i+8*m)]

structure Edited (s t : MachineState) (i m : Nat) (L R : PSt) (nl nr : Nat) : Prop where
  mem : MemEqOutside (linksArea i m nl nr) s t
  count : countAt t (stateAddr i) = countAt s (stateAddr i)
  left : Payload s t (d3.entry (2*i)) L.es.length
  right : Payload s t (d3.entry (2*i+1)) R.es.length

theorem Edited.rows (e : Edited s t i m L R nl nr) (il : 2 ≤ i) (hi : i < 412) :
    RowFrame d3.top s t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have bd := (Plan.bucket_room v (by omega) hi).1
  rw [Setup.top_bounds.1] at bd
  constructor
  · intro j hj off ho side
    change j < 824 at hj
    apply e.mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro z zl zh
    apply e.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

theorem ChildAt.edit (a : ChildAt s j L) (jh : j < 824) (rows : RowFrame d3.top s t)
    (data : Payload s t (d3.entry j) L.es.length) : ChildAt t j L := by
  obtain ⟨tip,ents⟩ := a.data
  refine ⟨by unfold W; rw [rows.row j jh 8 (by decide) (by decide)]; exact a.ptr,a.high,tip,?_⟩
  intro k hk
  obtain ⟨u,v,w,_⟩ := data k (by simpa using hk)
  simp only [EntAt,Val,u,v,w]
  exact ents k hk

theorem published {p : Nat} (hi : i < 412) (il : 2 ≤ i)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (bd : d3.bucket 1 ≤ d3.bucket i) (slot : d3.bucket i ≤ p ∧ p+8 ≤ d3.bucket i+8*m)
    (he : st/2 < if st%2 = 0 then nl else nr)
    (f : Front i m L R nl nr s st)
    (mem : MemEqOutside [(stateAddr i+24,stateAddr i+40),
      (d3.entry (2*i+st%2),d3.entry (2*i+st%2)+24*(st/2)),(p,p+8)] s t)
    (cnt : countAt t (stateAddr i) = countAt s (stateAddr i))
    (data : Payload s t (d3.entry (2*i+st%2)) (st/2+1)) :
    Edited s t i m L R nl nr ∧ clearFrom t (d3.entry (2*i)) (leftN (st+1) nl) nl ∧
      clearFrom t (d3.entry (2*i+1)) (rightN (st+1) nr) nr := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have last := b.high
  have top := Setup.top_bounds.1
  have info : (st%2 = 0 ∧ st/2 < nl) ∨ (st%2 = 1 ∧ st/2 < nr) := by
    split at he <;> omega
  have write : MemEqOutside (linksArea i m nl nr) s t := by
    intro z hz
    apply mem
    simp only [linksArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz ⊢
    rcases info with h|h <;> simp only [h.1,Nat.add_zero] <;> omega
  have same (y : Nat) (yl : d3.entry (2*i) ≤ y) (yh : y < d3.bucket 1)
      (avoid : y < d3.entry (2*i+st%2) ∨ d3.entry (2*i+st%2)+24*(st/2) ≤ y) :
      t.getMem (W y) = s.getMem (W y) := by
    apply mem
    unfold W; rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have payload {eb n : Nat} (low : d3.entry (2*i) ≤ eb) (room : eb+24*n ≤ d3.bucket 1)
      (which : eb = d3.entry (2*i+st%2) ∨ eb+24*n ≤ d3.entry (2*i+st%2) ∨
        d3.entry (2*i+st%2)+24*(st/2) ≤ eb) : Payload s t eb n := by
    intro j hj
    by_cases active : eb = d3.entry (2*i+st%2) ∧ j < st/2
    · rw [active.1]; exact data j (by omega)
    unfold fld lw
    rw [same _ (by omega) (by omega) (by omega),same _ (by omega) (by omega) (by omega),
      same _ (by omega) (by omega) (by omega)]
    exact ⟨rfl,rfl,rfl,id⟩
  refine ⟨⟨write,cnt,payload le_rfl a.high ?_,payload (by omega) last ?_⟩,?_,?_⟩
  · rcases info with h|h <;> simp only [h.1,Nat.add_zero,eq_self,true_or]; omega
  · rcases info with h|h <;> simp only [h.1,Nat.add_zero,eq_self,true_or]; omega
  · intro j hj jlt
    unfold leftN at hj
    have old := f.zl j (by unfold leftN; omega) jlt
    unfold fld lw at old ⊢
    rw [same _ (by omega) (by omega) ?_,old]
    rcases info with h|h <;> simp only [h.1,Nat.add_zero] <;> omega
  · intro j hj jlt
    unfold rightN at hj
    have old := f.zr j (by unfold rightN; omega) jlt
    unfold fld lw at old ⊢
    rw [same _ (by omega) (by omega) ?_,old]
    rcases info with h|h <;> simp only [h.1,Nat.add_zero] <;> omega

theorem Front.choose (f : Front i m L R nl nr s st)
    (he : st/2 < if st%2 = 0 then nl else nr) :
    fld 32 s (d3.entry (2*i+st%2)) (st/2) = 0 ∧
    Queues s (d3.bucket i) m (st%2) (d3.entry (2*i+st%2))
      (if st%2 = 0 then L.es else R.es) (st/2) ∧
    Queues s (d3.bucket i) m (1-st%2) (d3.entry (2*i+(1-st%2)))
      (if st%2 = 0 then R.es else L.es)
      (if st%2 = 0 then min (st/2) nr else min (st/2+1) nl) := by
  rcases Nat.mod_two_eq_zero_or_one st with h|h
  · simp only [h,ite_true,Nat.add_zero,Nat.sub_zero] at he ⊢
    exact ⟨f.zl _ (by unfold leftN; omega) he,by rw [← show leftN st nl = st/2 by unfold leftN; omega]; exact f.left,f.right⟩
  · simp only [h,one_ne_zero,ite_false,Nat.sub_self,Nat.add_zero] at he ⊢
    exact ⟨f.zr _ (by unfold rightN; omega) he,by rw [← show rightN st nr = st/2 by unfold rightN; omega]; exact f.right,
      by rw [← show leftN st nl = min (st/2+1) nl by unfold leftN; omega]; exact f.left⟩

theorem Front.after_read (he : st/2 < if st%2 = 0 then nl else nr)
    (own : Queues t (d3.bucket i) m (st%2) (d3.entry (2*i+st%2))
      (if st%2 = 0 then L.es else R.es) (st/2+1))
    (opp : Queues t (d3.bucket i) m (1-st%2) (d3.entry (2*i+(1-st%2)))
      (if st%2 = 0 then R.es else L.es)
      (if st%2 = 0 then min (st/2) nr else min (st/2+1) nl))
    (zl : clearFrom t (d3.entry (2*i)) (leftN (st+1) nl) nl)
    (zr : clearFrom t (d3.entry (2*i+1)) (rightN (st+1) nr) nr) :
    Front i m L R nl nr t (st+1) := by
  refine ⟨?_,?_,zl,zr⟩
  · unfold leftN
    rcases Nat.mod_two_eq_zero_or_one st with h|h
    · simp [h] at own he
      rw [show min ((st+1+1)/2) nl = st/2+1 by omega]; exact own
    · simp [h] at opp
      rw [show (st+1+1)/2 = st/2+1 by omega]; exact opp
  · unfold rightN
    rcases Nat.mod_two_eq_zero_or_one st with h|h
    · simp [h] at opp
      rw [show (st+1)/2 = st/2 by omega]; exact opp
    · simp [h] at he own
      rw [show min ((st+1)/2) nr = st/2+1 by omega]; exact own

theorem node_at {tr : Tr} (wf : Wf tr L) (lt : j < L.es.length) :
    InMerkle (L.es.getD j default).v := by
  cases tr <;> cases L
  · exact wf.2 _ (getD_mem lt)
  · exact wf.elim
  · exact wf.elim
  · exact (wf.1 _ (getD_mem lt)).1

theorem next_input (il : 2 ≤ i) (hi : i < 412) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (he : st/2 < if st%2 = 0 then nl else nr) :
    let eb := d3.entry (2*i+st%2)
    let v := ((if st%2 = 0 then L.es else R.es).getD (st/2) default).v
    (extractWord32 (s.getMem (W (stateAddr (2*i+st%2)+8))) 0).toNat = eb ∧
      eb%8 = 0 ∧ eb+24*(st/2+1) ≤ MEMORY_BYTES ∧ Val s (eb+24*(st/2)) v ∧ InMerkle v := by
  rcases Nat.mod_two_eq_zero_or_one st with h|h
  · simp only [h,ite_true,Nat.add_zero] at he ⊢
    obtain ⟨al,_,room,val⟩ := a.read (by omega) (by omega) (he.trans_le ls)
    exact ⟨a.ptr,al,by omega,val,node_at wl (he.trans_le ls)⟩
  · simp only [h,one_ne_zero,ite_false] at he ⊢
    obtain ⟨al,_,room,val⟩ := b.read (by omega) (by omega) (he.trans_le rs)
    exact ⟨b.ptr,al,by omega,val,node_at wr (he.trans_le rs)⟩

def advanceRegs := [Reg.x6,.x7,.x13,.x14,.x15,.x16,.x17,.x26,.x28,.x29]

structure Next (pc : Word) (i m : Nat) (L R : PSt) (nl nr st : Nat)
    (s t : MachineState) : Prop where
  exit : t.pc = pc+432
  regs : RegsPreserved advanceRegs s t
  idx : t.getReg .x26 = W (st+1)
  edit : Edited s t i m L R nl nr
  front : Front i m L R nl nr t (st+1)
  cursor : Cursor d3 t i (st+1) (newP m (L.es.take nl) (R.es.take nr) st)

theorem read_next (hc : CodeAt im (pc+480) advanceCode) (hp : u.pc = pc+512)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (row : Packed.RowAt s (stateAddr i) m (d3.bucket i))
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (he : st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (idx : u.getReg .x15 = W (st/2))
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t n c, Steps im u n c t ∧ n ≤ c ∧ c ≤ 56 ∧ Next pc i m L R nl nr st s t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  obtain ⟨ba,hm,hu,_⟩ := v.2 i (by omega) hi
  change d3.bucket i%8 = 0 at ba
  change 0 < d3.modulus i at hm
  change d3.modulus i ≤ 2^20 at hu
  rw [md] at hm hu
  have ⟨bd,hiB⟩ := Plan.bucket_room v (by omega) hi
  rw [md] at hiB
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have hlo (side : Nat) (hs : side < 2) : 0x700000 ≤ d3.entry (2*i+side) :=
    (v.1 _ (by omega) (by change 2*i+side < 824; omega)).2.1
  obtain ⟨ptr,al,room,val,hv⟩ := next_input il hi a b wl wr ls rs he
  have ptr' := ptr
  rw [← mu] at ptr'
  have val' := val
  unfold Val at val'
  rw [← mu,← mu] at val'
  obtain ⟨w,load,pw,base,index,low,high,gw,mw⟩ := load_next hc hp hi (by omega : st%2 < 2)
    ((gu _ (by decide)).trans ctx.id) ((gu _ (by decide)).trans ctx.base) par idx ptr' al room val'
  have mem (z : Word) := (mw z).trans (mu z)
  have row' : Packed.RowAt w (stateAddr i) m (d3.bucket i) :=
    ⟨row.align,row.bound,by rw [mem,row.modulus],by rw [mem,row.buckets],by rw [mem,row.radix]⟩
  obtain ⟨zero,own,opp⟩ := f.choose he
  have zero' : fld 32 w (d3.entry (2*i+st%2)) (st/2) = 0 := by
    unfold fld lw at zero ⊢; rw [mem,zero]
  have bounds :
      d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.bucket i ∧
      d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.bucket i ∧
      (d3.entry (2*i+st%2)+24*(st/2+1) ≤ d3.entry (2*i+(1-st%2)) ∨
       d3.entry (2*i+(1-st%2))+24*(if st%2 = 0 then nr else nl) ≤ d3.entry (2*i+st%2)) := by
    have := b.high
    rcases Nat.mod_two_eq_zero_or_one st with h|h <;> simp [h] at he ⊢ <;> omega
  have link : CodeAt im (pc+560) readPublishCode := by
    have z := CodeAt.sub hc 20 31 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  have sm : st/2 < 65535 := by split at he <;> omega
  obtain ⟨z,k,hk,run,pz,gz,mz,q1,q2,side,count,data,chain⟩ :=
    read_publish_data link w pw _ m _ _ _ hm hu ba (by unfold MEMORY_BYTES; omega)
      al (hlo _ (by omega : st%2 < 2)) (hlo _ (by omega : 1-st%2 < 2)) row'
      ((gw _ (by decide)).trans ((gu _ (by decide)).trans ctx.row)) L.es R.es st nl nr ls rs he
      ((gw _ (by decide)).trans par) base index sm zero' bounds.1 bounds.2.1 bounds.2.2
      (own.same mem) (opp.same mem) (Or.inl hv) low high
  have cq : Cursor d3 z i (st+1) (newP m (L.es.take nl) (R.es.take nr) st) :=
    pending_cursor ⟨side.trans (by omega),chain⟩
  obtain ⟨t,jump,pt,gt,mt⟩ := back hc (Or.inl (by rw [pz,BitVec.add_assoc]; rfl))
  have patch := (payload_of_mem (s := s) (t := w) (fun _ _ _ => mem _)).trans data
  have patch' := patch.trans (payload_of_mem (t := t) (fun _ _ _ => mt _))
  have cnt : countAt t (stateAddr i) = countAt s (stateAddr i) := by
    unfold countAt; rw [mt,count,mem]
  let p := Packed.slot (d3.bucket i) (((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat % m) (st%2)
  have slot : d3.bucket i ≤ p-p%8 ∧ p-p%8+8 ≤ d3.bucket i+8*m := by
    have := Nat.mod_lt ((if st%2 = 0 then L.es else R.es).getD (st/2) default).v.toNat hm
    change d3.bucket i%8 = 0 at ba
    unfold p Packed.slot; omega
  have ⟨edit,zl,zr⟩ := published hi il a b sep ls rs bd slot he f
    (fun x hx => (mt x).trans ((mz x hx).trans (mem x))) cnt patch'
  have reg : RegsPreserved advanceRegs s z :=
    (gu.trans (c := advanceRegs) gw (by decide) (by decide)).trans gz (by decide) (by decide)
  refine ⟨t,_,_,(load.trans run).trans jump,by omega,by omega,
    pt,reg.trans gt (by decide) (by decide),?_,edit,
    Front.after_read he (q1.same mt) (q2.same mt) zl zr,cq.same mt⟩
  rw [gt _ (by decide),gz _ (by decide),gw _ (by decide),nxt]

theorem skip_next (hc : CodeAt im (pc+480) advanceCode) (hp : u.pc = pc+688)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (ctx : Context s i)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (f : Front i m L R nl nr s st)
    (he : ¬st/2 < if st%2 = 0 then nl else nr)
    (par : u.getReg .x17 = W (st%2)) (zero : u.getReg .x7 = 0)
    (nxt : u.getReg .x26 = W (st+1)) (gu : RegsPreserved nextRegs s u)
    (mu : ∀ z, u.getMem z = s.getMem z) :
    ∃ t, Steps im u 4 4 t ∧ Next pc i m L R nl nr st s t := by
  have link : CodeAt im (pc+688) stateCode := by
    have z := CodeAt.sub hc 52 3 (by decide)
    rw [BitVec.add_assoc] at z; exact z
  obtain ⟨v,run,pv,head,side,count,gv,mv⟩ :=
    state_run link u hp (stateAddr i) (st%2) (by unfold stateAddr; omega)
      (by unfold stateAddr; omega) (by omega) ((gu _ (by decide)).trans ctx.row) par
      (by rw [zero]; decide)
  obtain ⟨t,jump,pt,gt,mt⟩ := back hc (Or.inr (by rw [pv,BitVec.add_assoc]; rfl))
  have valid : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (valid.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (valid.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have same (z : Word) (hz : 0x700000 ≤ z.toNat) : t.getMem z = s.getMem z :=
    (mt z).trans ((mv z (by simp [stateAddr]; omega)).trans (mu z))
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) : Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    exact same _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have edit : Edited s t i m L R nl nr :=
    ⟨fun z hz => (mt z).trans ((mv z (by
        simp only [linksArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hz ⊢
        exact hz.1)).trans (mu z)),
     by unfold countAt; rw [mt,count,mu],pay lo a.high,pay lo' b.high⟩
  have ff := f.move il hi md (by have := a.high; omega) (by have := b.high; omega)
    (t := t) (fun z hz _ => same z (by omega))
  have lens : leftN (st+1) nl = leftN st nl ∧ rightN (st+1) nr = rightN st nr := by
    unfold leftN rightN; split at he <;> omega
  have next : Front i m L R nl nr t (st+1) := by
    exact ⟨lens.1.symm ▸ ff.left,lens.2.symm ▸ ff.right,lens.1.symm ▸ ff.zl,lens.2.symm ▸ ff.zr⟩
  have reg : RegsPreserved advanceRegs s t :=
    (gu.trans (c := advanceRegs) gv (by decide) (by decide)).trans gt (by decide) (by decide)
  refine ⟨t,run.trans jump,pt,reg,(gt _ (by decide)).trans ((gv _ (by decide)).trans nxt),edit,next,?_⟩
  rw [newP_skip he]
  exact pending_cursor ⟨by rw [mt,side],[],by rw [mt,head,zero]; rfl,trivial,rfl⟩

theorem next_run (hc : CodeAt im (pc+480) advanceCode) (hp : s.pc = pc+480)
    (il : 2 ≤ i) (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (ctx : Context s i) (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) (f : Front i m L R nl nr s st)
    (num : s.getReg .x26 = W st) (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (lt : st < nl+nr) :
    ∃ t n c, Steps im s n c t ∧ n ≤ c ∧ c ≤ 64 ∧ Next pc i m L R nl nr st s t := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨u,n,bill,run,pu,par,idx,nxt,zero,gu,mu⟩ := choose hc hp num left right small lt
  by_cases he : st/2 < if st%2 = 0 then nl else nr
  · rw [if_pos he] at pu
    obtain ⟨t,j,c,r,hj,hc',done⟩ :=
      read_next hc pu il hi md rows.2.2.2.2.1 ctx a b sep wl wr ls rs small f he par idx nxt gu mu
    exact ⟨t,_,_,run.trans r,by omega,by omega,done⟩
  · rw [if_neg he] at pu
    obtain ⟨t,r,done⟩ := skip_next hc pu il hi md ctx a b ls rs f he par zero nxt gu mu
    exact ⟨t,_,_,run.trans r,le_rfl,by omega,done⟩

variable {start : Nat}

def moreArea (i m cap start nl nr : Nat) :=
  (0x1000,0x1060) :: (d3.entry i+24*start,d3.entry i+24*cap) :: linksArea i m nl nr

def moreRegs : List Reg := [.x1,.x9,.x18,.x22,.x23,.x27] ++ clob ++ advanceRegs

structure Progress (orig : MachineState) (i m cap start : Nat) (L R : PSt)
    (nl nr : Nat) (s : MachineState) (st : Nat) : Prop where
  left : s.getReg .x3 = W nl
  right : s.getReg .x4 = W nr
  front : Front i m L R nl nr s st
  mem : MemEqOutside (moreArea i m cap start nl nr) orig s
  regs : RegsPreserved moreRegs orig s
  ldata : Payload orig s (d3.entry (2*i)) L.es.length
  rdata : Payload orig s (d3.entry (2*i+1)) R.es.length
  fresh : clearFrom s (d3.entry i) start (countAt s (stateAddr i))

theorem progress_start (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (cnt : countAt s (stateAddr i) = start)
    (g : RegsPreserved [.x9,.x18,.x22,.x23,.x27] s t)
    (mem : MemEqOutside [(0x1008,0x1010)] s t) :
    Progress s i m cap start L R nl nr t st := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have lo' : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have pay {eb n : Nat} (el : 0x700000 ≤ eb) (room : eb+24*n ≤ d3.bucket 1) :
      Payload s t eb n := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp; omega
  refine ⟨(g _ (by decide)).trans left,(g _ (by decide)).trans right,
    f.move il hi md (by have := a.high; omega) (by have := b.high; omega) ?_,?_,
    fun r hr => g r (fun h => hr ((by decide : [Reg.x9,.x18,.x22,.x23,.x27] ⊆ moreRegs) h)),
    pay lo a.high,pay lo' b.high,?_⟩
  · intro p pl _
    apply mem; simp; omega
  · intro p out
    have := out _ (List.mem_cons_self ..)
    apply mem; simp at this ⊢; omega
  · have eq : countAt t (stateAddr i) = start := by
      unfold countAt
      rw [mem]; exact cnt
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp [stateAddr]; omega
    rw [eq]
    exact fun _ _ _ => by omega

theorem progress_stable (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m)
    (size : d3.capacity i = cap) (a : ChildAt orig (2*i) L) (b : ChildAt orig (2*i+1) R)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) :
    StableWrites (Progress orig i m cap start L R nl nr) i cap start := by
  intro s t j n st lower jn nc keep old new fresh g mem
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have before (k : Nat) (ki : i < k) (kh : k < 824) :
      d3.entry i+24*cap ≤ d3.entry k := by
    rw [← size]; exact WalkPlan.slab_before (d := d3.top) v il ki kh
  have low := before (2*i) (by omega) (by omega)
  have pay {eb len : Nat} (el : d3.entry i+24*cap ≤ eb) (room : eb+24*len ≤ d3.bucket 1) :
      Payload s t eb len := by
    rw [Setup.top_bounds.1] at room
    apply payload_of_mem
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  refine ⟨(g _ (by decide)).trans keep.left,(g _ (by decide)).trans keep.right,
    keep.front.move il hi md (by have := a.high; omega) (by have := b.high; omega) ?_,?_,
    keep.regs.trans g (by decide) (by decide),keep.ldata.trans (pay low a.high),
    keep.rdata.trans (pay (before _ (by omega) (by omega)) b.high),?_⟩
  · intro p pl _
    apply mem
    simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  · intro p out
    refine (mem p ?_).trans (keep.mem p out)
    simp only [moreArea,linksArea,update,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · rw [new]
    have prev := keep.fresh
    rw [old] at prev
    have room := Plan.entry_room v il (by omega)
    rw [size,Setup.top_bounds.1] at room
    have saved : Eqr s t (d3.entry i) (d3.entry i+24*j) := by
      intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [update,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    intro y yl yh
    by_cases earlier : y < j
    · exact prev.move saved y yl earlier
    exact fresh y (by omega) yh

theorem advance (hc : CodeAt im (pc+480) advanceCode)
    (il : 2 ≤ i) (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R) (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length)
    (small : nl ≤ 65535 ∧ nr ≤ 65535) :
    Advance im pc (Progress orig i m cap start L R nl nr) ys i k x m cap l r L R nl nr := by
  intro s es st hp pref _ a b rows _ lt
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have keep := pref.keep
  obtain ⟨t,n,c,run,nc,bill,post⟩ := next_run hc hp il rows pref.ctx a b sep wl wr ls rs small
    keep.front pref.num keep.left keep.right lt
  have h := post.edit
  have frame := h.rows il hi
  have g := post.regs
  have valid : d3.Valid := Setup.plan_valid 3 0
  have bound (j : Nat) (ij : i < j) (jh : j < 824) :
      d3.entry i+24*cap ≤ d3.entry j := by
    rw [← size]; exact WalkPlan.slab_before (d := d3.top) valid il ij jh
  have low := bound (2*i) (by omega) (by omega)
  have low' := bound (2*i+1) (by omega) (by omega)
  have lo := pref.slab.lo
  have bd := (Plan.bucket_room valid (by omega) hi).1
  have room : d3.entry i+24*cap ≤ d3.bucket 1 := by
    rw [← size]; exact Plan.entry_room valid il (by omega)
  have tree : t.getMem 0x1008 = s.getMem 0x1008 := by
    apply h.mem
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  have ct : Context t i :=
    ⟨⟨(g _ (by decide)).trans pref.ctx.id,(g _ (by decide)).trans pref.ctx.row,
      (g _ (by decide)).trans pref.ctx.base⟩,(g _ (by decide)).trans pref.ctx.buf,
      (g _ (by decide)).trans pref.ctx.radix,tree.trans pref.ctx.tree,
      (g _ (by decide)).trans (pref.ctx.kind.trans (frame.row i (by change i < 824; omega)
        40 (by decide) (by decide)).symm)⟩
  have slab := pref.slab
  have ih : i < 824 := by omega
  have atF : Slab t i (d3.entry i) cap false es := by
    refine ⟨slab.high,slab.align,slab.lo,slab.room,slab.small,slab.len,h.count.trans slab.count,
      ?_,?_,slab.data.move ?_⟩
    · have eq := frame.row i ih 0 (by decide) (by decide)
      rw [Nat.add_zero] at eq
      rw [W,eq]; exact slab.limit
    · rw [W,frame.row i ih 8 (by decide) (by decide)]; exact slab.ptr
    · intro z zl zh
      have := slab.len
      rw [List.length_mapIdx] at zh
      apply h.mem
      rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
      simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  refine ⟨t,n,c,run,nc,by omega,post.exit,ct,atF,post.cursor,post.idx,(g _ (by decide)).trans pref.total,
    ⟨(g _ (by decide)).trans keep.left,(g _ (by decide)).trans keep.right,post.front,?_,
      keep.regs.trans g (by decide) (by decide),keep.ldata.trans h.left,keep.rdata.trans h.right,?_⟩,
    a.edit (by omega) frame h.left,b.edit (by omega) frame h.right,frame.rows rows⟩
  · intro z hz
    exact (h.mem z (fun p hp => hz p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))).trans
      (keep.mem z hz)
  · rw [h.count]
    apply keep.fresh.move
    rw [slab.count]
    intro z zl zh
    have := slab.len
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by have := slab.room; unfold MEMORY_BYTES at this; omega)]
    simp only [linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def completionCode := code ++ [0x0e80006f#32,0xff5d7ee3#32] ++ advanceCode

theorem completion_link (hc : CodeAt im pc completionCode) :
    CodeAt im pc code ∧ CodeAt im (pc+476) [0xff5d7ee3#32] ∧ CodeAt im (pc+480) advanceCode :=
  ⟨by rw [← BitVec.add_zero pc]; exact CodeAt.sub hc 0 118 (by decide),
   CodeAt.sub hc 119 1 (by decide),CodeAt.sub hc 120 56 (by decide)⟩

theorem completion_exit (hc : CodeAt im pc completionCode) (hp : s.pc = pc+472) :
    Steps im s 1 1 (s.setPC (pc+704)) := by
  have link : CodeAt im (pc+472) [0x0e80006f#32] := CodeAt.sub hc 118 1 (by decide)
  have read : ShrincsGolf.Riscv.fetch im s = some (.base (.JAL .x0 232#21)) :=
    (CodeAt.fetch_at link 0 _ rfl s (by simpa using hp)).trans rfl
  have go : ordinaryStep s (.base (.JAL .x0 232#21)) = some (s.setPC (pc+704)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp,BitVec.add_assoc]
    rfl
  exact Steps.step read go (Steps.refl _)

theorem complete_join (hc : CodeAt im pc completionCode)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (ls : nl ≤ L.es.length) (rs : nr ≤ R.es.length) (small : nl ≤ 65535 ∧ nr ≤ 65535)
    (sep : d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1))
    (wl : Wf l L) (wr : Wf r R)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (nl+nr))
    (left : s.getReg .x3 = W nl) (right : s.getReg .x4 = W nr)
    (f : Front i m L R nl nr s st)
    (a : ChildAt s (2*i) L) (b : ChildAt s (2*i+1) R)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap nl nr es st q)
    (le : st ≤ nl+nr) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x L R (L.es.take nl) (R.es.take nr)
      (cap+nl+nr) es st q) (77*(cap-es.length)+167*(nl+nr-st)+16)
      fun t F _ calls => t.pc = pc+704 ∧ F.length = es.length+calls ∧
        ∃ step, Prefix (Progress s i m cap es.length L R nl nr) i cap nl nr t F step := by
  have hi : i < 412 := rows.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  obtain ⟨body,link,ext⟩ := completion_link hc
  have run := more_run_writes body link il loc ls rs small (start := es.length)
    (aux := Progress s i m cap es.length L R nl nr)
    (progress_stable il hi md size a b ls rs) le_rfl (advance ext il sep wl wr ls rs small)
    hp id cur index total (fun _ => progress_start il hi md a b ls rs left right f slab.count) a b rows slab mi le
  rw [← bind_pure (moreP _ _ _ _ _ _ _ _ _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro t F c calls price ⟨pt,len,step,ct,atF,inv,num,sum,keep⟩
  have g : RegsPreserved moreRegs s (t.setPC (pc+704)) := fun j hj => keep.regs j hj
  refine (Amt.steps (k1 := 1) (K := 0) (completion_exit hc pt) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  refine ⟨rfl,len,step,?_,atF.move (fun _ _ _ => rfl),inv,num,sum,?_⟩
  · exact ⟨⟨ct.id,ct.row,ct.base⟩,ct.buf,ct.radix,ct.tree,ct.kind⟩
  · have front := keep.front
    exact ⟨keep.left,keep.right,⟨front.left.same (fun _ => rfl),front.right.same (fun _ => rfl),
      fun j h l => front.zl j h l,fun j h l => front.zr j h l⟩,fun z hz => keep.mem z hz,
      g,fun j h => keep.ldata j h,fun j h => keep.rdata j h,fun j lo hi => keep.fresh j lo hi⟩

theorem complete_tip (hc : CodeAt im pc completionCode) (hp : s.pc = pc)
    (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (13+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+704 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ CompletedTip i cap t a ∧
        clearFrom t (d3.entry i) es.length cap ∧
        MemEqOutside (changes i (d3.entry i) es.length cap) s t := by
  have run := tip_run (completion_link hc).1 hp loc id hd rows ev rest
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro t a c calls price ⟨len,pt,sp,idx,desc,done,zt,mem⟩
  refine (Amt.steps (k1 := 1) (K := 0) (completion_exit hc pt) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  have frame : RowFrame d3.top t (t.setPC (pc+704)) := ⟨fun _ _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨F,eq,size,slab,hi,limit,il,room,data⟩ := done
  exact ⟨len,rfl,sp,idx,frame.descriptors desc,⟨F,eq,size,slab.move (fun _ _ _ => rfl),hi,limit,il,
    room,⟨data.ptr,data.high,fun j h => data.data j h,by simp⟩⟩,zt.move (fun _ _ _ => rfl),fun p h => mem p h⟩

theorem slab_next (il : 2 ≤ i) (ih : i+1 < 824) :
    d3.entry (i+1) = d3.entry i + (if i < 412 then 48 else 24)*d3.capacity i := by
  have hc := (Setup.checked 3 (by decide)).1
  let g := Setup.seek i (Setup.bands 3)
  obtain ⟨hg,a,z,next⟩ := Setup.locate hc (by omega : 1 ≤ i) (by change i < 824; omega)
  change Setup.Good 3 g at hg
  change g.lo ≤ i at a
  change i < g.hi at z
  have eq := (hg.same (by decide) a z).1
  have inc : g.e 3 (i+1) = g.e 3 i + Setup.es 3 g.lo := by
    unfold Setup.Band.e
    rw [show i+1-g.lo = i-g.lo+1 by omega,Nat.succ_mul,Nat.add_assoc]
  obtain ⟨pos,_,_,⟨_,root,tip,_⟩,_⟩ := hg
  change 412 ≤ g.hi-1 → 412 ≤ g.lo at tip
  have nr : g.lo ≠ 1 := by omega
  change (Setup.seek (i+1) (Setup.bands 3)).e 3 (i+1) =
    g.e 3 i + (if i < 412 then 48 else 24)*Setup.cap 3 i
  rw [(next ih).1,inc,eq,Setup.es,if_neg nr]
  change _ + (if 412 ≤ g.lo then 24 else 48)*_ = _
  split_ifs <;> first | rfl | omega

theorem child_separation (il : 2 ≤ i) (hi : i < 412)
    (room : L.es.length ≤ (if 2*i < 412 then 2 else 1)*d3.capacity (2*i)) :
    d3.entry (2*i)+24*L.es.length ≤ d3.entry (2*i+1) := by
  rw [slab_next (by omega) (by omega)]
  split_ifs at room ⊢ <;> omega

theorem extend_queues {b side : Nat} {xs : List PEnt} (prefixList : es <+: xs)
    (q : Queues s b m side eb es es.length) : Queues s b m side eb xs es.length := by
  obtain ⟨tail,rfl⟩ := prefixList
  intro x hx
  have h : inResidue m (es++tail) (List.range es.length) x =
      inResidue m es (List.range es.length) x := by
    apply List.filter_congr
    intro j hj
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (List.mem_range.mp hj)]
  rw [h]; exact q x hx

theorem front_of_children {A B : PSt} (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (lpre : A.es <+: L.es) (rpre : B.es <+: R.es)
    (ll : A.es.length ≤ nl) (rl : B.es.length ≤ nr)
    (zl : clearFrom s (d3.entry (2*i)) A.es.length nl)
    (zr : clearFrom s (d3.entry (2*i+1)) B.es.length nr) :
    Front i m L R nl nr s st := by
  have a : leftN st nl = A.es.length := by unfold leftN; omega
  have b : rightN st nr = B.es.length := by unfold rightN; omega
  exact ⟨a.symm ▸ extend_queues lpre queues.1,b.symm ▸ extend_queues rpre queues.2,
    a.symm ▸ zl,b.symm ▸ zr⟩

theorem Progress.inputs (h : Progress orig i m cap start L R nl nr t st) (il : 2 ≤ i) (hi : i < 412) :
    RowFrame d3.top orig t := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have l1 : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have l2 : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  have bd := (Plan.bucket_room v (by omega) hi).1
  rw [Setup.top_bounds.1] at bd
  constructor
  · intro j hj off ho side
    change j < 824 at hj
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    omega
  · intro z zl zh
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    omega

theorem Progress.saved (h : Progress orig i m cap start L R nl nr t st) (il : 2 ≤ i) (hi : i < 412)
    (le : start ≤ d3.capacity i) :
    Eqr orig t (d3.entry i) (d3.entry i+24*start) := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have before (j : Nat) (ij : i < j) (jh : j < 824) :
      d3.entry i+24*d3.capacity i ≤ d3.entry j := WalkPlan.slab_before (d := d3.top) v il ij jh
  have l1 := before (2*i) (by omega) (by omega)
  have l2 := before (2*i+1) (by omega) (by omega)
  have bd := (Plan.bucket_room v (by omega) hi).1
  have room := Plan.entry_room v il (by omega)
  have := Setup.top_bounds.1
  intro z zl zh
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  omega

def useArea (d : FreshPlan) (n : Nat) :=
  [(0x1000,0x1008),(0x1010,0x1060),(d.P+24*d.F.length,d.P+24*n),(d.dst,d.destEnd)]

structure Growing (d : FreshPlan) (orig s : MachineState) (es : List PEnt) : Prop where
  prefixList : d.F <+: es
  len : es.length ≤ d.F.length+d.limit
  count : s.getReg .x20 = W es.length
  next : s.getReg .x21 = W (d.P+24*es.length)
  data : Marked s d.P (es.mapIdx (record false))
  regs : RegsPreserved FreshPlan.changed orig s
  mem : MemEqOutside (useArea d es.length) orig s

section Scan
variable {d : FreshPlan} {fresh entry ret : Word}
open FreshPlan

theorem Growing.frame {rs : List Reg} (h : Growing d orig s es)
    (sub : rs ⊆ changed) (keep : Reg.x20 ∉ rs ∧ Reg.x21 ∉ rs)
    (g : RegsPreserved rs s t) (m : MemEqOutside [(d.dst,d.destEnd)] s t)
    (hd : d.Valid) : Growing d orig t es := by
  have len := h.len
  have sep := hd.output.2.2
  have bound := hd.parent.2.2
  unfold stop at sep bound
  refine ⟨h.prefixList,len,(g _ keep.1).trans h.count,(g _ keep.2).trans h.next,
    h.data.move ?_,h.regs.trans g (fun _ x => x) sub,?_⟩
  · intro j lo hi
    rw [List.length_mapIdx] at hi
    apply m
    rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at bound; omega)]
    simp only [List.mem_singleton,forall_eq]
    omega
  · intro p out
    exact (m p (fun j hj => out j (by simp only [List.mem_singleton] at hj; simp [useArea,hj]))).trans
      (h.mem p out)

theorem Growing.read (h : Growing d orig s es)
    {b e : Nat} (free : d.free b e) (j : Nat) (lo : b ≤ j) (hi : j < e) :
    s.getMem (BitVec.ofNat 64 j) = orig.getMem (BitVec.ofNat 64 j) := by
  have len := h.len
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨_,_,_,_⟩ := free
  apply h.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [useArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  unfold stop at *
  omega

theorem Growing.source (h : Growing d orig s es) (hd : d.Valid)
    (a : d.Source orig fresh) : d.Source s fresh := by
  have ll := hd.left.2.2
  have rr := hd.right.2.2
  have head : d.free (stateAddr d.node+16) (stateAddr d.node+24) := by
    have := hd.hn
    have := hd.parent.2.1
    have := hd.output.1
    unfold free stateAddr
    have hm : MEMORY_BYTES = 2^24 := rfl
    omega
  refine ⟨⟨(h.regs _ (by decide)).trans a.here.id,(h.regs _ (by decide)).trans a.here.row,
    (h.regs _ (by decide)).trans a.here.base⟩,?_,(h.read head _ le_rfl (by omega)).trans a.hdr,
    (h.regs _ (by decide)).trans a.base,(h.regs _ (by decide)).trans a.mod,
    ⟨(h.read ll _ le_rfl (by omega)).trans a.vl.1,(h.read ll _ (by omega) (by omega)).trans a.vl.2.1,a.vl.2.2⟩,
    ?_,(h.regs _ (by decide)).trans a.table,by rw [h.regs _ (by decide),a.branch],?_⟩
  · rw [h.mem,a.tree]
    have := hd.parent.2.1
    have := hd.output.1
    simp only [useArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    change (4104 < 4096 ∨ 4104 ≤ 4104) ∧ (4104 < 4112 ∨ 4192 ≤ 4104) ∧
      (4104 < d.P+24*d.F.length ∨ _ ≤ 4104) ∧ (4104 < d.dst ∨ _ ≤ 4104)
    omega
  · intro y hy
    exact ⟨(h.read rr _ (by omega) (by omega)).trans (a.vr y hy).1,
      (h.read rr _ (by omega) (by omega)).trans (a.vr y hy).2.1,(a.vr y hy).2.2⟩
  · intro y hy
    exact (h.read hd.markTable _ (by omega) (by omega)).trans (a.words y hy)

theorem fresh_pair_counted
    (hc : CodeAt im fresh batchFreshCode) (ex : CodeAt im (fresh+0xfffffffffffff540#64) fExit) (even : ret &&& ~~~1#64 = ret)
    (hd : d.Valid) (src : d.Source orig fresh) (ends : List (List Node)) :
    ∀ (s : MachineState) (y q : Nat) (Y out : List Nat) (es : List PEnt),
      (∀ z ∈ Y, z < d.r.es.length) → out.length+q ≤ d.limit → es.length ≤ d.F.length+out.length →
      y < d.r.es.length → 0 < q → mark d.F d.x y = 0 → s.pc = fresh → s.getReg .x1 = ret →
      BatchUseAt entry d.dst d.R d.x q out (y::Y) s → Growing d orig s es →
      Amt im s (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F [(d.x,y)] es out) 58 fun t z _ calls =>
        calls ≤ 1 ∧ t.pc = ret ∧ Growing d orig t z.1 ∧ BatchUseAt entry d.dst d.R d.x q out (y::Y) t ∧
          ∃ j, z.2 = out++[j] ∧ t.getReg .x6 = W j := by
  intro s y q Y out es valid within' len hy nz zero hp retAddr cur h
  have hm : MEMORY_BYTES = 2^24 := rfl
  have a := h.source hd src
  have parent := hd.parent
  have endP := parent.2.2
  have endR := hd.right.2.2.2.1
  have side := hd.right.2.2.2.2.1
  have bound := hd.output
  have start := parent.2.1
  have limit := hd.hy
  unfold FreshPlan.stop at endP side
  have enough : es.length+1 ≤ d.F.length+d.limit := by omega
  have pc' : fresh-220+220 = fresh := by simp
  have blocks := fresh_blocks (pc := fresh-220) (im := im) (by rw [pc']; exact hc) (by rw [pc']; exact ex)
  have z := fresh_run (ends := ends) blocks s (hp.trans pc'.symm) hd.hn hd.ne a.here a.tree hd.ht
    a.hdr a.base cur.slab cur.left cur.right h.next a.mod hd.left.1 hd.left.2.1 hd.left.2.2.2.1
    hd.right.1 hd.right.2.1 (by omega) parent.1 (by omega) a.vl (a.vr y hy) hd.hx (by omega)
  rw [useP_cons,if_pos zero]
  refine Amt.bind z le_rfl ?_
  rintro t e cost calls _ ⟨one,pt,g,m,ent,high,t6,t20,t21⟩
  have read (j : Nat) (lo : 0x1060 ≤ j) (hi : j < MEMORY_BYTES)
      (sep : j < d.P+24*es.length ∨ d.P+24*(es.length+1) ≤ j) :
      t.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) := by
    apply m
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [freshRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have pay : Payload s t d.P es.length := by
    intro i hi
    have eq := read (d.P+24*i+16) (by omega) (by omega) (by omega)
    exact ⟨read _ (by omega) (by omega) (by omega),read _ (by omega) (by omega) (by omega),
      by unfold lw; rw [eq],by unfold fld lw; rw [eq]; exact id⟩
  simp only [useP]
  have pre := h.prefixList
  have lower := pre.length_le
  refine Amt.pure ⟨by omega,by rw [pt,retAddr,even],⟨pre.trans (List.prefix_append _ _),
    by simpa using enough,?_,?_,h.data.extend pay ent high,
    h.regs.trans g (fun _ x => x) (by decide),?_⟩,⟨?_,(g _ (by decide)).trans cur.left,
    (g _ (by decide)).trans cur.right,(g _ (by decide)).trans cur.slab,
    (g _ (by decide)).trans cur.count,(g _ (by decide)).trans cur.cursor,?_,?_⟩,
    es.length,rfl,t6.trans h.count⟩
  · rw [t20,h.count,W,List.length_append,← bv_ofNat_add]; rfl
  · simp only [t21,h.next,W,List.length_append,List.length_singleton]
    rw [show d.P+24*(es.length+1) = d.P+24*es.length+24 by omega,← bv_ofNat_add (d.P+24*es.length) 24]; rfl
  · intro j hj
    rw [m,h.mem]
    all_goals
      simp only [useArea,freshRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true,List.length_append,List.length_singleton] at hj ⊢
      omega
  · rw [g _ (by decide),cur.target]
  · have := hd.right.2.1
    exact Chain.frameZ (n := d.r.es.length) (fun j hj => read _ (by omega) (by omega) (by omega))
      _ (List.forall_mem_cons.mpr ⟨hy,valid⟩) cur.chain
  · intro i hi
    unfold FreshPlan.destEnd FreshPlan.stop at bound
    exact (read _ (by omega) (by omega) (by omega)).trans (cur.array i hi)

theorem reuse_pair_counted (markCode : CodeAt im entry batchUseMarkCode)
    (hc : CodeAt im fresh batchFreshCode) (ex : CodeAt im (fresh+0xfffffffffffff540#64) fExit) (even : ret &&& ~~~1#64 = ret)
    (hd : d.Valid) (src : d.Source orig fresh) (ends : List (List Node)) (ma : d.marks%8 = 0) :
    BatchUsePairWithin true im entry ret d.dst d.R d.x d.limit d.F.length 65
      (htCtx 3 0 ends) d.k d.i d.l d.r d.F (Growing d orig) := by
  have bound := hd.parent.2.2
  unfold stop MEMORY_BYTES at bound
  intro s y q Y out es valid room len hy nz hp ra cur h
  refine batchUseMarkWith true markCode (K := 58) (fresh := fresh) _ _ _ _ _ _ (Growing d orig)
    ?_ ?_ ma hd.markTable.2.1 (by omega) even s y q Y out es hy hp ra cur h
    (fun t => fresh_pair_counted hc ex even hd src ends t y q Y out es valid room len hy nz)
  · exact fun _ _ _ g m h => h.frame (by decide) (by decide) g (fun p _ => m p) hd
  · intro s es h
    have a := h.source hd src
    exact ⟨a.table,a.branch,a.words⟩

theorem use_size (c : Ctx) (k x : Nat) (l r : PSt) (F : List PEnt)
    (ps : List (Nat × Nat)) (es : List PEnt) (out : List Nat)
    (size : es.length ≤ F.length+out.length) :
    PathInv (fun z : List PEnt × List Nat => z.1.length ≤ F.length+z.2.length)
      (useP c k x l r F ps es out) := by
  induction ps generalizing es out with
  | nil => exact size
  | cons p ps ih =>
    rw [useP]
    split
    · exact ih _ _ (by simp; omega)
    · exact PathInv.bind (Top.path_triv _) fun v _ => ih _ _ (by simp; omega)

theorem scan_run_counted (hc : CodeAt im pc batchLookupUseCode)
    (markCode : CodeAt im entry batchUseMarkCode) (joinCode : CodeAt im fresh batchFreshCode)
    (ex : CodeAt im (fresh+0xfffffffffffff540#64) fExit)
    (even : (pc+68) &&& ~~~1#64 = pc+68)
    (hd : d.Valid) (src : d.Source s fresh)
    (ends : List (List Node)) (ma : d.marks%8 = 0) (da : d.dst%8 = 0)
    {m b : Nat} (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < d.r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (hp : s.pc = pc)
    (room : out.length+q ≤ d.limit) (size : es.length ≤ d.F.length+out.length)
    (row : Packed.RowAt s (stateAddr d.node) m b)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m d.R d.r R)
    (hv : InMerkle (d.l.at' d.x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (d.l.at' d.x))
    (hi : s.getReg .x14 = nodeLo1 (d.l.at' d.x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (d.dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 d.R) (left : s.getReg .x12 = BitVec.ofNat 64 (d.x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s d.dst out) (parent : Growing d s s es) :
    let Y := inResidue m d.r.es R ((d.l.at' d.x).toNat % m)
    Amt im s
      (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F ((Y.take q).map fun y => (d.x,y)) es out)
      (27+(78*min q Y.length+2)) fun t z _ calls => calls ≤ min q Y.length ∧
        t.pc = pc+108 ∧ z.1.length ≤ d.F.length+z.2.length ∧ Growing d s t z.1 ∧
          z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry d.dst d.R d.x (q-min q Y.length) z.2 (Y.drop q) t := by
  have bound := hd.output.2.1
  have sep := hd.right.2.2.2.2.2
  unfold FreshPlan.destEnd at bound sep
  have run := batchLookupUseWithin true hc
    _ _ _ _ _ _ _ (reuse_pair_counted markCode joinCode ex even hd src ends ma)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g mem hd)
    (fun _ _ _ g mem h => h.frame (by decide) (by decide) g (fun p _ => mem p) hd)
    hm hu ba be da hd.right.1 hd.right.2.2.2.1 R valid q out es s hp (by omega) room size
    (by omega) row src.here.row side buckets hv lo hi dstReg slab left quota target array parent
  exact (Wk.Amt.inv run (use_size _ _ _ _ _ _ _ _ _ size)).mono le_rfl
    fun _ _ _ _ _ ⟨⟨paid,pt,res⟩,le⟩ => ⟨paid,pt,le,res⟩

theorem scan_run (hc : CodeAt im pc batchLookupUseCode)
    (markCode : CodeAt im entry batchUseMarkCode) (joinCode : CodeAt im fresh batchFreshCode)
    (ex : CodeAt im (fresh+0xfffffffffffff540#64) fExit)
    (even : (pc+68) &&& ~~~1#64 = pc+68)
    (hd : d.Valid) (src : d.Source s fresh)
    (ends : List (List Node)) (ma : d.marks%8 = 0) (da : d.dst%8 = 0)
    {m b : Nat} (hm : 0 < m) (hu : m ≤ 2^20) (ba : b%8 = 0) (be : b+8*m ≤ MEMORY_BYTES)
    (R : List Nat) (valid : ∀ y ∈ R, y < d.r.es.length)
    (q : Nat) (out : List Nat) (es : List PEnt) (hp : s.pc = pc)
    (room : out.length+q ≤ d.limit) (size : es.length ≤ d.F.length+out.length)
    (row : Packed.RowAt s (stateAddr d.node) m b)
    (side : s.getReg .x17 = 0) (buckets : BatchBuckets s b m d.R d.r R)
    (hv : InMerkle (d.l.at' d.x) ∨ m = 1) (lo : s.getReg .x13 = nodeLo0 (d.l.at' d.x))
    (hi : s.getReg .x14 = nodeLo1 (d.l.at' d.x))
    (dstReg : s.getReg .x22 = BitVec.ofNat 64 (d.dst+8*out.length))
    (slab : s.getReg .x19 = BitVec.ofNat 64 d.R) (left : s.getReg .x12 = BitVec.ofNat 64 (d.x+1))
    (quota : s.getReg .x26 = BitVec.ofNat 64 q) (target : s.getReg .x31 &&& ~~~1#64 = entry)
    (array : Arr s d.dst out) (parent : Growing d s s es) :
    let Y := inResidue m d.r.es R ((d.l.at' d.x).toNat % m)
    Amt im s
      (useP (htCtx 3 0 ends) d.k d.i d.l d.r d.F ((Y.take q).map fun y => (d.x,y)) es out)
      (27+(78*min q Y.length+2)) fun t z _ _ =>
        t.pc = pc+108 ∧ z.1.length ≤ d.F.length+z.2.length ∧ Growing d s t z.1 ∧
          z.2.length = out.length+min q Y.length ∧
          BatchUseAt entry d.dst d.R d.x (q-min q Y.length) z.2 (Y.drop q) t := by
  exact (scan_run_counted hc markCode joinCode ex even hd src ends ma da hm hu ba be R valid q out es hp
    room size row side buckets hv lo hi dstReg slab left quota target array parent).mono le_rfl
      (fun _ _ _ _ _ p => p.2)

end Scan

def candidates (eb : Nat) := 0xa30000 + 8*(eb/16)

theorem candidates_before {b : Nat} (h : eb+24*n ≤ b) :
    candidates eb+8*n ≤ candidates b := by unfold candidates; omega

theorem candidates_space (lo : 0x700000 ≤ eb) (hi : eb+24*n ≤ 0x98ec00) :
    candidates eb%8 = 0 ∧ 0xdb0000 ≤ candidates eb ∧ candidates eb+8*n ≤ 0xf00000 := by
  unfold candidates
  omega

/-- Yukon R-d: the 72 words after the signer's order subroutine (not run: the subroutine calls the
selector's `CODE_sort` at 0x3500, `sortSiteS`). -/
-- Yukon R-b1 (idea: RKursatV, submission 0ba8e4cd): the 10 pad words hold the books generator's piece `Lz.bP` (P, Hd and the head value; not run from here).
-- Yukon R-d header part (idea: iwantaname21, submission b2b61243; extended by Yukon): the signer's header block and 10 pad words after the order
def orderTail : List (BitVec 32) := List.replicate 62 0x00000013#32 ++
  [0x001f1693#32, 0x00d636b3#32, 0x0016c693#32, 0x00df1f33#32, 0x01c69693#32, 0x40df8fb3#32, 0x41e606b3#32, 0x01069693#32, 0x01f686b3#32, 0x6a80106f#32]

/-- Yukon R-d (idea: iwantaname21, submission b2b61243): the sorter reached by the signer's `jal x1,-2080`
at `p+52`. -/
def sortSiteS (p : Word) : Word := p + 52 + signExtend21 (2095084#21)

def orderCode : List (BitVec 32) := [
  0x0084ea83#32,0x0184ec83#32,0x0204bb03#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x00f00537#32,0x00f295b7#32,0x000a8693#32,0x00000893#32,0x00f52a37#32,0x00000c13#32,
  0xfecff0ef#32] ++ batchUsableCode ++ [0x000d8067#32] ++ orderTail

shrincs_block orderLoad := symRun {} (orderCode.take 3) 0x1000#64 3
shrincs_block orderSetup := symRun {} ((orderCode.drop 3).take 10) 0x1000#64 10

theorem order_load (hc : CodeAt im pc orderCode) (hp : s.pc = pc)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i))
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb)
    (cnt : countAt s (stateAddr i) = n)
    (last : s.getMem (W (stateAddr i+32)) = W (candidates eb+8*j)) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc+12 ∧ RegsPreserved [.x21,.x22,.x25] s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x21 = W eb ∧
      t.getReg .x25 = W n ∧ t.getReg .x22 = W (candidates eb+8*j) := by
  have link : CodeAt im pc (orderCode.take 3) := by
    simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc orderLoad rfl link s hp (by
    simp only [Result.obligs,orderLoad.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  refine ⟨_,run,bv_reloc_pc0 pc 12,SymState.regsPreserved rfl s _,fun _ => rfl,?_,?_,?_⟩
  all_goals
    simp only [SymState.toState_getReg,orderLoad.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8,bv_ofNat_add (stateAddr i) 24,bv_ofNat_add (stateAddr i) 32]
  · rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
  · rw [← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord]
  · exact last

def orderClob := [Reg.x1,.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24]

theorem candidate_index (addr : Word) (ptr : addr = W eb) (hi : eb < MEMORY_BYTES) :
    0xa30000#64 + ((addr >>> 4) <<< 3) = W (candidates eb) := by
  rw [ptr]
  apply BitVec.eq_of_toNat_eq
  unfold MEMORY_BYTES at hi
  simp [W,candidates,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem order_index (s : MachineState) (x : Word) :
    (orderSetup.res.st.toState s x).getReg .x23 =
      0xa30000#64 + ((s.getReg .x21 >>> 4) <<< 3) := by
  simp only [SymState.toState_getReg,orderSetup.res,RegFile.get,E.eval,BinOp.eval]

  exact BitVec.add_comm _ _

theorem order_setup (hc : CodeAt im pc orderCode) (hp : s.pc = pc+12)
    (ptr : s.getReg .x21 = W eb) (hi : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = sortSiteS pc ∧ RegsPreserved orderClob s t ∧
      (∀ p, t.getMem p = s.getMem p) ∧ t.getReg .x1 &&& ~~~1#64 = pc+56 ∧
      t.getReg .x10 = 0xf00000 ∧ t.getReg .x11 = 0xf29000 ∧
      t.getReg .x13 = W eb ∧ t.getReg .x17 = 0 ∧ t.getReg .x20 = 0xf52000 ∧
      t.getReg .x23 = W (candidates eb) ∧ t.getReg .x24 = 0 := by
  have step := symRun_reloc orderSetup rfl (CodeAt.sub hc 3 10 (by decide)) s hp trivial
  let v := orderSetup.res.st.toState s (orderSetup.res.pc.eval s + ((pc+12)-4096#64))
  have pv : v.pc = pc+52 := bv_reloc_off pc 12 4136 52 rfl
  have go := Steps.of_jal_ra (off := 2095084) ((CodeAt.fetch_at hc 13 0xfecff0ef#32 rfl v pv).trans rfl)
  refine ⟨_,step.trans go,?_,?_,fun _ => rfl,?_,rfl,rfl,ptr,rfl,rfl,?_,rfl⟩
  · change v.pc + signExtend21 2095084 = _
    rw [pv]; rfl
  · have g : RegsPreserved [.x6,.x10,.x11,.x13,.x17,.x20,.x23,.x24] s v :=
      SymState.regsPreserved rfl s _
    intro r hr
    exact (jal_getReg_ne v _ _ (by intro eq; subst r; simp [orderClob] at hr)).trans
      (g _ (fun h => hr (List.mem_cons_of_mem _ h)))
  · change (v.pc+4#64) &&& ~~~1#64 = _
    rw [pv,BitVec.add_assoc]
    apply bv_and_not_one_of_even
    have := hc.2.1
    rw [BitVec.toNat_add,show (52+4#64).toNat = 56 from rfl]; omega
  · change v.getReg .x23 = _
    exact (order_index s _).trans (candidate_index _ ptr hi)

theorem order_return (hc : CodeAt im pc orderCode) (hp : s.pc = pc+56+60) :
    Steps im s 1 1 (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
  have hf : fetch im s = some (.base (.JALR .x0 .x27 0)) :=
    (CodeAt.fetch_at hc 29 0x000d8067#32 rfl s (by rw [hp,BitVec.add_assoc]; rfl)).trans rfl
  have hs : ordinaryStep s (.base (.JALR .x0 .x27 0)) =
      some (s.setPC (s.getReg .x27 &&& ~~~1#64)) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,signExtend12]
  exact Steps.step hf hs (Steps.refl _)

structure Waiting (s : MachineState) (i cap : Nat) (tip : Bool) (es : List PEnt)
    (U : List Nat) : Prop where
  ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i
  count : countAt s (stateAddr i) = es.length
  data : Marked s (d3.entry i) (es.mapIdx (record tip))
  space : d3.entry i+24*es.length ≤ d3.bucket 1
  room : es.length ≤ 2*cap
  list : ∃ J : List Nat, J.Nodup ∧ (∀ j ∈ J, j < es.length) ∧ J.length ≤ cap ∧
    U = loneP es J ∧ Arr s (candidates (d3.entry i)) J ∧
    s.getMem (W (stateAddr i+32)) = W (candidates (d3.entry i)+8*J.length)

theorem Waiting.payload {U : List Nat} {tip : Bool} (h : Waiting s i cap tip es U)
    (rows : Eqr s t (stateAddr i) (stateAddr i+40))
    (p : Payload s t (d3.entry i) es.length) (c : Eqr s t 0xdb0000 0xf00000)
    (il : 2 ≤ i) (hi : i < 824) : Waiting t i cap tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  obtain ⟨J,nd,ok,le,eq,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  have room := h.space
  rw [Setup.top_bounds.1] at room
  have a := candidates_space (n := J.length) lo (by omega)
  refine ⟨?_,?_,h.data.payload (by simpa using p),h.space,h.room,J,nd,ok,le,eq,?_,?_⟩
  · rw [W,rows _ (by omega) (by omega)]; exact h.ptr
  · unfold countAt; rw [rows _ (by omega) (by omega)]; exact h.count
  · intro j hj
    exact (c _ (by omega) (by omega)).trans (src j hj)
  · rw [W,rows _ (by omega) (by omega)]; exact last

def orderWrites (i n : Nat) := [(d3.entry i,d3.entry i+24*n),(0xf00000,0xf58000)]
def orderRegs := [Reg.x1,.x20,.x21,.x22,.x23,.x24,.x25] ++ leafClob

structure Ordered (s : MachineState) (i : Nat) (tip : Bool) (es : List PEnt)
    (U : List Nat) : Prop where
  data : EntsAt s (d3.entry i) (es.mapIdx (record tip))
  upper : ∀ j ∈ U, fld 48 s (d3.entry i) j = 0
  chain : Chain 32 s (d3.entry i) U
  distinct : U.Nodup
  valid : ∀ j ∈ U, j < es.length
  head : s.getReg .x24 = W (hd1 U)
  last : s.getReg .x20 = W (0xf52000+2*U.length)
  indices : ∀ j < U.length, (s.getHalfword (W (0xf52000+2*j))).toNat = U.reverse.getD j 0+1

theorem order_run (hc : CodeAt im pc orderCode) (sa : CodeAt im (sortSiteS pc) CODE_sort) (hp : s.pc = pc)
    {U : List Nat} {tip : Bool} (il : 2 ≤ i) (hi : i < 824) (small : cap ≤ 10260)
    (row : s.getReg .x9 = W (stateAddr i)) (h : Waiting s i cap tip es U) :
    ∃ t n, Steps im s n n t ∧ n ≤ SFit.sortCost (2*cap)+15*cap+8 ∧
      t.pc = s.getReg .x27 &&& ~~~1#64 ∧ RegsPreserved orderRegs s t ∧
      MemEqOutside (orderWrites i es.length) s t ∧ Ordered t i tip es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have al : d3.entry i%8 = 0 := (v.1 i il hi).1
  have lo : 0x700000 ≤ d3.entry i := (v.1 i il hi).2.1
  have bound := h.space
  rw [Setup.top_bounds.1] at bound
  have len := h.room
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨J,nd,ok,le,rfl,src,last⟩ := h.list
  have size : J.length ≤ es.length := by
    have sub : J ⊆ List.range es.length := fun j hj => List.mem_range.mpr (ok j hj)
    simpa using List.Nodup.length_le_of_subset nd sub
  obtain ⟨ca,cl,cu⟩ := candidates_space (n := J.length) lo (by omega)
  obtain ⟨u,load,pu,gu,mu,ptr,cnt,idx⟩ := order_load hc hp hi row h.ptr h.count last
  obtain ⟨w,setup,pw,gw,mw,ra,a,b,slab,flag,dst,base,empty⟩ :=
    order_setup hc pu ptr (by omega)
  have mem (p : Word) : w.getMem p = s.getMem p := (mw _).trans (mu _)
  let F := es.mapIdx (record tip)
  have lf : F.length = es.length := by simp [F]
  have geo : Geo 0xf00000 0xf29000 (d3.entry i) F.length :=
    ⟨by decide,by decide,al,by omega,by omega,by omega,.inl (by omega),.inr (by omega),.inr (by omega)⟩
  have scan : UsableLayout (candidates (d3.entry i)) 0xf52000 (d3.entry i) J.length F.length :=
    ⟨ca,by decide,al,by omega,by omega,by omega,.inr (by omega),.inl (by omega),.inr (by omega)⟩
  have data := h.data.move (t := w) (fun _ _ _ => mem _)
  have sort : CodeAt im (sortSiteS pc) CODE_sort := sa
  have usable : CodeAt im (pc+56) batchUsableCode := CodeAt.sub hc 14 15 (by decide)
  obtain ⟨z,k,run,price,pz,_,head,stop,ents,upper,chain,gz,mz,ix⟩ :=
    batch_sort_usable_run sort usable (es := F) J geo scan (.inl cu) (.inl (by omega))
      (by omega) nd (by rwa [lf]) pw ra (by rw [lf,gw _ (by decide),cnt]) a b slab flag
      data.1 data.2 ((gw _ (by decide)).trans idx) base ((gw _ (by decide)).trans ptr)
      dst empty (fun j hj => (mem _).trans (src j hj))
  have exit := order_return hc pz
  have g : RegsPreserved orderRegs s z :=
    (gu.trans gw (by decide) (by decide) : RegsPreserved orderRegs s w).trans gz
      (fun _ h => h) (by decide)
  have eq : loneP F J = loneP es J := Top.stored_lone tip es J
  rw [eq] at head stop upper chain ix price
  have ul : (loneP es J).length ≤ J.length := List.length_filter_le _ _
  have bill := sort_cost len
  rw [lf] at price
  refine ⟨_,_,((load.trans setup).trans run).trans exit,by omega,
    congrArg (· &&& ~~~1#64) (g .x27 (by decide)),fun r hr => g r hr,?_,
    ⟨fun j hj => ents j hj,fun j hj => upper j hj,?_,nd.filter _,fun j hj =>
      ok j (List.mem_of_mem_filter hj),head,stop,fun j hj => ix j hj⟩⟩
  · intro p out
    refine (mz p ?_).trans (mem p)
    simp only [orderWrites,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at out ⊢
    omega
  · exact Chain.frameZ (s := z) (t := z.setPC (z.getReg .x27 &&& ~~~1#64))
      (n := es.length) (fun _ _ => rfl) _
      (fun j hj => ok j (List.mem_of_mem_filter hj)) chain

structure Completed (s : MachineState) (i : Nat) (old : PSt) (a : Top.Child) : Prop where
  pre : old.es <+: a.1.es
  lower : old.es.length ≤ a.2.1
  upper : a.2.1 ≤ a.1.es.length
  small : a.2.1 ≤ d3.capacity i
  fit : a.1.es.length ≤ (if i < 412 then 2 else 1)*d3.capacity i
  links : clearFrom s (d3.entry i) old.es.length a.2.1
  waiting : ∃ tip, Waiting s i (d3.capacity i) tip a.1.es a.2.2

section Children
variable {A B : PSt} {a b : Top.Child} {q : List (Nat × Nat)} {F : List PEnt}

theorem Completed.child (h : Completed s i A a) : ChildAt s i a.1 := by
  obtain ⟨tip,w⟩ := h.waiting
  exact ⟨w.ptr,w.space,tip,w.data.1⟩

theorem Completed.short (h : Completed s i A a) (il : 2 ≤ i) (hi : i < 824) :
    a.2.1 ≤ 65535 :=
  h.small.trans (((show d3.Valid from Setup.plan_valid 3 0).1 i il hi).2.2.2.1.le)

theorem Progress.waiting {start : Nat} (h : Progress orig i m cap start L R nl nr t st)
    (il : 2 ≤ i) (hi : i < 412) (md : d3.modulus i = m) (size : d3.capacity i = cap)
    (la : ChildAt orig (2*i) L) (ra : ChildAt orig (2*i+1) R)
    (le : nl ≤ L.es.length) (re : nr ≤ R.es.length)
    {j : Nat} {C : PSt} {U : List Nat} (ij : i < j) (jh : j < 824)
    (pay : Payload orig t (d3.entry j) C.es.length)
    (w : ∃ tip, Waiting orig j (d3.capacity j) tip C.es U) :
    ∃ tip, Waiting t j (d3.capacity j) tip C.es U := by
  have v : d3.Valid := Setup.plan_valid 3 0
  have lo : 0x700000 ≤ d3.entry i := (v.1 _ il (by change i < 824; omega)).2.1
  have l1 : 0x700000 ≤ d3.entry (2*i) := (v.1 _ (by omega) (by change 2*i < 824; omega)).2.1
  have l2 : 0x700000 ≤ d3.entry (2*i+1) := (v.1 _ (by omega) (by change 2*i+1 < 824; omega)).2.1
  obtain ⟨bl,bu⟩ := Plan.bucket_room v (by omega) hi
  have p := Plan.entry_room v il (by omega)
  have pl := la.high
  have pr := ra.high
  rw [md] at bu
  rw [size] at p
  have := Setup.top_bounds.1
  obtain ⟨tip,data⟩ := w
  refine ⟨tip,data.payload ?_ pay ?_ (by omega) jh⟩
  all_goals
    intro z zl zh
    apply h.mem
    rw [bv_ofNat_toNat_of_lt (by first | omega | unfold stateAddr at zh; omega)]
    simp only [moreArea,linksArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true] at zl zh ⊢
    omega

structure Filled (s t : MachineState) (i m cap : Nat) (es F : List PEnt)
    (a b : Top.Child) : Prop where
  pre : es <+: F
  fresh : clearFrom t (d3.entry i) es.length F.length
  left : ∃ tip, Waiting t (2*i) (d3.capacity (2*i)) tip a.1.es a.2.2
  right : ∃ tip, Waiting t (2*i+1) (d3.capacity (2*i+1)) tip b.1.es b.2.2
  post : ∃ step, Prefix (Progress s i m cap es.length a.1 b.1 a.2.1 b.2.1)
    i cap a.2.1 b.2.1 t F step

theorem join_from_children (hc : CodeAt im pc completionCode)
    (il : 2 ≤ i) (loc : Located 3 (.join m cap l r) i k x)
    (wl : Wf l a.1) (wr : Wf r b.1)
    (hp : s.pc = pc) (id : s.getReg .x8 = W i) (cur : Cursor d3 s i st q)
    (index : s.getReg .x26 = W st) (total : s.getReg .x21 = W (a.2.1+b.2.1))
    (left : s.getReg .x3 = W a.2.1) (right : s.getReg .x4 = W b.2.1)
    (ca : Completed s (2*i) A a) (cb : Completed s (2*i+1) B b)
    (queues : Packed.Children d3 s i m A B)
    (even : A.es.length = (st+1)/2 ∧ B.es.length = st/2)
    (rows : Rows d3.top s ys (.join m cap l r) i k x)
    (slab : Slab s i (d3.entry i) cap false es) (mi : MoreI cap A.es.length B.es.length es st q) :
    Amt im s (moreP (htCtx 3 0 ys) m cap k x a.1 b.1 (a.1.es.take a.2.1) (b.1.es.take b.2.1)
      (cap+a.2.1+b.2.1) es st q) (77*(cap-es.length)+167*(a.2.1+b.2.1-st)+16)
      fun t F _ calls => t.pc = pc+704 ∧ F.length = es.length+calls ∧ Filled s t i m cap es F a b := by
  have hi : i < 412 := rows.2.1
  have md : d3.modulus i = m := rows.2.2.2.1
  have size : d3.capacity i = cap := rows.2.2.1
  have sum : st ≤ a.2.1+b.2.1 := by have := ca.lower; have := cb.lower; omega
  have front := front_of_children queues even ca.pre cb.pre ca.lower cb.lower ca.links cb.links
  have run := complete_join hc il loc ca.upper cb.upper
    ⟨ca.short (by omega) (by omega),cb.short (by omega) (by omega)⟩
    (child_separation il hi ca.fit) wl wr hp id cur index total left right front
    ca.child cb.child rows slab (mi.mono ca.lower cb.lower) sum
  refine (Wk.Amt.inv run (Wk.more_pre _ _ _ _ _ _ _ _ _ _ _ _)).mono le_rfl ?_
  rintro t F c calls price ⟨⟨pt,len,step,post⟩,pre⟩
  have z := post.keep.fresh
  rw [post.slab.count] at z
  exact ⟨pt,len,pre,z,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := a.1) (by omega) (by omega) post.keep.ldata ca.waiting,
    post.keep.waiting il hi md size ca.child cb.child ca.upper cb.upper
      (C := b.1) (by omega) (by omega) post.keep.rdata cb.waiting,step,post⟩

end Children

def tipIndices : List (BitVec 32) := [
  0x00040937#32,0x00641493#32,0x012484b3#32,0x0084ea83#32,
  0x004ad313#32,0x00331313#32,0x00a30bb7#32,0x006b8bb3#32,
  0x000bb023#32,0x00100313#32,0x006bb423#32,0x00200313#32,0x006bb823#32,
  0x00300313#32,0x006bbc23#32,0x00400313#32,0x026bb023#32,0x028b8b13#32,0x0364b023#32]

shrincs_block tipRow := symRun {} (tipIndices.take 3) 0x1000#64 3
shrincs_block tipBase := symRun {} ((tipIndices.drop 3).take 5) 0x1000#64 5
shrincs_block tipStores := symRun {} ((tipIndices.drop 8).take 11) 0x1000#64 11

theorem tip_base (hc : CodeAt im pc tipIndices) (hp : s.pc = pc)
    (id : s.getReg .x8 = W i) (hi : i < 824)
    (ptr : (extractWord32 (s.getMem (W (stateAddr i+8))) 0).toNat = eb) (bound : eb < MEMORY_BYTES) :
    ∃ t, Steps im s 8 8 t ∧ t.pc = pc+32 ∧ t.getReg .x9 = W (stateAddr i) ∧
      t.getReg .x23 = W (candidates eb) ∧ RegsPreserved [.x6,.x9,.x18,.x21,.x23] s t ∧
      ∀ p, t.getMem p = s.getMem p := by
  have link : CodeAt im pc (tipIndices.take 3) := by simpa using CodeAt.sub hc 0 3 (by decide)
  have run := symRun_reloc tipRow rfl link s hp trivial
  let v := tipRow.res.st.toState s (tipRow.res.pc.eval s + (pc-4096#64))
  have pv : v.pc = pc+12 := bv_reloc_pc0 pc 12
  have gv : RegsPreserved [.x9,.x18] s v := SymState.regsPreserved rfl s _
  have row : v.getReg .x9 = W (stateAddr i) := by
    change (s.getReg .x8 <<< 6) + 0x40000#64 = _
    rw [id,BitVec.add_comm]
    unfold W stateAddr
    rw [← bv_ofNat_add]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftLeft_eq]; omega
  have step := symRun_reloc tipBase rfl (CodeAt.sub hc 3 5 (by decide)) v pv (by
    simp only [Result.obligs,tipBase.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := tipBase.res.st.toState v (tipBase.res.pc.eval v + (pc+12-4096#64))
  have gt : RegsPreserved [.x6,.x21,.x23] v t := SymState.regsPreserved rfl v _
  have addr : t.getReg .x21 = W eb := by
    simp only [t,SymState.toState_getReg,tipBase.res,RegFile.get,E.eval,BinOp.eval,row,W,
      bv_ofNat_add (stateAddr i) 8]
    rw [← ptr]
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.eval,LoadKind.fromWord,W]
    rfl
  refine ⟨t,run.trans step,bv_reloc_off pc 12 4116 32 rfl,row,?_,
    gv.trans gt (by decide) (by decide),fun _ => rfl⟩
  refine Eq.trans ?_ (candidate_index _ addr bound)
  simp only [t,SymState.toState_getReg,tipBase.res,RegFile.get,E.eval,BinOp.eval]
  exact BitVec.add_comm _ _

def tipArea (i dst : Nat) := [(stateAddr i+32,stateAddr i+40),(dst,dst+40)]

theorem tip_stores (hc : CodeAt im pc tipIndices) (hp : s.pc = pc+32)
    (hi : i < 824) (row : s.getReg .x9 = W (stateAddr i)) {dst : Nat}
    (da : dst%8 = 0) (lo : 0xdb0000 ≤ dst) (bound : dst+40 ≤ 0xf00000)
    (base : s.getReg .x23 = W dst) :
    ∃ t, Steps im s 11 11 t ∧ t.pc = pc+76 ∧ RegsPreserved [.x6,.x22] s t ∧
      MemEqOutside (tipArea i dst) s t ∧ Arr t dst (List.range 5) ∧
      t.getMem (W (stateAddr i+32)) = W (dst+40) := by
  have run := symRun_reloc tipStores rfl (CodeAt.sub hc 8 11 (by decide)) s hp (by
    simp only [Result.obligs,tipStores.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,row,base,W,stateAddr,
      accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := tipStores.res.st.toState s (tipStores.res.pc.eval s + (pc+32-4096#64))
  have mem (p : Word) : t.getMem p =
      if p = W (stateAddr i+32) then W (dst+40) else
      if p = W (dst+32) then 4 else if p = W (dst+24) then 3 else
      if p = W (dst+16) then 2 else if p = W (dst+8) then 1 else
      if p = W dst then 0 else s.getMem p := by
    simp only [t,SymState.toState_getMem,tipStores.res,memEval,Addr.eval,E.eval,BinOp.eval,
      row,base,W,BitVec.add_zero,bv_ofNat_add (stateAddr i) 32,bv_ofNat_add dst 32,
      bv_ofNat_add dst 24,bv_ofNat_add dst 16,bv_ofNat_add dst 8,bv_ofNat_add dst 40]
    rfl
  refine ⟨t,run,bv_reloc_off pc 32 4140 76 rfl,SymState.regsPreserved rfl s _,?_,?_,
    by rw [mem,if_pos rfl]⟩
  · intro p out
    simp only [tipArea,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at out
    rw [mem]
    split_ifs <;> first | rfl | (subst p; unfold W at out; rw [bv_ofNat_toNat_of_lt
      (by first | omega | unfold stateAddr; omega)] at out; omega)
  · intro j hj
    rw [List.length_range] at hj
    rw [mem,List.getElem_range]
    simp only [W,← BitVec.toNat_inj,BitVec.toNat_ofNat,stateAddr]
    split_ifs <;> try simp only [show (4 : Word).toNat = 4 from rfl,show (3 : Word).toNat = 3 from rfl,
      show (2 : Word).toNat = 2 from rfl,show (1 : Word).toNat = 1 from rfl,show (0 : Word).toNat = 0 from rfl]
    all_goals omega

def childCode := completionCode ++ [0x19c00313#32,0x04646863#32] ++ tipIndices
theorem child_completion (hc : CodeAt im pc childCode) : CodeAt im pc completionCode := by
  rw [← BitVec.add_zero pc]
  exact CodeAt.sub hc 0 176 (by decide)

shrincs_block whichChild := symRun {} [0x19c00313#32,0x04646863#32] 0x1000#64 2

theorem child_dispatch (hc : CodeAt im pc childCode) (hp : s.pc = pc+704)
    (id : s.getReg .x8 = W i) (hi : i < 824) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if i < 412 then pc+788 else pc+712) ∧
      RegsPreserved [.x6] s t ∧ ∀ p, t.getMem p = s.getMem p := by
  refine ⟨_,symRun_reloc whichChild rfl (CodeAt.sub hc 176 2 (by decide)) s hp trivial,?_,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if (s.getReg .x8).ult 412#64 then 4180#64 else 4104#64) + (pc+704-4096#64) = _
  have lt : (s.getReg .x8).ult 412#64 = true ↔ i < 412 := by
    simp [id,W,BitVec.ult]; omega
  by_cases h : i < 412
  · rw [if_pos (lt.mpr h),if_pos h]; exact bv_reloc_off pc 704 4180 788 rfl
  · rw [if_neg (mt lt.mp h),if_neg h]; exact bv_reloc_off pc 704 4104 712 rfl

def tipWrites (i old : Nat) :=
  [(0x1000,0x1060),(stateAddr i+24,stateAddr i+40),
    (d3.entry i+24*old,d3.entry i+24*5),(candidates (d3.entry i),candidates (d3.entry i)+40)]

theorem tip_child (hc : CodeAt im pc childCode)
    (hp : s.pc = pc) (loc : Located 3 (.tip cap) i k x) (id : s.getReg .x8 = W i)
    (hd : d3.top.Descriptors s ys) (rows : Rows d3.top s ys (.tip cap) i k x)
    (ev : Even (.tip cap) (.tip es)) (rest : Restored d3.top s (.tip cap) i (.tip es)) :
    Amt im s (batchP (htCtx 3 0 ys) (.tip cap) k x (.tip es)) (34+62*(cap-es.length))
      fun t a _ calls =>
        calls+es.length = cap ∧ t.pc = pc+788 ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x8 = W i ∧ d3.top.Descriptors t ys ∧ Completed t i (.tip es) a ∧
        Batch t (.tip cap) i a.1 ∧ MemEqOutside (tipWrites i es.length) s t := by
  have five : cap = 5 := loc.tip.1
  subst cap
  have run := Wk.Amt.inv (complete_tip (child_completion hc) hp loc id hd rows ev rest) (Wk.batch_pre _ _ _ _)
  rw [← bind_pure (batchP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u a c calls price ⟨⟨num,pu,sp,idx,desc,done,fresh,mu⟩,pre⟩
  obtain ⟨F,rfl,len,slab,ih,size,il,room,data⟩ := done
  have hi : i < 824 := ih
  have limit : d3.capacity i = 5 := size
  have bound := room
  rw [Setup.top_bounds.1,len] at bound
  obtain ⟨al,lo,last⟩ := candidates_space (n := 5) slab.lo bound
  have hm : MEMORY_BYTES = 2^24 := rfl
  have indices : CodeAt im (pc+712) tipIndices := CodeAt.sub hc 178 19 (by decide)
  obtain ⟨w,go,pw,gw,mw⟩ := child_dispatch hc pu idx hi
  have large : 412 ≤ i := rows.1
  rw [if_neg (by omega)] at pw
  obtain ⟨v,a,pv,row,base,gv,mv⟩ := tip_base indices pw ((gw _ (by decide)).trans idx)
    hi (eb := d3.entry i) (by rw [mw]; exact slab.ptr) (by omega)
  obtain ⟨t,b,pt,gt,mt,arr,stop⟩ := tip_stores indices pv hi row al lo last base
  have mem : MemEqOutside (tipArea i (candidates (d3.entry i))) u t :=
    fun p h => (mt p h).trans ((mv p).trans (mw p))
  have frame : RowFrame d3.top u t := by
    constructor
    · intro j jh o oh side
      change j < 824 at jh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    · intro z zl zh
      apply mem
      rw [bv_ofNat_toNat_of_lt (by omega)]
      simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
  have lo' := slab.lo
  have same : Eqr u t (d3.entry i) (d3.entry i+24*5) := by
    intro z zl zh
    apply mem
    rw [bv_ofNat_toNat_of_lt (by omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have marked := slab.data.move (t := t) (by rwa [List.length_mapIdx,len])
  have ptr : (extractWord32 (t.getMem (W (stateAddr i+8))) 0).toNat = d3.entry i :=
    ((frame.descriptors desc).2 _ (by omega) ih).2
  have cnt : countAt t (stateAddr i) = F.length := by
    unfold countAt
    rw [mem]; exact slab.count
    rw [bv_ofNat_toNat_of_lt (by unfold stateAddr; omega)]
    simp only [tipArea,stateAddr,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega
  have g : RegsPreserved [.x6,.x9,.x18,.x21,.x22,.x23] u t :=
    (gw.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x9,.x18,.x21,.x23] u v).trans
      gt (by decide) (by decide)
  refine (Amt.steps (k1 := 21) (K := 0) ((go.trans a).trans b) le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ h => h)
  rw [BitVec.add_assoc] at pt
  refine ⟨num,pt,(g _ (by decide)).trans sp,(g _ (by decide)).trans idx,frame.descriptors desc,
    ⟨pre,ev,len.ge,limit.ge,?_,fresh.move same,true,ptr,cnt,marked,room,?_,
      List.range 5,List.nodup_range,?_,by rw [List.length_range,limit],rfl,arr,?_⟩,
    ⟨ih,size,il,room,ptr,data.high,marked.1,by simp⟩,?_⟩
  · change F.length ≤ _
    rw [limit,len]; split <;> decide
  · change F.length ≤ _
    omega
  · intro j hj
    change j < F.length
    rw [len]
    exact List.mem_range.mp hj
  · rw [List.length_range]; exact stop
  · intro p out
    rw [mem,mu]
    all_goals
      simp only [tipWrites,tipArea,changes,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at out ⊢
      omega

end Sr.TopE.Select.Fallback
end ShrincsGolfCandidate.S2769.Machine
