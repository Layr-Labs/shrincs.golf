import ShrincsGolfCandidate.Bgs4.Machine.WidthHtTreeAdapter
import ShrincsGolfCandidate.Bgs4.Machine.WidthHtLoop
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyEnd
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHt
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Wire Codebook Scheme Rv Images Base TablesAndCtrs SigMem CodebookHelpers VerTree WidthVerifyInterface
set_option maxRecDepth 6000
set_option maxHeartbeats 500000
def result (sig : WidthWire.Short) (key : PublicKey) (fs : List Bool) (r : Node) : Option Unit := do
  let _ ← WidthWire.unpack fs sig
  if nodeLo r=key then some () else none
def ended (t : MachineState) (v : Option Unit) := fetch VImage t=some (.base .ECALL) ∧
    t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some () else none)=v
def PkEnd : Prop := ∀ (sig : WidthWire.Short) (key : PublicKey) (fs : List Bool) (r : Node) (t : MachineState),
  Done sig key fs r t → BRun t (pure (result sig key fs r)) 40 40 ended

def HtTight (k maxC : Nat) : Prop :=
  ∀ (sig : WidthWire.Short) (pk : PublicKey) (gd : GoodDigest) (rt : Node) (s : MachineState),
    s.pc=0x13f8#64 → s.getReg .x2=BitVec.ofNat 64 MEMORY_BYTES →
    s.getReg .x4=BitVec.ofNat 64 gd.pos.toNat →
    s.getReg .x23=nodeLo0 rt → s.getReg .x24=nodeLo1 rt →
    s.getReg .x25=BitVec.ofNat 64 (nodeHiBit rt) →
    HtInputs sig pk (WidthFlags.forest gd) s →
    SimRun WidthImages.verifyImage s (htCheck sig pk gd rt) k
      (fun t v c => fetch WidthImages.verifyImage t=some (.base .ECALL) ∧
        t.getReg .x5=1#64 ∧ (if t.getReg .x10=0#64 then some () else none)=v ∧ c.cycles≤maxC)

theorem run_of (tree : WidthVerifyTree.Subtree) (pkEnd : PkEnd) (k maxC : Nat)
    (bd : stepsLeft D_LAYERS+42≤k ∧ cyclesLeft D_LAYERS+42≤maxC) : HtTight k maxC := by
  intro sig pk gd rt s pc sp q lo hi top inv
  let u:=vrSymHtInit.res.st.toState s (vrSymHtInit.res.pc.eval s+(0x13f8#64-0x1000#64))
  have U : Steps VImage s 2 2 u := symRun_reloc vrSymHtInit vrIndepHtInit codeHtInit s pc trivial
  have r : RegsPreserved [.x3,.x21] s u := SymState.regsPreserved vrPresHtInit s _
  have m : ∀ a,u.getMem a=s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have k : At 0 gd.pos.toNat rt u := ⟨rfl,(r _ (by decide)).trans sp,rfl,(r _ (by decide)).trans q,
    rfl,(r _ (by decide)).trans lo,(r _ (by decide)).trans hi,(r _ (by decide)).trans top⟩
  have scan:=loop_of_tree (subtree tree) sig pk D_LAYERS 0 gd.pos.toNat rt (WidthFlags.forest gd) u
    (by decide) rfl gd.pos.isLt (WidthFlags.forest_len gd) k (same inv m)
  let tail : Option (Node × List Bool) → OracleComp HashSpec (Option Unit) := fun out => pure (do
    let (r,fs) ← out
    let _ ← WidthWire.unpack fs sig
    if nodeLo r=pk then some () else none)
  have last : ∀ t out, Final sig pk t out → BRun t (tail out) 40 40 ended := by
    intro t out h
    cases out with
    | none =>
      exact (WidthVerifyEnd.fail t h).conseq (by decide) (fun _ _ _ ⟨f,x,v,c⟩ _ => ⟨⟨f,x,v⟩,le_trans c (by decide)⟩)
    | some v =>
      obtain ⟨r,fs⟩:=v;exact pkEnd sig pk fs r t h
  have e := BRun.thenSteps U (scan.bind last)
  apply e.conseq (by have := bd.1;omega)
  rintro t v cost ⟨⟨f,x,hv⟩,cy⟩ _
  exact ⟨f,x,hv,by have := bd.2;omega⟩
theorem pkEnd : PkEnd := by
  intro sig key fs r t h
  obtain ⟨pc,lo,hi,len,inv⟩:=h
  apply (WidthVerifyEnd.pk sig key fs r t inv len pc lo hi).conseq le_rfl
  rintro w v c ⟨f,x,v0,cy⟩ _
  exact ⟨⟨f,x,v0⟩,cy⟩
theorem htRun (tree : WidthVerifyTree.Subtree) : HtRun := run_of tree pkEnd _ _ budgets
theorem htRunTight (tree : WidthVerifyTree.Subtree) : HtTight 181263 454873 := run_of tree pkEnd _ _ (by decide)
#print axioms htRunTight
end ShrincsGolfCandidate.Bgs4.Machine.WidthHt
