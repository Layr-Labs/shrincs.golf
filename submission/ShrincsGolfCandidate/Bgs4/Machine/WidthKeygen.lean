import ShrincsGolfCandidate.Bgs4.Machine.WidthKeygenExec
import ShrincsGolfCandidate.Bgs4.Machine.WidthKeygenBase
import ShrincsGolfCandidate.Bgs4.Machine.WidthKeygenCalls
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf OracleComp OracleSpec Riscv RiscvZkvm.Rv64 Rv Base Scheme Wire Security.FiniteTable
set_option maxHeartbeats 450000
set_option maxRecDepth 10000
attribute [local irreducible] image execute evalWithAnswerFn
abbrev kgState (sk : SecretKey) := initialState Images.submission .keygen sk

private theorem q_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p=compBlocks h p := rfl
private theorem c_eq {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    hashCalls h p=calls h p := rfl
private theorem fit {n : Nat} (hn : n < 100000000) : 64*n<CYCLE_LIMIT := by
  unfold CYCLE_LIMIT;omega

def Good (t : Obs) (pk : Option PublicKey) : Prop :=
  t.e.exit=.success ∧ t.e.cycles<CYCLE_LIMIT ∧ t.e.compressions=388607 ∧ t.calls=387327 ∧
  some (readBuffer t.e.state 32 16)=pk

private theorem transfer (old new : Obs) (pk : Option PublicKey) (same : Agreed old new)
    (succ : old.e.exit=.success) (cy : old.e.cycles<100000000)
    (bl : old.e.compressions=388607) (ca : old.calls=387327)
    (out : pk=some (readBuffer old.e.state 32 16)) : Good new pk := by
  have mem := congrArg (fun t => readBuffer t 32 16) same.state
  change readBuffer new.e.state 32 16 = readBuffer old.e.state 32 16 at mem
  exact ⟨same.exit.trans succ,lt_of_le_of_lt same.cycles (fit cy),same.blocks.trans bl,
    same.calls.trans ca,(congrArg some mem).trans out.symm⟩

theorem native (h : Hash) (sk : SecretKey) :
    Good (obs h image CYCLE_LIMIT (kgState sk)) (evalWithAnswerFn h (WidthProjected.keygen sk)) := by
  let old := obs (shadow h) Images.keygenImage CYCLE_LIMIT (kgState sk)
  have source := (WidthKeygenBase.bounded sk).eval (shadow h)
  change old.e.exit=.success ∧ old.e.cycles<100000000 ∧
    old.e.compressions=qBlocks (shadow h) (keygenIdeal sk) ∧
    evalWithAnswerFn (shadow h) (keygenIdeal sk)=some (readBuffer old.e.state 32 16) at source
  have call := (BuildTree.keygen_execSim sk).hashCalls_eq (shadow h)
  change old.calls=hashCalls (shadow h) (keygenIdeal sk) at call
  exact transfer old _ _
    (simulate h CYCLE_LIMIT (kgState sk) source.1 CYCLE_LIMIT (fit source.2.1).le)
    source.1 source.2.1
    (source.2.2.1.trans ((q_eq ..).trans (compBlocks_keygenIdeal (shadow h) sk)))
    (call.trans ((c_eq ..).trans (calls_keygenIdeal (shadow h) sk)))
    ((keygen h sk).symm.trans source.2.2.2)

private theorem state_images {sub : Submission} (hi : (sub.image .keygen).data=[])
    (layout : sub.layout=bgs4Layout) (sk : SecretKey) : initialState sub .keygen sk=kgState sk := by
  unfold kgState initialState Riscv.dataBase
  simp only [hi,layout,show (Images.submission.image .keygen).data=[] from rfl]
  rfl

private theorem no_data : image.data=[] := by unfold image;rfl

theorem submission_fields (sub : Submission) (hi : sub.image .keygen=image) (layout : sub.layout=bgs4Layout)
    (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).output=evalWithAnswerFn h (WidthProjected.keygen sk) ∧
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles<CYCLE_LIMIT ∧
    (evalWithAnswerFn h (sub.run .keygen sk)).compressions=388607 ∧
    calls h (sub.run .keygen sk)=387327 := by
  have state : initialState sub .keygen sk=kgState sk := state_images ((congrArg Image.data hi).trans no_data) layout sk
  have facts := native h sk
  let t := obs h image CYCLE_LIMIT (kgState sk)
  obtain ⟨ex,cy,bl,ca,pk⟩ := facts
  have r : evalWithAnswerFn h (sub.run .keygen sk) =
      ⟨some (readBuffer t.e.state 32 16),t.e.cycles,t.e.compressions⟩ := by
    unfold Submission.run
    rw [evalWithAnswerFn_bind,hi,state,evalWithAnswerFn_pure]
    change (⟨if t.e.exit=.success then some (readOutput sub.sizes sub.layout .keygen t.e.state) else none,_,_⟩ : RunResult _) = _
    rw [if_pos ex,layout];rfl
  have rc : calls h (sub.run .keygen sk)=t.calls := by
    unfold Submission.run
    rw [calls_bind,hi,state]
    simp only [calls_pure,Nat.add_zero]
    exact (c_eq h _).symm
  rw [r,rc]
  exact ⟨pk,cy,bl,ca⟩
#print axioms native
#print axioms submission_fields
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
