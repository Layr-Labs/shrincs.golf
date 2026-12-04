import ShrincsGolfCandidate.Bgs4.Machine.WidthSignABI
import ShrincsGolfCandidate.Bgs4.Machine.WidthSignCompose
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthSignFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Wire Codebook Scheme Rv Images Base SignProof
open Security.FiniteTable (calls calls_bind calls_pure)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
variable [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+148#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+496#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_ht_build_tree+740#64)]
  [WidthLift.Gate WidthHooks.signMirror (SG_PC_run_chain+92#64)]
open WidthSignCompose WidthSignForestContract

theorem simulate (hook : PrfContract) (forest : Contract) (sk : SecretKey) (msg : Message) :
    ExecSim (fun e v blks _ => e.cycles<CYCLE_LIMIT ∧ e.compressions=blks ∧
      (if e.exit=.success then some (readOutput WidthImages.submission.sizes WidthImages.submission.layout .sign e.state) else none)=v)
      (Riscv.execute WidthImages.signImage CYCLE_LIMIT (initialState WidthImages.submission .sign (sk,msg)))
      (WidthPublic.sign (sk,msg)) := by
  apply SimRun.halt (before_halt hook forest sk msg) (by decide)
  rintro t a c ⟨⟨fe,r5,out⟩,cy⟩ _
  refine ⟨fe,r5,?_,rfl,?_⟩
  · have max : 7200+(180*M_FTS+afterCycles)+1<CYCLE_LIMIT := by decide
    change c.cycles+1<CYCLE_LIMIT;omega
  · change (if (if t.getReg .x10 = 0 then Exit.success else Exit.failure) = .success then some (readBuffer t LAYOUT_SIG 2989) else none)=a
    change (if t.getReg .x10 = 0 then some (readBuffer t LAYOUT_SIG 2989) else none)=a at out
    by_cases z : t.getReg .x10=0 <;> simpa [z] using out

theorem fields (hook : PrfContract) (forest : Contract) (h : Hash) (i : SecretKey × Message) :
    (evalWithAnswerFn h (WidthImages.submission.run .sign i)).output=evalWithAnswerFn h (WidthPublic.sign i) ∧
    (evalWithAnswerFn h (WidthImages.submission.run .sign i)).cycles<CYCLE_LIMIT ∧
    (evalWithAnswerFn h (WidthImages.submission.run .sign i)).compressions=compBlocks h (WidthPublic.sign i) ∧
    calls h (WidthPublic.sign i)≤calls h (WidthImages.submission.run .sign i) := by
  rcases i with ⟨sk,msg⟩
  exact WidthSignABI.fields WidthImages.submission (sk,msg) (WidthPublic.sign (sk,msg)) (simulate hook forest sk msg) h
#print axioms fields
end ShrincsGolfCandidate.Bgs4.Machine.WidthSignFields
