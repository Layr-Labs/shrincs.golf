import ShrincsGolfCandidate.Match.Machine.SrJoin
import ShrincsGolfCandidate.Match.Machine.SrLink
import ShrincsGolfCandidate.Match.Machine.SrWalkTop

/-! # Tree search, second phase: `BatchTop` without open hypotheses -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

variable {image : Image} {b : Word}

theorem join_all (hc : SrAt image b) {scan : Bool} (hTw : TwinsAt image b scan) : JoinStmt image b scan := join_stmt (more_stmt hc) (use_stmt hc) (tail_spec hc hTw fun _ h => link_specB hc h)

/-- **The second phase.** `cL`: price of a lazy entry (206 in SrSum). -/
theorem batch_all (hc : SrAt image b) {scan : Bool} (hTw : TwinsAt image b scan) {cL : Nat} (hL : cL ≤ 240 := by decide) : BatchTop image b cL (Wk.wT cL scan) :=
  Wk.batch_top hc (tip_stmt hc hTw fun _ h => link_specB hc h) (join_all hc hTw) hL

end ShrincsGolfCandidate.S2769.Machine.Sr
