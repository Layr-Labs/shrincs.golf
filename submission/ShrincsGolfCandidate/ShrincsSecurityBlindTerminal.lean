import ShrincsGolfCandidate.ShrincsSecurityBlindTerminalGame
import ShrincsGolfCandidate.ShrincsSecurityBlindTerminalPath
/-! The terminal successful branch of the bounded experiment is charged to an actual fresh covered H_msg reply. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindTerminal
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityBlindExposure (State initial run)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityRowCache (Tape)
open ShrincsSecurityExposure (game)
set_option backward.isDefEq.respectTransparency false

theorem terminal (g hi : Half) (f : Answer) (key : SecretKey) (a : Adversary ShrincsPrivateGame.sizes) (Q : Nat) (tape : Tape) (t : State) (gh : ShrincsSecurityBlindHandler.Ghost)
    (length : tape.length=2^40)
    (hit : ((some true,t),gh) ∈ support ((simulateQ (ShrincsSecurityBlindHandler.fixed g (ShrincsSecurityBlindFixed.baseHash f)) (run hi key (game a) Q (initial tape))).run (fun _ => none,false))) (good : gh.2=false) :
    ShrincsSecurityBlindCoverage.event (ShrincsSecurityProgrammedCoverage.history tape) t :=
  ShrincsSecurityBlindTerminalGame.game a t length (ShrincsSecurityBlindTerminalPath.path a Q tape t gh hit good)
end ShrincsGolfCandidate.ShrincsSecurityBlindTerminal
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindTerminal.terminal
