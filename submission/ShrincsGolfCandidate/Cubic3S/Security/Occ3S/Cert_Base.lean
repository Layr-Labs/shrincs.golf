import ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardClosureCertMat
import ShrincsGolfCandidate.Lib.Occ3S.Checker

/-!
# `Cert_Base` — witness-shard glue for the upward-closure certificate (`UpwardCert.ucCertW`)

Every table of `evalUpwardQ160_fastMat` except the `f1` table and the ten final vectors is
recomputed in-kernel from `q` (`ctxQ`, `iterLeafQ`, `matQ`, ...).  A shard supplies only the
witnesses (`f1`, `topS .. botB4`) plus one `decide +kernel` obligation per witness, so the kernel
cache is reset between obligations and memory stays bounded.
-/

-- lint:allow-cert-heartbeats

namespace ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCert
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.LocalMid (SCALE_160)
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.DPCore
open ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCore
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def iterList (ctx : Mat1D160) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | k + 1, g => g :: iterList ctx k (stepMat1D ctx g)

theorem checkIterGo_iterList (ctx : Mat1D160) :
    ∀ (k : Nat) (g : List Nat), checkIterGo ctx g (iterList ctx k (stepMat1D ctx g)) = true := by
  intro k
  induction k with
  | zero => intro g; rfl
  | succ k ih =>
    intro g
    simp only [iterList, checkIterGo, decide_true, Bool.true_and]
    exact ih _

theorem checkIterChain_iterList (ctx : Mat1D160) (k : Nat) (g : List Nat) :
    checkIterChain ctx g (iterList ctx (k + 1) g) = true := by
  simp only [iterList, checkIterChain, decide_true, Bool.true_and]
  exact checkIterGo_iterList ctx k g

theorem length_iterList (ctx : Mat1D160) : ∀ (k : Nat) (g : List Nat), (iterList ctx k g).length = k := by
  intro k
  induction k with
  | zero => intro g; rfl
  | succ k ih => intro g; simp [iterList, ih]

def ctxQ (q : Nat) : Mat1D160 := mkMat1D160 q 20 16
def p512Q (q : Nat) : List Nat := binomPtsPow2 q 9
def iterLeafQ (q : Nat) : List (List Nat) := iterList (ctxQ q) 16 (ctxQ q).gLeaf
def iterMidQ (q : Nat) : List (List Nat) :=
  iterList (ctxQ q) 16 (List.replicate ((ctxQ q).mc + 1) SCALE_160)
def bdQ (q a b : Nat) : List Nat × Nat := boostDist1D (ctxQ q) a b
def matQ (q a b : Nat) : List (List Nat × Nat) := mkBoostMat1DFrom (ctxQ q).mc (bdQ q a b)
def f1Q (q : Nat) : List (List Nat) :=
  (iterMidQ q).map (fun g2 => (List.range ((ctxQ q).q + 1)).map fun v0 =>
    evalRow01Local v0 (bin8_84.getD v0 []) g2)
def g1LQ (q a b : Nat) : List (List Nat) := (iterLeafQ q).map (stepBoostMat1D (matQ q a b))
def g1MQ (q a b : Nat) : List (List Nat) := (iterMidQ q).map (stepBoostMat1D (matQ q a b))
def topSQ (q : Nat) : List Nat := (List.range 16).map (fun l => evalTop1D160Fast (ctxQ q) bin8_84 (f1Q q) l)
def botN2Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1LQ q 0 1) (matQ q 0 0) l true 0)
def midIsoQ (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSegIso160Mat (ctxQ q) (p512Q q) (g1MQ q 0 0) (g1MQ q 0 1) (matQ q 0 0) (matQ q 1 0) l false)
def botIsoQ (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSegIso160Mat (ctxQ q) (p512Q q) (g1LQ q 0 0) (g1LQ q 0 1) (matQ q 0 0) (matQ q 1 0) l true)
def midB2Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1MQ q 0 2) (matQ q 2 0) l false 2)
def botB2Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1LQ q 0 2) (matQ q 2 0) l true 2)
def midB3Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1MQ q 0 3) (matQ q 3 0) l false 3)
def botB3Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1LQ q 0 3) (matQ q 3 0) l true 3)
def midB4Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1MQ q 0 2) (matQ q 4 0) l false 4)
def botB4Q (q : Nat) : List Nat :=
  (List.range 16).map (fun l => evalSeg1D160Mat (ctxQ q) (p512Q q) (g1LQ q 0 2) (matQ q 4 0) l true 4)

theorem ucCertW (q : Nat) (hq : q ≤ 84)
    (f1 : List (List Nat)) (hf1 : f1Q q = f1)
    (topS botN2 midIso botIso midB2 botB2 midB3 botB3 midB4 botB4 : List Nat)
    (htopS : (List.range 16).map (fun l => evalTop1D160Fast (ctxQ q) bin8_84 f1 l) = topS)
    (hbotN2 : botN2Q q = botN2) (hmidIso : midIsoQ q = midIso) (hbotIso : botIsoQ q = botIso)
    (hmidB2 : midB2Q q = midB2) (hbotB2 : botB2Q q = botB2)
    (hmidB3 : midB3Q q = midB3) (hbotB3 : botB3Q q = botB3)
    (hmidB4 : midB4Q q = midB4) (hbotB4 : botB4Q q = botB4)
    (b : Nat × Nat × Nat)
    (hres : tripleLe (evalUpwardBody q topS botN2 midIso botIso midB2 botB2 midB3 botB3 midB4 botB4) b = true) :
    tripleLe (evalUpwardQ160 q) b = true :=
  evalUpwardQ160_fastMat q hq (ctxQ q) rfl rfl (p512Q q) rfl (iterLeafQ q) (iterMidQ q)
    (checkIterChain_iterList _ 15 _) (by unfold iterLeafQ; rw [length_iterList]; decide)
    (checkIterChain_iterList _ 15 _) (by unfold iterMidQ; rw [length_iterList]; decide)
    (bdQ q 0 0) (bdQ q 0 1) (bdQ q 0 2) (bdQ q 0 3) (bdQ q 1 0) (bdQ q 2 0) (bdQ q 3 0) (bdQ q 4 0)
    rfl rfl rfl rfl rfl rfl rfl rfl
    (matQ q 0 0) (matQ q 0 1) (matQ q 0 2) (matQ q 0 3) (matQ q 1 0) (matQ q 2 0) (matQ q 3 0) (matQ q 4 0)
    rfl rfl rfl rfl rfl rfl rfl rfl
    f1 (g1LQ q 0 0) (g1LQ q 0 1) (g1LQ q 0 2) (g1LQ q 0 3)
    (g1MQ q 0 0) (g1MQ q 0 1) (g1MQ q 0 2) (g1MQ q 0 3)
    hf1 rfl rfl rfl rfl rfl rfl rfl rfl
    topS botN2 midIso botIso midB2 botB2 midB3 botB3 midB4 botB4
    htopS hbotN2 hmidIso hbotIso hmidB2 hbotB2 hmidB3 hbotB3 hmidB4 hbotB4
    b hres

end ShrincsGolfCandidate.Cubic3S.Security.Occ3S.UpwardCert
