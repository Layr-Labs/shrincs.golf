/-
GAME-F stream: the end statement, `Skeleton.blind_experiment` in the skeleton's exact form.

* `blind_experiment_proved (P : Assembly.Parts)`: from the hop deliverables collected in `Assembly.Parts`.
* `partsE7`: THE instance, the blind experiment E7 of `Sec/AssemblyGame` (`AssemblyGame.law`): the experiment, its
  flags and logs are defined; `key_law`, `ghost_law`, `digest_law`, `reserved` are PROVED (`Sec/AssemblyRates`);
  `transfer` (hops H1-H6) is PROVED from four statements (`Sec/AssemblyTransfer`); the comparison of the component
  logs with the probes from `LogPerm`; `terminal` (hop H8) is the statement `TerminalStep`.
* **`blind_experiment_closed`**: `∃ E, BlindFacts E` under the six statements of `Sec/AssemblyStatements`
  that are not yet proved here: `H1Cut`, `PerHash`, `RoutedGame`, `BridgeB`, `LogPerm`, `TerminalStep`.
  (`big/PROGRESS-GAMEF.md`, "Remaining list", names the owner and the proof route of each.)
* **`blind_experiment_closed'`**: the same with `TerminalStep` replaced by what `Sec/AssemblyTerminal` reduces it
  to (`terminalStep_of`): `VirtualHash`, `RealWin`, `DigestRequests`, `RequestsDigest`.
* **`blind_experiment_leaves`**: the same with `VirtualHash` replaced by what `Sec/AssemblyReplay` reduces it to
  (`virtualHash_of`): `HashBuild`, `DigestReplay`, `LayerReplay`, `PerOpHonest`, `NoEvents`. THIRTEEN leaf
  statements in all; none is a composition of hops any more.
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTransfer
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

namespace ShrincsGolfCandidate.BigRung.Sec.Proof

open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
open ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

/-- **`Skeleton.blind_experiment`, from the parts.** `mean_price`, the union of `charged` and the composition of
`winning` are proved; the remaining hypotheses are the fields of `P`. -/
theorem blind_experiment_proved (P : Assembly.Parts) :
    ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  Assembly.blind_experiment_of_parts P

/-- **The parts of the blind experiment E7** (`AssemblyGame.law`), under the six statements. -/
noncomputable def partsE7 (hH1 : H1Cut) (hPH : PerHash) (hR : RoutedGame) (hB : BridgeB) (hLP : LogPerm)
    (hT : TerminalStep) : Assembly.Parts where
  Out := Out
  law := law
  probes := probes
  verdict := verdict
  keyHit := keyHit
  ghost := ghost
  advance := advance
  fresh := fresh
  keyProbes := klog
  ghostProbes := fun z => klog z ++ (lstate z).probes
  digestProbes := fun z => (dstate z).probes
  keyProbes_le := fun a Q t z hz => (AssemblyRates.logs_le a Q t hLP _ z hz).1
  ghostProbes_le := fun a Q t z hz => (AssemblyRates.logs_le a Q t hLP _ z hz).2.1
  digestProbes_le := fun a Q t z hz _ => (AssemblyRates.logs_le a Q t hLP _ z hz).2.2
  transfer := AssemblyTransfer.transfer hH1 hPH hR hB
  terminal := hT
  key_law := AssemblyRates.key_law
  ghost_law := AssemblyRates.ghost_law
  digest_law := AssemblyRates.digest_law
  reserved := fun a Q t z hQ hz => AssemblyRates.reserved a Q t hQ z hz

/-- **`Skeleton.blind_experiment` for the blind experiment E7, under the six statements not yet proved here.**
The experiment is `(partsE7 …).experiment`: rows = admissible digests, tape = `2^40` independent uniform rows,
law = `AssemblyGame.law`, probes = the probes the cut game logs, price = `TapeMean.tapePrice`,
bad = key hit ∨ (site flag ∨ layer-digest flag) ∨ (WIDE flag ∨ a fresh MDIG answer covered by the tape). -/
theorem blind_experiment_closed (hH1 : H1Cut) (hPH : PerHash) (hR : RoutedGame) (hB : BridgeB) (hLP : LogPerm)
    (hT : TerminalStep) : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  blind_experiment_proved (partsE7 hH1 hPH hR hB hLP hT)

/-- **`Skeleton.blind_experiment` for E7, under the nine leaf statements**: hop H8 is reduced to one hash function
that explains an unflagged run (`AssemblyTerminal.VirtualHash`), the analysis of a win of the functional cut game
under one hash function (`RealWin`) and two run invariants of the digest requests. -/
theorem blind_experiment_closed' (hH1 : H1Cut) (hPH : PerHash) (hR : RoutedGame) (hB : BridgeB) (hLP : LogPerm)
    (hVH : AssemblyTerminal.VirtualHash) (hRW : RealWin) (hDR : DigestRequests)
    (hRD : AssemblyTerminal.RequestsDigest) : ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  blind_experiment_closed hH1 hPH hR hB hLP (AssemblyTerminal.terminalStep_of hVH hRW hDR hRD)

/-- **`Skeleton.blind_experiment` for E7, under the thirteen leaf statements.**
Hop H1: `H1Cut`. One hash function: `PerOpHonest`, `PerHash`. Routing: `RoutedGame`, `LogPerm`. Private tables to
GAME-B's honest law: `BridgeB`. Hop H8: `RealWin`, `DigestRequests`, `RequestsDigest`, `HashBuild`,
`DigestReplay`, `LayerReplay`, `NoEvents`. -/
theorem blind_experiment_leaves (hH1 : H1Cut) (hPO : PerOpHonest) (hPH : PerHash) (hR : RoutedGame)
    (hB : BridgeB) (hLP : LogPerm) (hRW : RealWin) (hDR : DigestRequests)
    (hRD : AssemblyTerminal.RequestsDigest) (hHB : AssemblyReplay.HashBuild) (hDp : DigestReplay)
    (hLp : LayerReplay) (hNE : AssemblyReplay.NoEvents) :
    ∃ E : Skeleton.BlindExperiment, Skeleton.BlindFacts E :=
  blind_experiment_closed' hH1 hPH hR hB hLP (AssemblyReplay.virtualHash_of hHB hDp hLp hPO hNE) hRW hDR hRD

end ShrincsGolfCandidate.BigRung.Sec.Proof

#print axioms ShrincsGolfCandidate.BigRung.Sec.Proof.blind_experiment_leaves
#print axioms ShrincsGolfCandidate.BigRung.Sec.Proof.blind_experiment_closed'
#print axioms ShrincsGolfCandidate.BigRung.Sec.Proof.blind_experiment_proved
#print axioms ShrincsGolfCandidate.BigRung.Sec.Proof.blind_experiment_closed
