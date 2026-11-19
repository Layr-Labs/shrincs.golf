import ShrincsGolfCandidate.ShrincsKeygenTreeRefinement
import ShrincsGolfCandidate.ShrincsKeygenReferenceRoot
import ShrincsGolfCandidate.ShrincsKeygenInput
/-! End-to-end output correctness of the compiled key-generation program. -/
namespace ShrincsGolfCandidate.ShrincsKeygenRefinement
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsKeygenWotsEndpoints (seed)
open ShrincsKeygenTreeIndices (baseAddress)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem entry_seed (sk : SecretKey) :
    seed (ShrincsKeygenEntry.setup.res.toState (ShrincsKeygenInput.loaded sk)) =
      ShrincsCompact.secretSeed sk := by
  unfold seed
  rw [ShrincsKeygenTreeInput.entry_input _ 136#64 (by decide),
    ShrincsKeygenTreeInput.entry_input _ 128#64 (by decide)]
  exact ShrincsKeygenInput.secret_seed sk

theorem terminal_node (hash : Hash) (sk : SecretKey) :
    ShrincsBytes.unpack ((ShrincsKeygenTerminal.tree hash (ShrincsKeygenInput.loaded sk)).getReg .x11 ++
      (ShrincsKeygenTerminal.tree hash (ShrincsKeygenInput.loaded sk)).getReg .x10) =
      SLHDSA.xmssRoot (ShrincsWotsSecurity.rawPrimitives hash) (ShrincsCompact.secretSeed sk)
        ShrincsMachine.publicSeed baseAddress := by
  have h := ShrincsKeygenTreeRefinement.tree_node hash 9 (by decide)
    (ShrincsKeygenEntry.setup.res.toState (ShrincsKeygenInput.loaded sk)) 0 (by decide) rfl
  rw [entry_seed, ShrincsKeygenTreeRefinement.reference_node] at h
  rw [SLHDSA.xmssRoot_eq_node]
  exact h

theorem terminal_bytes (hash : Hash) (sk : SecretKey) :
    (ShrincsKeygenTerminal.tree hash (ShrincsKeygenInput.loaded sk)).getReg .x11 ++
      (ShrincsKeygenTerminal.tree hash (ShrincsKeygenInput.loaded sk)).getReg .x10 =
      ShrincsBytes.pack (SLHDSA.xmssRoot (ShrincsWotsSecurity.rawPrimitives hash)
        (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed baseAddress) := by
  have h := congrArg ShrincsBytes.pack (terminal_node hash sk)
  rw [ShrincsBytes.pack_unpack] at h
  exact h

/-- The actual compiled key-generation output agrees with the functional program
for every secret key and deterministic hash function. -/
theorem keygen_output (hash : Hash) (sk : SecretKey) :
    (evalWithAnswerFn hash (ShrincsMachine.submission.run .keygen sk)).output =
      evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed .keygen sk) := by
  have href : evalWithAnswerFn hash (ShrincsContract.program ShrincsMachine.publicSeed .keygen sk) =
      some (ShrincsBytes.pack (SLHDSA.xmssRoot (ShrincsWotsSecurity.rawPrimitives hash)
        (ShrincsCompact.secretSeed sk) ShrincsMachine.publicSeed baseAddress)) :=
    (ShrincsContract.keygen_output hash ShrincsMachine.publicSeed sk).trans
      (congrArg some (ShrincsKeygenReferenceRoot.keygen_root hash ShrincsMachine.publicSeed sk))
  rw [ShrincsKeygenOutput.keygen_output, href]
  exact congrArg some (terminal_bytes hash sk)
end ShrincsGolfCandidate.ShrincsKeygenRefinement
#print axioms ShrincsGolfCandidate.ShrincsKeygenRefinement.keygen_output
