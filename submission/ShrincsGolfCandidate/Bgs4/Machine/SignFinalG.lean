import ShrincsGolfCandidate.Bgs4.Machine.SignPackGen
import ShrincsGolfCandidate.Bgs4.Machine.SignProofG

/-!
# Gate carry (`S = 2,880 B`): the pack + halt phase of the gc sign refinement (`SignFinalG.lean`)

`SignFinal.finalGenG : SignProof.FinalGenG (PublicWire.compact ∘ encodeSig ∘ gcStripSig) EncodableFull FINAL_STEPS
FINAL_CYCLES`: `SignPackGen.final_halts` gives the halting run on ANY `NARR` contents and, by `Steps.det`, it is
`SignFinal.final_spec`'s run (buffer `encodeSig (gcStripSig p)`) whenever the signer's full view is `EncodableFull`.
Imports `SignProofG` (for `FinalGenG` / `HtOut`), not `SignProof` (which imports this file).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignFinal

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigCodec
open ShrincsGolfCandidate.Bgs4.Machine.SignPackGen

/-- **Pack + halt phase of the gate-carry signer** (`SignProof.FinalGenG`, `SignProofG`): from
    `call pack_sig` (`0x14a0`) with the trial loop's end state (`R`, the `58` forest nodes, `HtOut`: the HT nodes in
    `NARR` and the reduced counters in `CTRS`), the halting `ecall` is reached after exactly `FINAL_STEPS` steps /
    `FINAL_CYCLES` cycles on ANY node values, and the transmitted buffer is
    `PublicWire.compact (encodeSig (gcStripSig (mkParsedSig …)))` whenever the signer's full view is `EncodableFull`. -/
theorem finalGenG : SignProof.FinalGenG (fun p => PublicWire.compact (encodeSig (gcStripSig p))) EncodableFull
    FINAL_STEPS FINAL_CYCLES := by
  intro s ctrs r fts s1s oths auths hpc ht hsp hR _ hfts hout
  have hctr : ∀ l : Fin D_LAYERS, s.getMem (ctrW l.val) =
      BitVec.ofNat 64 ((mkParsedSig r fts s1s oths auths ctrs).ctrsHt l) := by
    intro l
    have h := (hout.ctr l.val l.isLt).1
    have ha : ADDR_CTRS + BitVec.ofNat 64 (8 * (1 + l.val)) = ctrW l.val := by
      have := l.isLt; unfold D_LAYERS at this
      rcases (show l.val = 0 ∨ l.val = 1 ∨ l.val = 2 ∨ l.val = 3 by omega) with h | h | h | h <;>
        rw [h] <;> decide
    rw [← ha]; exact h
  have hnarr : BgsTree.NarrSigAt s (mkParsedSig r fts s1s oths auths ctrs) :=
    narrSigAt_mkParsedSig hR hfts hout.s1 hout.oth hout.auth
  have hc : CtrsOK (mkParsedSig r fts s1s oths auths ctrs) := fun l =>
    lt_of_lt_of_le (Nat.mod_lt _ (htWireRadix_pos l.val)) (htWireRadix_le l.val)
  obtain ⟨t, hst, hf, h5, h10⟩ := final_halts s hpc _ hc hnarr hctr ht hsp
  refine ⟨t, hst, hf, h5, h10, fun henc => ?_⟩
  obtain ⟨t', hst', _, _, _, hbuf⟩ := final_spec s hpc _ henc hnarr hctr ht hsp
  rw [Steps.det hst hst']; exact hbuf

/-- The pack + halt constants (`1 + PS_STEPS + 2`, `1 + PS_CYCLES + 2`; both `≤ 10^7`). -/
theorem finalG_steps_cycles : FINAL_STEPS = 92409 ∧ FINAL_CYCLES = 113259 := by decide

end ShrincsGolfCandidate.Bgs4.Machine.SignFinal
