import ShrincsGolfCandidate.BigRung.M.Sig.SignWords
import ShrincsGolfCandidate.BigRung.M.Sig.Ext

namespace ShrincsGolfCandidate.BigRung.M.Sig

open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.BigRung.Rv
open Spec (SigFlat SigParts frozen FOREST_TREES FOREST_HEIGHT CHILD_VALUES LAYERS layer)

theorem padding_bits (s : MachineState) : tailDw s 3 >>> 62 = 0 ↔ tailBit s 254 = false ∧ tailBit s 255 = false := by
  change tailDw s 3 >>> 62 = 0#64 ↔ (tailDw s 3).getLsbD 62 = false ∧ (tailDw s 3).getLsbD 63 = false
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] using congrArg (fun v : Word => v.getLsbD 0) h,
      by simpa only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] using congrArg (fun v : Word => v.getLsbD 1) h⟩
  · rintro ⟨h62, h63⟩; apply BitVec.eq_of_getLsbD_eq; intro j _
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
    by_cases h0 : j = 0
    · subst j; exact h62
    by_cases h1 : j = 1
    · subst j; exact h63
    exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem signOutput_pack_iff (s : MachineState) (flat : SigFlat) :
    signOutput s = Spec.pack flat ↔ tailDw s 3 >>> 62 = 0 ∧ Fields s flat := by
  have words := signOutput_words s
  constructor
  · intro he
    have hu : Spec.unpack (signOutput s) = some flat := he ▸ Spec.unpack_pack flat
    exact ⟨words.padding_ok.mpr (by rw [hu]; rfl), words.fields hu⟩
  · rintro ⟨pad, fields⟩
    obtain ⟨actual, hu⟩ := Option.isSome_iff_exists.mp (words.padding_ok.mp pad)
    have same := partsOf_injective ((words.fields hu).parts.symm.trans fields.parts)
    exact same ▸ (Spec.pack_of_unpack hu).symm

theorem signOutput_pack (s : MachineState) (flat : SigFlat) (fields : Fields s flat)
    (pad254 : tailBit s 254 = false) (pad255 : tailBit s 255 = false) :
    readOutput Image.submission.sizes Image.submission.layout .sign s = Spec.pack flat :=
  (signOutput_pack_iff s flat).2 ⟨(padding_bits s).2 ⟨pad254, pad255⟩, fields⟩

private theorem getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (j : Fin n) (fallback : α) :
    (List.ofFn f).getD j.val fallback = f j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dif_pos, Option.getD_some]

theorem partsOf_wellFormed (flat : SigFlat) : Spec.SigWellFormed frozen (Spec.partsOf flat) := by
  have dims : ∀ i : Fin LAYERS, (frozen.layer i).l = (layer i).chains ∧
      (frozen.layer i).h = (layer i).height ∧ (frozen.layer i).ctrBits = (layer i).counterBits := by decide
  refine ⟨Spec.bitField_lt _ _ _, List.length_ofFn, ?_, List.length_ofFn, ?_, List.length_ofFn, ?_⟩
  · intro k hk; let i : Fin LAYERS := ⟨k, hk⟩
    change (List.ofFn (Spec.layerCounter flat)).getD i.val 0 < 2 ^ (frozen.layer i).ctrBits
    rw [getD_ofFn, (dims i).2.2]; exact Spec.bitField_lt _ _ _
  · intro k hk; let t : Fin FOREST_TREES := ⟨k, hk⟩
    dsimp only [Spec.partsOf]; rw [getD_ofFn _ t]
    exact ⟨List.length_ofFn, List.length_ofFn⟩
  · intro k hk; let i : Fin LAYERS := ⟨k, hk⟩
    dsimp only [Spec.partsOf]; rw [getD_ofFn _ i, (dims i).1, (dims i).2.1]
    exact ⟨List.length_ofFn, List.length_ofFn⟩

theorem encode_partsOf (flat : SigFlat) : Spec.encodeSig frozen (Spec.partsOf flat) = Spec.pack flat := by
  obtain ⟨actual, encoded, _, parts⟩ := Spec.encodeSig_bridge (Spec.partsOf flat) (partsOf_wellFormed flat)
  rw [encoded, partsOf_injective parts]

theorem signOutput_encode (s : MachineState) (p : SigParts) (written : memoryParts s = p)
    (pad : tailDw s 3 >>> 62 = 0) :
    readOutput Image.submission.sizes Image.submission.layout .sign s = Spec.encodeSig frozen p := by
  have words := signOutput_words s
  obtain ⟨flat, hu⟩ := Option.isSome_iff_exists.mp (words.padding_ok.mp pad)
  rw [← written, (words.fields hu).parts, encode_partsOf]; exact (Spec.pack_of_unpack hu).symm

theorem sign_run_output (H : Hash) (sk : SecretKey) (msg : Message) (p : SigParts) :
    let result := Spec.eval H (Riscv.execute (Image.submission.image .sign) CYCLE_LIMIT (signInitial sk msg))
    result.exit = .success → memoryParts result.state = p → tailDw result.state 3 >>> 62 = 0 →
      (Spec.eval H (Image.submission.run .sign (sk, msg))).output = some (Spec.encodeSig frozen p) := by
  intro result ok written pad
  have encoded := signOutput_encode result.state p written pad
  let execute := Riscv.execute (Image.submission.image .sign) CYCLE_LIMIT (signInitial sk msg)
  let finish (e : Riscv.Execution) : OracleComp HashSpec (RunResult SignatureBytes) :=
    pure ⟨if e.exit = .success then some (signOutput e.state) else none, e.cycles, e.compressions⟩
  change (evalWithAnswerFn H (execute >>= finish)).output = _
  rw [evalWithAnswerFn_bind H execute finish]
  change (if result.exit = .success then some (signOutput result.state) else none) = _
  rw [if_pos ok]; exact congrArg some encoded

theorem sign_program_agreement (H : Hash) (sk : SecretKey) (msg : Message) (p : SigParts)
    (specSuccess : Spec.eval H (Spec.sign frozen sk msg) = some (Spec.encodeSig frozen p)) :
    let result := Spec.eval H (Riscv.execute (Image.submission.image .sign) CYCLE_LIMIT (signInitial sk msg))
    result.exit = .success → memoryParts result.state = p → tailDw result.state 3 >>> 62 = 0 →
      (Spec.eval H (Image.submission.run .sign (sk, msg))).output = Spec.eval H (Skeleton.Spec.program .sign (sk, msg)) := by
  intro result ok written pad
  exact (sign_run_output H sk msg p ok written pad).trans specSuccess.symm

end ShrincsGolfCandidate.BigRung.M.Sig

#print axioms ShrincsGolfCandidate.BigRung.M.Sig.signOutput_pack_iff
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.signOutput_pack
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.encode_partsOf
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.signOutput_encode
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.sign_run_output
#print axioms ShrincsGolfCandidate.BigRung.M.Sig.sign_program_agreement
