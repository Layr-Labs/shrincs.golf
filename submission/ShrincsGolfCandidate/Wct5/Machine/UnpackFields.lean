import ShrincsGolfCandidate.Wct5.Machine.GridRegisterBits
import ShrincsGolfCandidate.Wct5.Machine.GridOutputBytes
import ShrincsGolfCandidate.Wct5.R117SignatureCodec

namespace ShrincsGolfCandidate.Wct5.Machine.UnpackFields
open GridWords
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem parsed (b : R117SignatureCodec.PublicWire) (p : Scheme.ParsedSig)
    (hd : Scheme.decodeSig b = some p) : p = Scheme.parsedAt b := by
  by_cases valid : R117CounterCodec.validHigh (R117SignatureCodec.publicHigh b)
  · rw [Scheme.decodeSig_of_valid _ valid] at hd
    exact (Option.some.inj hd).symm
  · rw [(Scheme.decodeSig_eq_none_iff _).2 valid] at hd; contradiction

theorem ctrFts (b : GroupedWire.Short) (a m n : W)
    (ha : a = b.extractLsb' 27456 64) (hm : m = b.extractLsb' 27520 64)
    (hn : n.extractLsb' 0 8 = b.extractLsb' 27584 8) (p : Scheme.ParsedSig)
    (hd : Scheme.decodeSig (baseWire b) = some p) :
    (legacy0 a m n).extractLsb' 20 28 = p.ctrFts := by
  rw [parsed (baseWire b) p hd]
  change _ = R117CounterCodec.ftsFrom _ _
  rw [← wireHigh_eq_public b m n hm hn,(public_lows b a m ha hm).1,forest_parts,legacy0,short_fhi,raw_f]

theorem ctrHt (b : GroupedWire.Short) (a m n : W)
    (ha : a = b.extractLsb' 27456 64) (hm : m = b.extractLsb' 27520 64)
    (hn : n.extractLsb' 0 8 = b.extractLsb' 27584 8) (p : Scheme.ParsedSig)
    (hd : Scheme.decodeSig (baseWire b) = some p) (l : Fin 5) (j : Nat) (hj : j < 3) :
    let v := 6 + 3*l.val + j
    (if v<8 then legacy0 a m n else if v<16 then legacy1 a m n else legacy2 a m n).extractLsb' (8*(v%8)) 8 =
    (p.ctrsHt l).extractLsb' (8*j) 8 := by
  dsimp only
  rw [parsed (baseWire b) p hd]
  change _ = (R117CounterCodec.htFrom _ _ l).extractLsb' (8*j) 8
  rw [← wireHigh_eq_public b m n hm hn,(public_lows b a m ha hm).2,ht_parts,legacy0,legacy1,legacy2,short_fhi]
  exact raw_h a m n _ (gap (wireHigh m n)) l j hj

end ShrincsGolfCandidate.Wct5.Machine.UnpackFields
