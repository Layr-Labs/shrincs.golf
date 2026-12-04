import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.Compact2941.ShortEvidence
namespace ShrincsGolfCandidate.V3.Selective2940HonestWire
open ShrincsGolf Requests Spec Selective2940 Compact2941
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
set_option exponentiation.threshold 30000

theorem normalized_of_sign (h : Hash) (sk : SecretKey) (m : Message) (s : Sig) (w : Wire.Short)
    (honest : v3SignStructF h sk m=some s) (packed : Wire.pack (encodeSig s)=some w) : normalized w := by
  obtain ⟨_,base⟩:=ShortModel.pack_base s w packed
  have raw : (ShortModel.signature w).rand=s.rand := (congrArg Sig.rand base).trans (baseSig_rand s)
  have dig := (v3_sign_path h sk m s honest).1
  have word : w.extractLsb' 64 64=s.rand.2 := (ShortModel.low w 64 64 (by decide)).symm.trans (congrArg Prod.snd raw)
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  simp (discharger:=omega) only [normalized,splitAt,BitVec.getLsbD_extractLsb',hi,Nat.zero_add,
    decide_true,Bool.true_and,BitVec.getLsbD_zero,show 112+i<128 by omega,show 112+i<23512 by omega]
  rw [show (0 : BitVec 16).getLsbD i=false from BitVec.getLsbD_zero]
  change w.getLsbD (112+i)=false
  have bits:=congrArg (fun v : BitVec 64 => v.getLsbD (48+i)) word
  simp (discharger:=omega) only [BitVec.getLsbD_extractLsb',show 48+i<64 by omega,decide_true,
    Bool.true_and,show 64+(48+i)=112+i by omega] at bits
  rw [bits,dig]
  simp (discharger:=omega) [saltNode,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_shiftLeft]

end ShrincsGolfCandidate.V3.Selective2940HonestWire
