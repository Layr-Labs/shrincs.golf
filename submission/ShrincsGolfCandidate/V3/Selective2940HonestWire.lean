import ShrincsGolfCandidate.V3.Selective2940Wire
import ShrincsGolfCandidate.V3.Spec

namespace ShrincsGolfCandidate.V3.Selective2940HonestWire
open ShrincsGolf Requests BgsCode Spec Selective2940
open private extract_word_encodeSig from ShrincsGolfCandidate.V3.Spec
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private theorem v3SignStructF_rand (h : Hash) (sk : SecretKey) (msg : Message) (p : Sig)
    (hp : v3SignStructF h sk msg = some p) :
    p.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := by
  unfold v3SignStructF at hp
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hp
  cases hfc : findFtsCtrF h (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg with
  | none => rw [hfc] at hp; simp at hp
  | some ctrFts =>
    rw [hfc] at hp; dsimp only at hp
    set dec := decodeHMsg (h (reqHMsg ctrFts (saltNode (h (reqPrfMsg (skPrfOf sk) msg))) msg))
    set rBgs := bgsRootF h (skSeedOf sk) (BitVec.ofNat 64 dec.treeIdx.val)
    cases h0 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hp; simp at hp
    | some p0 =>
      rw [h0] at hp; dsimp only at hp
      cases h1 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨1, by decide⟩ p0.2 with
      | none => rw [h1] at hp; simp at hp
      | some p1 =>
        rw [h1] at hp; dsimp only at hp
        cases h2 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨2, by decide⟩ p1.2 with
        | none => rw [h2] at hp; simp at hp
        | some p2 =>
          rw [h2] at hp; dsimp only at hp
          cases h3 : v3SignHtLayerF h (skSeedOf sk) dec.treeIdx.val ⟨3, by decide⟩ p2.2 with
          | none => rw [h3] at hp; simp at hp
          | some p3 =>
            rw [h3] at hp
            simp only [Option.some.injEq] at hp
            exact (congrArg Sig.rand hp).symm

theorem normalized_of_sign (h : Hash) (sk : SecretKey) (msg : Message) (p : Sig)
    (hp : v3SignStructF h sk msg = some p) : normalized (encodeSig p) := by
  have ran : p.rand = saltNode (h (reqPrfMsg (skPrfOf sk) msg)) := v3SignStructF_rand h sk msg p hp
  have word : (encodeSig p).extractLsb' 64 64 = p.rand.2 :=
    (extract_word_encodeSig p ⟨1, by decide⟩).trans rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp (discharger := omega) only [normalized, splitAt, BitVec.getLsbD_extractLsb',
    Nat.zero_add, Bool.true_and, decide_true, BitVec.getLsbD_zero, hi,
    show 112 + i < 128 by omega, show 112 + i < 23464 by omega]
  rw [show ((0 : BitVec 16).getLsbD i) = false from BitVec.getLsbD_zero]
  have eq := congrArg (fun v : BitVec 64 => v.getLsbD (48 + i)) word
  simp (discharger := omega) only [BitVec.getLsbD_extractLsb', show 48 + i < 64 by omega, decide_true,
    Bool.true_and, show 64 + (48 + i) = 112 + i by omega] at eq
  rw [eq, ran]
  simp (discharger := omega) [saltNode, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]

end ShrincsGolfCandidate.V3.Selective2940HonestWire
