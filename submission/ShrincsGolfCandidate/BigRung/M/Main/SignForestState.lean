import ShrincsGolfCandidate.BigRung.M.Main.SignLayersState
import ShrincsGolfCandidate.BigRung.M.Main.SignDigest

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (tailBit tailDw read128)
open ShrincsGolfCandidate.BigRung.Spec
open SignContracts

abbrev treeProg (sk : SecretKey) (d : BitVec 256) (j : Fin FOREST_TREES) :=
  forestProg sk (digestIndex d).toNat j (digestChild d j) (digestRank d j)

abbrev rootAddr (j : ℕ) := BitVec.ofNat 64 (712 + 16*j)

structure PackedTree (s : MachineState) (j : Fin FOREST_TREES) (part : List (BitVec 129) × List (BitVec 128)) : Prop where
  value : ∀ u < CHILD_VALUES, Recorded s (forestValueSlot j u) (forestExtraBit j u) (part.1.getD u 0)
  path : ∀ e < FOREST_HEIGHT, sigSlot s (forestPathSlot j e) = part.2.getD e 0

structure Prefix (H : Hash) (sk : SecretKey) (R : BitVec 128) (n : ℕ) (d : BitVec 256) (done : ℕ)
    (s : MachineState) : Prop where
  rand : sigSlot s 0 = R
  tree : ∀ j : Fin FOREST_TREES, j.val < done → PackedTree s j (eval H (treeProg sk d j)).2
  tail : ∀ b < 256, (b < 117 ∨ 117 + 11*done ≤ b) → tailBit s b = n.testBit b

structure ForestInv (H : Hash) (sk : SecretKey) (R : BitVec 128) (n : ℕ) (d : BitVec 256) (done : ℕ)
    (s : MachineState) : Prop extends Prefix H sk R n d done s where
  sp : s.getReg .x2 = BitVec.ofNat 64 Rv.DATA.base
  fixed : Layers.Fixed sk (digestIndex d).toNat s
  ct : ∀ j : Fin FOREST_TREES, s.getMem (BitVec.ofNat 64 (1288 + 8*j)) = BitVec.ofNat 64 (digestChild d j)
  rho : ∀ j : Fin FOREST_TREES, s.getMem (BitVec.ofNat 64 (1320 + 8*j)) = BitVec.ofNat 64 (digestRank d j)
  pad : ∀ j : Fin 7, s.getMem (BitVec.ofNat 64 (776 + 8*j)) = 0
  fresh : ∀ a : Word, 2064 + 288*done ≤ a.toNat → a.toNat < 5328 → s.getMem a = 0
  root : ∀ j : Fin FOREST_TREES, j.val < done → read128 s (rootAddr j) = (eval H (treeProg sk d j)).1

theorem highCounterBit {n b : ℕ} (hn : n < DIGEST_CUTOFF) (hb : 25 ≤ b) : n.testBit b = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (show n < 2^25 from hn) (Nat.pow_le_pow_right (by decide) hb))

theorem Prefix.layersFresh {H sk R n d s} (p : ForestInv H sk R n d 4 s) (hn : n < DIGEST_CUTOFF) :
    Layers.Fresh 0 s := by
  constructor
  · intro i _ a ha; obtain ⟨hl,hh,_⟩ := Layers.layout i; unfold Layers.Slots InSlots at ha
    exact p.fresh _ (by omega) (by omega)
  · intro i _ b hb; have bound := Layers.bits_lt hb
    obtain ⟨_,_,_,he,hc,_⟩ := Layers.layout i
    have lower := (show ∀ j : Fin LAYERS, 25 ≤ layerCounterBit j by decide) i
    rcases hb with ⟨h0,h1⟩ | ⟨h0,h1⟩
    · rw [p.tail _ bound (Or.inl (by omega)), highCounterBit hn (by omega)]
    · rw [p.tail _ bound (Or.inr (by omega)), highCounterBit hn (by omega)]

end ShrincsGolfCandidate.BigRung.M.Main.SignStart

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignStart.Prefix.layersFresh
