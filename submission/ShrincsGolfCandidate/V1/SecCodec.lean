import ShrincsGolfCandidate.V1.Spec

namespace ShrincsGolfCandidate.V1.SecCodec

open ShrincsGolf Requests Spec

set_option linter.style.haveILetI false

private def forsFields : ForsTreeSig ≃ Node × (Fin 16 → Node) where
  toFun s := (s.skLeaf, s.auth)
  invFun x := ⟨x.1, x.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; cases x; rfl

private def layerFields : LayerSig ≃ (Fin 22 → Node) × (Fin 8 → Node) × BitVec 16 where
  toFun s := (s.wots, s.auth, s.ctr)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; rfl

private def signatureFields :
    Sig ≃ Node × (Fin 9 → Node × (Fin 16 → Node)) ×
      (Fin 5 → (Fin 22 → Node) × (Fin 8 → Node) × BitVec 16) where
  toFun s := (s.rand, fun k => forsFields (s.fors k), fun l => layerFields (s.layers l))
  invFun x := ⟨x.1, fun k => forsFields.symm (x.2.1 k), fun l => layerFields.symm (x.2.2 l)⟩
  left_inv := by
    intro x
    cases x
    simp only [Equiv.symm_apply_apply]
  right_inv := by intro x; simp only [Equiv.apply_symm_apply, Prod.eta]

private theorem inverse_of_injective_of_card {α β : Type} [Fintype α] [Fintype β]
    (encode : α → β) (decode : β → α) (left : Function.LeftInverse decode encode)
    (card : Fintype.card α = Fintype.card β) : Function.RightInverse decode encode := by
  intro b
  let e := Fintype.equivOfCardEq card
  have surj : Function.Surjective (e.symm ∘ encode) :=
    Finite.injective_iff_surjective.mp (e.symm.injective.comp left.injective)
  obtain ⟨a, ha⟩ := surj (e.symm b)
  have he : encode a = b := e.symm.injective ha
  rw [← he, left]

private theorem bitvec_card (width : Nat) : Fintype.card (BitVec width) = 2 ^ width := by
  let e : BitVec width ≃ Fin (2 ^ width) :=
    ⟨BitVec.toFin, BitVec.ofFin, by intro x; cases x; rfl, by intro x; rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fin]

theorem encodeSig_decodeSig (wire : Bytes 4874) : encodeSig (decodeSig wire) = wire := by
  letI : Fintype Sig := Fintype.ofEquiv _ signatureFields.symm
  have card : Fintype.card Sig = Fintype.card (Bytes 4874) := by
    rw [Fintype.card_congr signatureFields]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, bitvec_card,
      ← pow_add, ← pow_mul]
  exact inverse_of_injective_of_card encodeSig decodeSig decodeSig_encodeSig card wire

private def compressionNode (q : Query) (j : Nat) : Node :=
  (q.2.extractLsb' (64 * (2 + 2 * j)) 64, q.2.extractLsb' (64 * (3 + 2 * j)) 64)

private theorem compressionNode_qBlock3 (w0 w1 : BitVec 64) (xs : Fin 9 → Node)
    (j : Fin 9) : compressionNode (qBlock3 w0 w1 xs) j.val = xs j := by
  let words (i : Fin 24) : BitVec 64 :=
    if i.val = 0 then w0
    else if i.val = 1 then w1
    else if hj : i.val < 20 then
      let k : Fin 9 := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (xs k).1 else (xs k).2
    else 0#64
  have hj := j.isLt
  let a : Fin 24 := ⟨2 + 2 * j.val, by omega⟩
  let b : Fin 24 := ⟨3 + 2 * j.val, by omega⟩
  change (unpackWord (packWords 24 words) a, unpackWord (packWords 24 words) b) = xs j
  rw [unpackWord_packWords, unpackWord_packWords]
  have aa : a.val ≠ 0 ∧ a.val ≠ 1 ∧ a.val < 20 ∧ (a.val - 2) % 2 = 0 ∧
      (a.val - 2) / 2 = j.val := by dsimp [a]; omega
  have bb : b.val ≠ 0 ∧ b.val ≠ 1 ∧ b.val < 20 ∧ (b.val - 2) % 2 ≠ 0 ∧
      (b.val - 2) / 2 = j.val := by dsimp [b]; omega
  obtain ⟨a0, a1, alt, ap, ai⟩ := aa
  obtain ⟨b0, b1, blt, bp, bi⟩ := bb
  have heA : (⟨(a.val - 2) / 2, by omega⟩ : Fin 9) = j := Fin.ext ai
  have heB : (⟨(b.val - 2) / 2, by omega⟩ : Fin 9) = j := Fin.ext bi
  simp only [words, a0, a1, alt, ap, b0, b1, blt, bp, heA, heB, if_true, if_false,
    dite_true]

private theorem compressionNode_qBlock6 (w0 w1 : BitVec 64) (xs : Fin 22 → Node)
    (j : Fin 22) : compressionNode (qBlock6 w0 w1 xs) j.val = xs j := by
  let words (i : Fin 48) : BitVec 64 :=
    if i.val = 0 then w0
    else if i.val = 1 then w1
    else if hj : i.val < 46 then
      let k : Fin 22 := ⟨(i.val - 2) / 2, by omega⟩
      if (i.val - 2) % 2 = 0 then (xs k).1 else (xs k).2
    else 0#64
  have hj := j.isLt
  let a : Fin 48 := ⟨2 + 2 * j.val, by omega⟩
  let b : Fin 48 := ⟨3 + 2 * j.val, by omega⟩
  change (unpackWord (packWords 48 words) a, unpackWord (packWords 48 words) b) = xs j
  rw [unpackWord_packWords, unpackWord_packWords]
  have aa : a.val ≠ 0 ∧ a.val ≠ 1 ∧ a.val < 46 ∧ (a.val - 2) % 2 = 0 ∧
      (a.val - 2) / 2 = j.val := by dsimp [a]; omega
  have bb : b.val ≠ 0 ∧ b.val ≠ 1 ∧ b.val < 46 ∧ (b.val - 2) % 2 ≠ 0 ∧
      (b.val - 2) / 2 = j.val := by dsimp [b]; omega
  obtain ⟨a0, a1, alt, ap, ai⟩ := aa
  obtain ⟨b0, b1, blt, bp, bi⟩ := bb
  have heA : (⟨(a.val - 2) / 2, by omega⟩ : Fin 22) = j := Fin.ext ai
  have heB : (⟨(b.val - 2) / 2, by omega⟩ : Fin 22) = j := Fin.ext bi
  simp only [words, a0, a1, alt, ap, b0, b1, blt, bp, heA, heB, if_true, if_false,
    dite_true]

theorem forsCompress_payload_injective (tree : BitVec 64) :
    Function.Injective (reqForsCompress tree) := by
  intro xs ys he
  funext j
  have hj := congrArg (fun q => compressionNode q j.val) he
  simpa only [reqForsCompress, compressionNode_qBlock3] using hj

theorem wotsCompress_payload_injective (layer leaf : Nat) (tree : BitVec 64) :
    Function.Injective (reqWotsCompress layer leaf tree) := by
  intro xs ys he
  funext j
  have hj := congrArg (fun q => compressionNode q j.val) he
  simpa only [reqWotsCompress, compressionNode_qBlock6] using hj

end ShrincsGolfCandidate.V1.SecCodec
