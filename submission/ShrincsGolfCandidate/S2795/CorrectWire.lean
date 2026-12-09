import ShrincsGolfCandidate.S2795.CorrectSign
import ShrincsGolfCandidate.S2795.CodecProof

/-!
# Correctness: ranges and wire layout (`CorrectWire.lean`)

Every value of a signature is in the range of its slot, and the verifier finds each value where the signer put it.
-/

namespace ShrincsGolfCandidate.S2795.Correct

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Red

/-! ### Ranges -/

theorem in_zero (e : Nat) (a : BitVec 256) : InMerkle 0 (merkleNodeOf e a) := lt_of_lt_of_le (inMerkle_merkleNodeOf e a) (merkleRadix_le e)
theorem zero_in (e : Nat) : InMerkle e 0 := Nat.mul_pos (mHi_pos e) (Nat.two_pow_pos _)
theorem zero_chain : InChain 0 := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
theorem chain_step1 {x : Node} (hx : InChain x) : InStep1 x := lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by decide))

section
variable (v : CircuitVals)

theorem htVal_in0 (l : Fin 4) (tree : TreeN l.val) (k i : Nat) : InMerkle 0 (htVal v l tree k i) := by
  unfold htVal
  split_ifs with hk
  · rcases k with _ | k
    · exact in_zero _ _
    · simp only [htNode]; split_ifs
      · exact in_zero _ _
      · exact in_zero _ _
  · exact zero_in 0

/-- Heights 0 and 1 hold the lowest path node of a layer; in layer 3 they are all doubled. -/
theorem htVal_inA (l : Fin 4) (tree : TreeN l.val) {k : Nat} (i : Nat) (hk1 : k ≤ 1) :
    InMerkle (htLeafExtra l.val) (htVal v l tree k i) := by
  by_cases h3 : l.val = 3
  · have e : htLeafExtra l.val = 1 := if_pos h3
    have he : htNodeExtra l.val 0 = 1 := by rw [h3]; decide
    rw [e]
    unfold htVal
    split_ifs with hk
    · rcases k with _ | k
      · change InMerkle 1 (merkleNodeOf (htLeafExtra l.val) _)
        rw [e]; exact inMerkle_merkleNodeOf 1 _
      · obtain rfl : k = 0 := by omega
        simp only [htNode]; split_ifs
        · change InMerkle 1 (merkleNodeOf (htNodeExtra l.val 0) _)
          rw [he]; exact inMerkle_merkleNodeOf 1 _
        · change InMerkle 1 (merkleNodeOf (htLeafExtra l.val) _)
          rw [e]; exact inMerkle_merkleNodeOf 1 _
    · exact zero_in 1
  · have e : htLeafExtra l.val = 0 := if_neg h3
    rw [e]; exact htVal_in0 v l tree k i

/-- The top `htDbl l` heights below the root are doubled nodes. -/
theorem htVal_in1 (l : Fin 4) (tree : TreeN l.val) {k : Nat} (i : Nat) (h1 : k < htHeight l.val) (h2 : htHeight l.val ≤ k + htDbl l.val) :
    InMerkle 1 (htVal v l tree k i) := by
  have hd : ∀ l < 4, htDbl l < htHeight l ∧ (htHeight l ≤ 1 + htDbl l → htN l = htDeep l) := by decide
  obtain ⟨d1, d2⟩ := hd l.val l.isLt
  unfold htVal
  split_ifs with hk
  · rcases k with _ | k
    · omega
    · have he : htNodeExtra l.val k = 1 := if_pos (by omega)
      have hc : i < htCalls l.val k := by
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · have := hk.2
          rw [htWidth_one, d2 (by omega), Nat.sub_self, Nat.add_zero] at this
          exact this
        · rw [← htWidth_succ (by omega)]; exact hk.2
      simp only [htNode, dif_pos hc]
      have := inMerkle_merkleNodeOf (htNodeExtra l.val k) (v.av (.htH l tree ⟨k, hk.1⟩ ⟨i, hc⟩))
      rw [he] at this
      change InMerkle 1 (merkleNodeOf (htNodeExtra l.val k) _)
      rw [he]; exact this
  · exact zero_in 1

theorem ownerVal_in (pos : PosN) (k i : Nat) : InMerkle 1 (ownerVal v pos k i) := by
  unfold ownerVal
  split_ifs
  · rcases k with _ | k
    · exact inMerkle_merkleNodeOf 1 _
    · exact inMerkle_merkleNodeOf 1 _
  · exact zero_in 1

theorem edgeVal_in (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i st : Nat) : InChain (edgeVal v pos r ow d i st) := by
  unfold edgeVal
  split_ifs
  · rcases st with _ | st
    · unfold edgeLabel; split_ifs
      · exact inChain_chainNodeOf _
      · exact inChain_chainNodeOf _
      · change InChain ((if r.val = 0 ∧ d.val + 1 = 0 then merkleNodeOf 1 else chainNodeOf) _)
        rw [if_neg (fun h => Nat.succ_ne_zero _ h.2)]; exact inChain_chainNodeOf _
    · exact inChain_chainNodeOf _
  · exact zero_chain

theorem edgeOut_in (pos : PosN) (r o lf : Nat) (ds : List Nat) (d : Nat) : InChain (edgeOut v pos r o lf ds d) := by
  unfold edgeOut; split_ifs
  · exact edgeVal_in v _ _ _ _ _ _
  · exact zero_chain

theorem seed_in (x : BitVec 128) : InStep1 (seedNode x) := by
  unfold InStep1 seedNode
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (x.isLt.trans (by decide))]
  exact x.isLt.trans (by decide)

theorem guardVal_in (pos : PosN) (o x st : Nat) : InStep1 (guardVal v pos o x st) := by
  unfold guardVal
  split_ifs
  · rcases st with _ | st
    · exact seed_in _
    · change InStep1 ((if st = 0 then step1NodeOf else chainNodeOf) _)
      split_ifs
      · exact inStep1_step1NodeOf _
      · exact chain_step1 (inChain_chainNodeOf _)
  · exact chain_step1 zero_chain

end

theorem label_in {v : CircuitVals} (hst : ∀ c, InChain (v.st c)) (l : Fin 4) (tree : TreeN l.val) (lf : Fin (htN l.val)) (c : Fin (htL l.val)) :
    ∀ st hs, InChain (labelNode v (chainLabel l tree lf c st hs))
  | 0, _ => hst _
  | _ + 1, _ => inChain_chainNodeOf _

theorem opened_in {v : CircuitVals} (hst : ∀ c, InChain (v.st c)) (l : Fin 4) (tree : TreeN l.val) (ds : List Nat) (lf : Nat) :
    ∀ x ∈ openedVal v l tree ds lf, InChain x := by
  intro x hx
  unfold openedVal at hx
  split_ifs at hx
  · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
    exact label_in hst _ _ _ _ _ _
  · cases hx

theorem opened_length (v : CircuitVals) (l : Fin 4) (tree : TreeN l.val) (ds : List Nat) {lf : Nat} (hf : lf < htN l.val) :
    (openedVal v l tree ds lf).length = htL l.val := by
  unfold openedVal openedAt; rw [dif_pos hf, List.length_map, List.length_finRange]

/-! ### Carried nodes -/

theorem strip_join {T : Nat} (x : Node) {R : Nat} (hx : x.toNat < R) : (if x.toNat / T * T + x.toNat % T < R then
    some (BitVec.ofNat 129 (x.toNat / T * T + x.toNat % T)) else none) = some x := by
  rw [Nat.div_add_mod', if_pos hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem auth0_join (l : Nat) {x : Node} (hx : InMerkle (htLeafExtra l) x) : auth0Join l (auth0Strip l x).1 (auth0Strip l x).2 = some x :=
  strip_join (R := auth0Radix l) x (by rw [auth0Radix_eq]; exact hx)
theorem authTop_join {x : Node} (hx : InMerkle 1 x) : authTopJoin (authTopStrip x).1 (authTopStrip x).2 = some x := strip_join x hx

theorem auth0_rem {l : Nat} (hl : l < 4) {x : Node} (hx : InMerkle (htLeafExtra l) x) : (auth0Strip l x).1 < htAuth0HiRadix l * 2 ^ 104 := by
  have h : ∀ l < 4, MERKLE_RADIX (htLeafExtra l) ≤ htCarryT l * (htAuth0HiRadix l * 2 ^ 104) := by decide +kernel
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx (h l hl))
theorem authTop_rem {x : Node} (hx : InMerkle 1 x) : (authTopStrip x).1 < AUTH_TOP_HI_RADIX * 2 ^ 104 := by
  have h : MERKLE_RADIX 1 ≤ HMSG_T * (AUTH_TOP_HI_RADIX * 2 ^ 104) := by decide +kernel
  exact Nat.div_lt_of_lt_mul (lt_of_lt_of_le hx h)

/-! ### Lists -/

theorem getD_in {P : Node → Prop} (h0 : P 0) {L : List Node} (h : ∀ x ∈ L, P x) (i : Nat) : P (L.getD i 0) := by
  by_cases hi : i < L.length
  · rw [getD_lt L hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact h0

theorem getD_left {A B : List Node} {i : Nat} (h : i < A.length) : (A ++ B).getD i 0 = A.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]
theorem getD_right {A B : List Node} {n i j : Nat} (hA : A.length = n) (h : i = n + j) : (A ++ B).getD i 0 = B.getD j 0 := by
  subst hA; subst h
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

/-- Block `l` of four blocks behind `E`. -/
theorem block_getD (E R : List Node) (c : Nat → List Node) (off len : Nat → Nat) (h0 : E.length = off 0) (hs : ∀ l < 4, off (l + 1) = off l + len l)
    (hc : ∀ l < 4, (c l).length = len l) {l : Nat} (hl : l < 4) {j : Nat} (hj : j < len l) :
    (E ++ c 0 ++ c 1 ++ c 2 ++ c 3 ++ R).getD (off l + j) 0 = (c l).getD j 0 := by
  have s0 := hs 0 (by decide); have s1 := hs 1 (by decide); have s2 := hs 2 (by decide); have s3 := hs 3 (by decide)
  have c0 := hc 0 (by decide); have c1 := hc 1 (by decide); have c2 := hc 2 (by decide); have c3 := hc 3 (by decide)
  simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1 s2 s3
  interval_cases l
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, getD_right h0 rfl, getD_left (by omega)]
  · rw [List.append_assoc, List.append_assoc, List.append_assoc, getD_right (n := off 1) (by simp only [List.length_append]; omega) rfl, getD_left (by omega)]
  · rw [List.append_assoc, List.append_assoc, getD_right (n := off 2) (by simp only [List.length_append]; omega) rfl, getD_left (by omega)]
  · rw [List.append_assoc, getD_right (n := off 3) (by simp only [List.length_append]; omega) rfl, getD_left (by omega)]

theorem drop_map_range {α : Type} (F : Nat → α) (a b : Nat) : ((List.range (a + b)).map F).drop a = (List.range b).map fun j => F (a + j) := by
  rw [List.range_add, List.map_append, List.drop_left' (by rw [List.length_map, List.length_range]), List.map_map]; rfl

theorem singles_eq (F : Nat → Node) (l m : Nat) : singles l ((List.range (m + htDbl l + 1)).map F) = (List.range m).map fun j => F (1 + j) := by
  unfold singles
  rw [List.length_map, List.length_range, show m + htDbl l + 1 - 1 - htDbl l = m by omega, show m + htDbl l + 1 = 1 + (m + htDbl l) by omega, drop_map_range,
    List.range_add, List.map_append, List.take_left' (by rw [List.length_map, List.length_range])]
theorem doubles_eq (F : Nat → Node) (l m : Nat) : doubles l ((List.range (m + htDbl l + 1)).map F) = (List.range (htDbl l)).map fun j => F (1 + m + j) := by
  unfold doubles
  rw [List.length_map, List.length_range, show m + htDbl l + 1 - htDbl l = 1 + m by omega, show m + htDbl l + 1 = 1 + m + htDbl l by omega, drop_map_range]

end ShrincsGolfCandidate.S2795.Correct
