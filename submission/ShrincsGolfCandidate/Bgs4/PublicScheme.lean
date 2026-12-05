import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Programs on the transmitted format (`2,895 B`, digest carry)

`publicProgram` is `Scheme.idealProgram` behind the wire transform of `PublicWire`: the signer's wire is
compacted, a received signature is widened before verification. Key generation is unchanged. The transform
makes no hash calls, so evaluation, compression blocks and oracle calls are those of the ideal programs.

The four deleted wire bytes are the carried bits of the level-0 authentication nodes (`auth0_bit`: bit
`carryOff l + t` of `(htAuthOf p l).getD 0 0` is wire bit `8 · holeByte l + t` of `encodeSig p`). Hence
* `encodeSig_normalized`: a wire view whose four carry targets are zero encodes to a normalized wire;
* `sign_normalized`: every signature the ideal signer returns is normalized (the verifier's zero-bits check,
  `verifyHtLoop_carry`, passes on honest signatures by `honest_correct`), so widening a compacted honest
  signature returns it;
* `decodeSig_widen_carry`: on a widened signature the verifier's zero-bits check always passes.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicScheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.PublicWire

/-- The three programs on the transmitted signature format. -/
def publicProgram : (p : Program) → Input pubSizes p → OracleComp HashSpec (Option (Output pubSizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => (Option.map compact) <$> signIdeal input
  | .verify, (msg, pk, w) => verifyIdeal (msg, pk, widen w)

/-! ### The carried bytes on the wire -/

/-- Wire byte holding the carried bits of hypertree layer `l`. -/
def holeByte : Nat → Nat
  | 0 => 2340
  | 1 => 2476
  | 2 => 2612
  | _ => 2763

theorem holeByte_lt (l : Nat) : holeByte l < 2899 := by
  unfold holeByte; split <;> omega

theorem isHole_holeByte (l : Nat) (hl : l < D_LAYERS) : isHole (holeByte l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp [isHole, holeByte]

theorem isHole_cases {k : Nat} (h : isHole k) : ∃ l, l < D_LAYERS ∧ k = holeByte l := by
  rcases h with h | h | h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩
  · exact ⟨2, by decide, h⟩
  · exact ⟨3, by decide, h⟩

/-- `8 · holeByte l + t = BIT_MERKLE_LO + MERKLE_WIRE_LO · htAuthBase l + (carryOff l + t)`. -/
theorem holeByte_bit (l : Nat) (hl : l < D_LAYERS) (t : Nat) :
    8 * holeByte l + t = 18351 + 121 * htAuthBase l + (carryOff l + t) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [holeByte, htAuthBase, carryOff] <;> omega

theorem htAuthBase_lt (l : Nat) (hl : l < D_LAYERS) : htAuthBase l < MERKLE_SLOTS := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem carryOff_le (l : Nat) : carryOff l + 8 ≤ 121 := by
  rcases carryOff_cases l with h | h | h | h <;> omega

/-- The carried value is zero iff its eight bits are. -/
theorem carryTarget_eq_zero_iff (l : Nat) (n : Node) :
    carryTarget l n = 0 ↔ ∀ t < 8, n.getLsbD (carryOff l + t) = false := by
  unfold carryTarget CARRY_BITS
  constructor
  · intro h t ht
    have := congrArg (fun x => Nat.testBit x t) h
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit, ht, decide_true,
      Bool.true_and] at this
    rw [← BitVec.testBit_toNat, Nat.add_comm]; exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.zero_testBit]
    by_cases ht : t < 8
    · rw [decide_eq_true ht, Bool.true_and, Nat.add_comm, BitVec.testBit_toNat]; exact h t ht
    · simp [ht]

/-- Merkle slot `k` bit `j < 121` is wire bit `18351 + 121 k + j` (the encoder's view). -/
theorem sigBit_merkle (p : ParsedSig) (k : Nat) (hk : k < MERKLE_SLOTS) (j : Nat) (hj : j < 121) :
    sigBit p (18351 + 121 * k + j) = (p.merkle ⟨k, hk⟩).getLsbD j := by
  have hk' : k < 40 := hk
  have e1 : (18351 + 121 * k + j - 18351) / 121 = k := by omega
  have e2 : (18351 + 121 * k + j - 18351) % 121 = j := by omega
  unfold sigBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [e1, e2, dif_pos hk]

theorem htAuthOf_getD_zero (p : ParsedSig) (l : Nat) (hl : l < D_LAYERS) :
    (htAuthOf p l).getD 0 0 = p.merkle ⟨htAuthBase l, htAuthBase_lt l hl⟩ := by
  have hh : 0 < htHeight l := by unfold htHeight; split <;> omega
  have hk := htAuthBase_lt l hl
  unfold htAuthOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  simp [hk]

/-- Bit `carryOff l + t` (`t < 8`) of layer `l`'s level-0 auth node is wire bit `8 · holeByte l + t`. -/
theorem auth0_bit (p : ParsedSig) (l : Nat) (hl : l < D_LAYERS) (t : Nat) (ht : t < 8) :
    ((htAuthOf p l).getD 0 0).getLsbD (carryOff l + t) = (encodeSig p).getLsbD (8 * holeByte l + t) := by
  have hoff := carryOff_le l
  have hb := holeByte_lt l
  rw [htAuthOf_getD_zero p l hl, getLsbD_encodeSig _ _ (by unfold S_BYTES; omega), holeByte_bit l hl t,
    sigBit_merkle p _ (htAuthBase_lt l hl) _ (by omega)]

/-- A wire view whose four carry targets are zero encodes to a normalized wire. -/
theorem encodeSig_normalized {p : ParsedSig}
    (hz : ∀ l < D_LAYERS, carryTarget l ((htAuthOf p l).getD 0 0) = 0) : Normalized (encodeSig p) := by
  intro i _ hh
  obtain ⟨l, hl, hk⟩ := isHole_cases hh
  have ht : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hi8 : i = 8 * holeByte l + i % 8 := by omega
  rw [hi8, ← auth0_bit p l hl _ ht]
  exact (carryTarget_eq_zero_iff l _).mp (hz l hl) _ ht

/-- **On a widened signature the verifier's zero-bits check passes** (every layer `l < 4`). -/
theorem decodeSig_widen_carry (w : Bytes PUB_BYTES) {p : ParsedSig} (hd : decodeSig (widen w) = some p)
    (l : Nat) (hl : l < D_LAYERS) : carryTarget l ((htAuthOf p l).getD 0 0) = 0 := by
  rw [carryTarget_eq_zero_iff]
  intro t ht
  have hb := holeByte_lt l
  rw [auth0_bit p l hl t ht, encodeSig_of_decodeSig hd]
  exact widen_normalized w _ (by unfold S_BYTES; omega)
    (by rw [show (8 * holeByte l + t) / 8 = holeByte l by omega]; exact isHole_holeByte l hl)

/-! ### Honest signatures are normalized -/

/-- An accepting run of the hypertree loop passed the zero-bits check on every remaining layer. -/
theorem verifyHtLoop_carry (h : Hash) (p : ParsedSig) :
    ∀ rem remPos (cur : Node × Node) (x : BitVec 256),
      evalWithAnswerFn h (verifyHtLoop p rem remPos cur) = some x →
      ∀ l, D_LAYERS - rem ≤ l → l < D_LAYERS → carryTarget l ((htAuthOf p l).getD 0 0) = 0 := by
  intro rem
  induction rem with
  | zero =>
    intro remPos cur x hx
    simp [verifyHtLoop, evalWithAnswerFn_pure] at hx
  | succ rem ih =>
    intro remPos cur x hx l hl1 hl2
    simp only [verifyHtLoop, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hx
    split at hx
    · simp [evalWithAnswerFn_pure] at hx
    · split_ifs at hx with hz hm
      · by_cases hl : l = D_LAYERS - (rem + 1)
        · subst hl; exact hz
        · simp only [evalWithAnswerFn_bind] at hx
          exact ih _ _ x hx l (by omega) hl2
      · by_cases hl : l = D_LAYERS - (rem + 1)
        · subst hl; exact hz
        · exfalso
          unfold htMerged at hm
          simp only [decide_eq_true_eq] at hm
          unfold D_LAYERS at hm hl hl1 hl2
          omega
      · simp [evalWithAnswerFn_pure] at hx

/-- An accepted signature decodes, and its four carry targets are zero. -/
theorem verify_carry_zero (h : Hash) (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (hv : evalWithAnswerFn h (verifyIdeal (msg, pk, sig)) = some ()) :
    ∃ p, decodeSig sig = some p ∧ ∀ l < D_LAYERS, carryTarget l ((htAuthOf p l).getD 0 0) = 0 := by
  cases hd : decodeSig sig with
  | none =>
    exfalso
    unfold verifyIdeal at hv
    simp only [hd, evalWithAnswerFn_pure] at hv
    cases hv
  | some p =>
    refine ⟨p, rfl, ?_⟩
    unfold verifyIdeal at hv
    simp only [hd, evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hv
    split at hv
    · simp [evalWithAnswerFn_pure] at hv
    · simp only [evalWithAnswerFn_bind] at hv
      split at hv
      · simp [evalWithAnswerFn_pure] at hv
      · rename_i top htop
        exact fun l hl => verifyHtLoop_carry h p D_LAYERS _ _ top htop l (by omega) hl

theorem keygen_exists (h : Hash) (sk : SecretKey) :
    ∃ pk, evalWithAnswerFn h (keygenIdeal sk) = some pk := by
  have aux : ∀ (m : OracleComp HashSpec (BitVec 256 × List Node × List Node)),
      ∃ pk, evalWithAnswerFn h (do let (root, _, _) ← m; pure (some (pkRootOf root))) = some pk := by
    intro m
    rw [evalWithAnswerFn_bind]
    rcases evalWithAnswerFn h m with ⟨root, a, s⟩
    exact ⟨pkRootOf root, rfl⟩
  exact aux _

/-- Every signature the ideal signer returns is normalized. -/
theorem sign_normalized (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) : Normalized sig := by
  obtain ⟨sk, msg⟩ := input
  obtain ⟨pk, hpk⟩ := keygen_exists h sk
  obtain ⟨p, hp, hz⟩ := verify_carry_zero h msg pk sig (honest_correct h sk msg pk sig hpk hs)
  rw [← encodeSig_of_decodeSig hp]
  exact encodeSig_normalized hz

theorem widen_compact_sign (h : Hash) (input : SecretKey × Message) (sig : Bytes S_BYTES)
    (hs : evalWithAnswerFn h (signIdeal input) = some sig) : widen (compact sig) = sig :=
  widen_compact sig (sign_normalized h input sig hs)

/-! ### Evaluation of the public programs -/

theorem eval_public_keygen (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (publicProgram .keygen sk) = evalWithAnswerFn h (idealProgram .keygen sk) := rfl

theorem eval_public_sign (h : Hash) (input : SecretKey × Message) :
    evalWithAnswerFn h (publicProgram .sign input) =
      (evalWithAnswerFn h (idealProgram .sign input)).map compact := by
  show evalWithAnswerFn h ((Option.map compact) <$> signIdeal input) = _
  rw [evalWithAnswerFn_map]
  rfl

theorem eval_public_verify (h : Hash) (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    evalWithAnswerFn h (publicProgram .verify (msg, pk, w)) =
      evalWithAnswerFn h (idealProgram .verify (msg, pk, widen w)) := rfl

theorem compBlocks_map {α β : Type} (h : Hash) (f : α → β) (oa : OracleComp HashSpec α) :
    compBlocks h (f <$> oa) = compBlocks h oa := by
  rw [map_eq_bind_pure_comp, compBlocks_bind]
  simp [compBlocks_pure]

theorem publicProgram_sign (input : SecretKey × Message) :
    publicProgram .sign input = (Option.map compact) <$> signIdeal input := rfl

theorem compBlocks_public_keygen (h : Hash) (sk : SecretKey) :
    compBlocks h (publicProgram .keygen sk) = compBlocks h (keygenIdeal sk) := rfl

theorem compBlocks_public_sign (h : Hash) (input : SecretKey × Message) :
    compBlocks h (publicProgram .sign input) = compBlocks h (signIdeal input) :=
  compBlocks_map h _ _

theorem compBlocks_public_verify (h : Hash) (msg : Message) (pk : PublicKey) (w : Bytes PUB_BYTES) :
    compBlocks h (publicProgram .verify (msg, pk, w)) = compBlocks h (verifyIdeal (msg, pk, widen w)) := rfl

end ShrincsGolfCandidate.Bgs4.PublicScheme
