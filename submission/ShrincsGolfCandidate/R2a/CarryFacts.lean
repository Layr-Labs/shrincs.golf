import ShrincsGolfCandidate.R2a.Spec

/-!
# B1 facts used by the security transfer

* `splicedAuth`: the authentication path the carry verifier climbs.
* the splice / clear identities for the carried sibling bits;
* `wots_incomparableC`: two digests accepted for the same target whose digits are pointwise
  ordered are equal (constant sum + payload injectivity);
* `wots_pos_chainC`: a structurally valid digest has a digit below `w - 1`.
-/

namespace ShrincsGolfCandidate.R2a.Spec

open ShrincsGolf Requests Digits BgsCode

/-- The authentication path climbed by `v3VerifyHtLayerCF`: the carried bits of the level-0
sibling are replaced by the digest payload. -/
def splicedAuth (l : Fin 4) (s : HtLayerSig l) (dig : Node) : Fin (htH l) → Node :=
  Function.update s.auth (authZero l) (carrySplice l (s.auth (authZero l)) (payloadC l dig.1 dig.2))

theorem floor_add_lt {x P r : Nat} (hx : x < 2 ^ 64) (hP : P ≤ 64) (hr : r < 2 ^ P) :
    x / 2 ^ P * 2 ^ P + r < 2 ^ 64 := by
  have h64 : 2 ^ 64 = 2 ^ (64 - P) * 2 ^ P := by rw [← pow_add]; congr 1; omega
  have hq : x / 2 ^ P < 2 ^ (64 - P) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))), ← h64]
    exact hx
  calc x / 2 ^ P * 2 ^ P + r < x / 2 ^ P * 2 ^ P + 2 ^ P := by omega
    _ = (x / 2 ^ P + 1) * 2 ^ P := by ring
    _ ≤ 2 ^ (64 - P) * 2 ^ P := Nat.mul_le_mul_right _ hq
    _ = 2 ^ 64 := h64.symm

theorem htP_le_64 (l : Fin 4) : htP l ≤ 64 := by fin_cases l <;> decide

theorem carryTarget_carrySplice (l : Fin 4) (n : Node) (p : Nat) :
    carryTarget l (carrySplice l n p) = p % 2 ^ htP l := by
  have hP : 0 < 2 ^ htP l := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hp : p % 2 ^ htP l < 2 ^ htP l := Nat.mod_lt _ hP
  have hlt := floor_add_lt n.1.isLt (htP_le_64 l) hp
  simp only [carryTarget, carrySplice, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

theorem carryClear_carrySplice (l : Fin 4) (n : Node) (cleared : carryTarget l n = 0) (p : Nat) :
    carryClear l (carrySplice l n p) = n := by
  have hP : 0 < 2 ^ htP l := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hp : p % 2 ^ htP l < 2 ^ htP l := Nat.mod_lt _ hP
  have hlt := floor_add_lt n.1.isLt (htP_le_64 l) hp
  have hsplit : n.1.toNat / 2 ^ htP l * 2 ^ htP l = n.1.toNat := by
    have := Nat.div_add_mod n.1.toNat (2 ^ htP l)
    unfold carryTarget at cleared
    rw [cleared, Nat.add_zero] at this
    rw [Nat.mul_comm]; exact this
  have hq : (n.1.toNat / 2 ^ htP l * 2 ^ htP l + p % 2 ^ htP l) / 2 ^ htP l =
      n.1.toNat / 2 ^ htP l := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hp, Nat.zero_add]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp only [carryClear, carrySplice, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, hq, hsplit, Nat.mod_eq_of_lt n.1.isLt]
  · rfl

/-- The constant sum forces a digit below `w - 1` in every structurally valid digest. -/
theorem wots_pos_chainC (l : Fin 4) (dig : Node) (valid : wotsValidC l dig.1 dig.2 = true) :
    ∃ c, extractDigitC l dig.1 dig.2 c < htW l - 1 := by
  have hs := extractDigitC_sum l dig.1 dig.2 valid
  by_contra hn
  push Not at hn
  have hge : htL l * (htW l - 1) ≤ ∑ c : Fin (htL l), extractDigitC l dig.1 dig.2 c := by
    calc htL l * (htW l - 1) = ∑ _c : Fin (htL l), (htW l - 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun c _ => hn c
  rw [hs] at hge
  have hlt : htTargetSum l < htL l * (htW l - 1) := by fin_cases l <;> decide
  omega

/-- Two digests accepted for the same target, with pointwise ordered digits, are equal. -/
theorem wots_incomparableC (l : Fin 4) (t : Nat) {p q : BitVec 64 × BitVec 64}
    (hp : wotsAcceptC l p.1 p.2 t = true) (hq : wotsAcceptC l q.1 q.2 t = true)
    (hle : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c ≤ extractDigitC l q.1 q.2 c) : p = q := by
  have vp : wotsValidC l p.1 p.2 = true := by
    simp only [wotsAcceptC, Bool.and_eq_true] at hp; exact hp.1
  have vq : wotsValidC l q.1 q.2 = true := by
    simp only [wotsAcceptC, Bool.and_eq_true] at hq; exact hq.1
  have sp := extractDigitC_sum l p.1 p.2 vp
  have sq := extractDigitC_sum l q.1 q.2 vq
  have heq : ∀ c : Fin (htL l), extractDigitC l p.1 p.2 c = extractDigitC l q.1 q.2 c := by
    have hsum : ∑ c : Fin (htL l), extractDigitC l p.1 p.2 c =
        ∑ c : Fin (htL l), extractDigitC l q.1 q.2 c := by rw [sp, sq]
    exact fun c => (Finset.sum_eq_sum_iff_of_le (fun c _ => hle c)).mp hsum c (Finset.mem_univ c)
  apply acceptC_inj l t hp hq
  intro c hc
  have hcL : c < htL l := by omega
  have h := heq ⟨c, hcL⟩
  simp only [extractDigitC, hc, if_true] at h
  exact h


/-- Steps the carry verifier walks on a structurally valid digest. -/
theorem verify_steps_sumC (l : Fin 4) (lo hi : BitVec 64) (valid : wotsValidC l lo hi = true) :
    (∑ c : Fin (htL l), (htW l - 1 - extractDigitC l lo hi c)) =
      htL l * (htW l - 1) - htTargetSum l := by
  have hle : ∀ c, extractDigitC l lo hi c ≤ htW l - 1 := fun c => by
    have := extractDigitC_lt l lo hi valid c; omega
  have hadd : (∑ c : Fin (htL l), (htW l - 1 - extractDigitC l lo hi c)) +
      ∑ c : Fin (htL l), extractDigitC l lo hi c = htL l * (htW l - 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun c _ => Nat.sub_add_cancel (hle c))]
    simp
  rw [extractDigitC_sum l lo hi valid] at hadd
  omega


/-! ### The R2a signer's output is carry-cleared -/

/-- A structured signature whose four carried sibling fields are zero (the wire omits them). -/
def CarryCleared (s : Sig) : Prop :=
  ∀ l : Fin 4, carryTarget l ((s.ht l).auth (authZero l)) = 0

theorem carryTarget_carryClear (l : Fin 4) (n : Node) : carryTarget l (carryClear l n) = 0 := by
  have hP : 0 < 2 ^ htP l := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hlt : n.1.toNat / 2 ^ htP l * 2 ^ htP l < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.1.isLt
  simp only [carryTarget, carryClear, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mul_mod_left]

theorem v3SignHtLayerF_cleared (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : BitVec 256)
    (lsig : HtLayerSig l) (root : BitVec 256)
    (hs : v3SignHtLayerF h skSeed treeIdx l cur = some (lsig, root)) :
    carryTarget l (lsig.auth (authZero l)) = 0 := by
  unfold v3SignHtLayerF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  cases hfc : findWotsCtrF h l (htLeafIdx treeIdx l) (htTreeAddr treeIdx l) cur
      (carryTarget l (xmssAuthF h skSeed l (htTreeAddr treeIdx l) (htLeafIdx treeIdx l) (authZero l))) with
  | none => rw [hfc] at hs; simp at hs
  | some c =>
    rw [hfc] at hs; dsimp only at hs
    injection hs with hp
    rw [← (Prod.mk.inj hp).1]
    simp only [Function.update_self]
    exact carryTarget_carryClear l _

theorem v3SignStructF_cleared (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : v3SignStructF h sk msg = some sig) : CarryCleared sig := by
  unfold v3SignStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set skSeed := skSeedOf sk
  set r := saltNode (h (reqPrfMsg (skPrfOf sk) msg))
  set f := saltCtr (h (reqPrfMsg (skPrfOf sk) msg))
  cases hfc : findFtsCtrF h r f msg with
  | none => rw [hfc] at hs; simp at hs
  | some pos =>
    rw [hfc] at hs; dsimp only at hs
    set dec := decodeHMsg (h (reqHMsg f (foldSalt r pos) msg))
    set rBgs := bgsRootF h skSeed (BitVec.ofNat 64 dec.treeIdx.val)
    cases h0 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨0, by decide⟩ rBgs with
    | none => rw [h0] at hs; simp at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs; dsimp only at hs
      cases h1 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨1, by decide⟩ r0 with
      | none => rw [h1] at hs; simp at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs; dsimp only at hs
        cases h2 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨2, by decide⟩ r1 with
        | none => rw [h2] at hs; simp at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs; dsimp only at hs
          cases h3 : v3SignHtLayerF h skSeed dec.treeIdx.val ⟨3, by decide⟩ r2 with
          | none => rw [h3] at hs; simp at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs; dsimp only at hs
            injection hs with hsig
            subst hsig
            intro l
            fin_cases l
            · exact v3SignHtLayerF_cleared h _ _ _ _ _ _ h0
            · exact v3SignHtLayerF_cleared h _ _ _ _ _ _ h1
            · exact v3SignHtLayerF_cleared h _ _ _ _ _ _ h2
            · exact v3SignHtLayerF_cleared h _ _ _ _ _ _ h3

end ShrincsGolfCandidate.R2a.Spec
