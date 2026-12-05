import ShrincsGolfCandidate.V3.LongSpec
import ShrincsGolfCandidate.V3.DigitsCarry
import ShrincsGolfCandidate.V3.ShortVerify

/-!
# B1 hypertree layer: the WOTS digest carries the low `P` bits of the level-0 auth node

Signer: build the authentication path first, take `t` = low `htP l` bits of the first word of
`auth 0`, grind the counter with `wotsAcceptC l · · t`, sign the `extractDigitC` digits, and store
`auth 0` with those bits cleared. Verifier: accept the digest structurally (`wotsValidC`), complete
the chains, and splice `payloadC` into `auth 0` before the climb.
-/

namespace ShrincsGolfCandidate.V3.Spec

open ShrincsGolf Requests Digits BgsCode

/-- Carried bits of a level-0 authentication node. -/
def carryTarget (l : Fin 4) (n : Node) : Nat := n.1.toNat % 2 ^ htP l

/-- The node as stored on the wire: carried bits cleared. -/
def carryClear (l : Fin 4) (n : Node) : Node :=
  (BitVec.ofNat 64 (n.1.toNat / 2 ^ htP l * 2 ^ htP l), n.2)

/-- The verifier's reconstruction: carried bits replaced by the payload. -/
def carrySplice (l : Fin 4) (n : Node) (p : Nat) : Node :=
  (BitVec.ofNat 64 (n.1.toNat / 2 ^ htP l * 2 ^ htP l + p % 2 ^ htP l), n.2)

theorem htP_pos (l : Fin 4) : 0 < 2 ^ htP l := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))

theorem carrySplice_clear (l : Fin 4) (n : Node) :
    carrySplice l (carryClear l n) (carryTarget l n) = n := by
  have hP := htP_pos l
  have hlt : n.1.toNat / 2 ^ htP l * 2 ^ htP l < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) n.1.isLt
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    simp only [carrySplice, carryClear, carryTarget, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mul_div_cancel _ hP, Nat.mod_mod]
    have hsum : n.1.toNat / 2 ^ htP l * 2 ^ htP l + n.1.toNat % 2 ^ htP l = n.1.toNat := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [hsum, Nat.mod_eq_of_lt n.1.isLt]
  · rfl

/-- Signer counter search with the carry target. -/
def findWotsCtrCF (h : Hash) (layer : Fin 4) (lf : Nat) (htTree : BitVec 64) (cur : Node) (t : Nat) :
    Option Nat :=
  findCtrAux (fun ctr =>
    let ans := h (reqWotsDigest layer.val lf ctr htTree cur)
    wotsAcceptC layer (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) t) (htGm layer + 1) 0

/-- B1 layer signer. -/
def v3SignHtLayerCF (h : Hash) (skSeed : Node) (treeIdx : Nat) (l : Fin 4) (cur : Node) :
    Option (HtLayerSig l × Node) := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let auth := xmssAuthF h skSeed l ta lf
  let a0 : Fin (htH l) := ⟨0, by fin_cases l <;> decide⟩
  let ctr ← findWotsCtrCF h l lf ta cur (carryTarget l (auth a0))
  let ans := h (reqWotsDigest l.val lf ctr ta cur)
  let lo := ans.extractLsb' 0 64
  let hi := ans.extractLsb' 64 64
  let wots : Fin (htL l) → Node129 := fun c =>
    wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0 (extractDigitC l lo hi c)
  return ({ wots := wots, auth := Function.update auth a0 (carryClear l (auth a0)),
            ctr := BitVec.ofNat (htCtrBits l) ctr }, xmssRootF h skSeed l ta)

/-- B1 layer verifier. -/
def v3VerifyHtLayerCF (h : Hash) (treeIdx : Nat) (l : Fin 4) (lsig : HtLayerSig l) (cur : Node) :
    Option Node := do
  let lf := htLeafIdx treeIdx l
  let ta := htTreeAddr treeIdx l
  let ans := h (reqWotsDigest l.val lf lsig.ctr.toNat ta cur)
  let lo := ans.extractLsb' 0 64
  let hi := ans.extractLsb' 64 64
  if !wotsValidC l lo hi then none
  else
    let ends : Fin (htL l) → Node129 := fun c =>
      let d := extractDigitC l lo hi c
      wotsChainF h l lf c.val ta (lsig.wots c) d (htW l - 1 - d)
    let leafRoot := loNode (h (reqWotsCompress (htL l) (htL_le_22 l) l.val lf ta ends))
    let a0 : Fin (htH l) := ⟨0, by fin_cases l <;> decide⟩
    let auth := Function.update lsig.auth a0 (carrySplice l (lsig.auth a0) (payloadC l lo hi))
    xmssClimbOptF h l ta lf leafRoot auth (htH l)

/-! ### Correctness of the B1 layer -/

open private xmssClimbOptF_eq from ShrincsGolfCandidate.V3.LongSpec

theorem v3VerifyHtLayerCF_sign (h : Hash) (skSeed : Node) (treeIdx : Fin HT_TOTAL_TREES)
    (l : Fin 4) (cur : Node) (lsig : HtLayerSig l) (root : Node)
    (hs : v3SignHtLayerCF h skSeed treeIdx.val l cur = some (lsig, root)) :
    v3VerifyHtLayerCF h treeIdx.val l lsig cur = some root := by
  unfold v3SignHtLayerCF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set lf := htLeafIdx treeIdx.val l
  set ta := htTreeAddr treeIdx.val l
  set auth := xmssAuthF h skSeed l ta lf
  set a0 : Fin (htH l) := ⟨0, by fin_cases l <;> decide⟩
  cases hfc : findWotsCtrCF h l lf ta cur (carryTarget l (auth a0)) with
  | none => rw [hfc] at hs; simp at hs
  | some ctr =>
    rw [hfc] at hs
    dsimp only at hs
    injection hs with hp
    obtain ⟨hl, hr⟩ := Prod.mk.inj hp
    rw [← hl, ← hr]
    obtain ⟨pass, -, hlt, -⟩ := findCtrAux_spec' _ (htGm l + 1) 0 ctr hfc
    have hctr_lt : ctr < 2 ^ htCtrBits l := by
      have hgm : htGm l + 1 = 2 ^ htCtrBits l := by fin_cases l <;> decide
      omega
    set ans := h (reqWotsDigest l.val lf ctr ta cur)
    simp only [wotsAcceptC, Bool.and_eq_true, decide_eq_true_eq] at pass
    obtain ⟨valid, payload⟩ := pass
    unfold v3VerifyHtLayerCF
    dsimp only
    have hctreq : (BitVec.ofNat (htCtrBits l) ctr).toNat = ctr := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hctr_lt]
    rw [hctreq]
    change (if (!wotsValidC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64)) = true then none else _) = _
    rw [valid]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hends :
        (fun c : Fin (htL l) =>
          let d := extractDigitC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c
          wotsChainF h l lf c.val ta
            (wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0
              (extractDigitC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c))
            d (htW l - 1 - d)) =
        (fun c : Fin (htL l) =>
          wotsChainF h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0 (htW l - 1)) := by
      funext c
      dsimp only
      have hle : extractDigitC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c ≤ htW l - 1 := by
        have := extractDigitC_lt l _ _ valid c; omega
      simpa only [Nat.zero_add, Nat.add_sub_cancel' hle] using
        wotsChainF_add h l lf c.val ta (wotsSkF h skSeed l ta lf c.val) 0
          (extractDigitC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c)
          (htW l - 1 - extractDigitC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64) c)
    rw [hends]
    have hauth : Function.update (Function.update auth a0 (carryClear l (auth a0))) a0
        (carrySplice l ((Function.update auth a0 (carryClear l (auth a0))) a0)
          (payloadC l (ans.extractLsb' 0 64) (ans.extractLsb' 64 64))) = auth := by
      rw [Function.update_self, payload, carrySplice_clear, Function.update_idem,
        Function.update_eq_self]
    rw [hauth]
    have hlf_lt : lf < htN l := htLeafIdx_lt_htN treeIdx l
    change xmssClimbOptF h l ta lf (wotsLeafRootF h skSeed l ta lf) auth (htH l) =
      some (xmssRootF h skSeed l ta)
    rw [xmssClimbOptF_eq h skSeed l ta lf hlf_lt (htH l) (le_refl _)]
    have hlf_pow : lf < 2 ^ htH l := lt_of_lt_of_le hlf_lt (htN_le_pow l)
    rw [Nat.div_eq_of_lt hlf_pow]
    rfl

end ShrincsGolfCandidate.V3.Spec
