import ShrincsGolfCandidate.F5_2871.Spec

/-!
# F5_2869 gate relabelling for the security reduction

The signer's salt walk accepts an `H_MSG` answer `a` iff `hmsgAccept (a ^^^ gatePat t)` where `t` is the
gate target of `a`'s own position (`ftsAcceptG`). The target depends only on top-tree nodes (queries of
tag `0` and `1`) and on the position bits of `a`, which the xor does not touch. So, for a fixed target
function `τ`, `relabel τ a = a ^^^ gatePat (τ (pos a))` is an involution of `BitVec 256` that preserves the
decoded digest, and the gate-aware walk on answers `a` is the old walk (`hmsgAccept`) on the relabelled
answers. The security reduction keeps all salt-walk machinery on relabelled ("virtual") answers and
applies `relabel` where a virtual answer becomes the value of the hash.
-/

namespace ShrincsGolfCandidate.F5_2871.SecGate

open ShrincsGolf OracleComp OracleComp.EvalDist Requests Spec BgsCode GateCarry Digits

/-- Relabel an `H_MSG` answer by the gate pattern of its own position under the target function `τ`. -/
def relabel (τ : Nat → Nat) (a : BitVec 256) : BitVec 256 :=
  a ^^^ gatePat (τ (decodeHMsg a).pos.val)

@[simp] theorem decode_relabel (τ : Nat → Nat) (a : BitVec 256) :
    decodeHMsg (relabel τ a) = decodeHMsg a :=
  decodeHMsg_xor_gatePat _ _

@[simp] theorem relabel_relabel (τ : Nat → Nat) (a : BitVec 256) : relabel τ (relabel τ a) = a := by
  unfold relabel
  rw [decodeHMsg_xor_gatePat]
  exact gatePat_xor_gatePat _ _

theorem relabel_injective (τ : Nat → Nat) : Function.Injective (relabel τ) := by
  intro a b eq
  have := congrArg (relabel τ) eq
  simpa only [relabel_relabel] using this

theorem relabel_bijective (τ : Nat → Nat) : Function.Bijective (relabel τ) :=
  ⟨relabel_injective τ, fun a => ⟨relabel τ a, relabel_relabel τ a⟩⟩

/-- The relabelled answer passes the old gate test iff the answer passes the gate test at its target. -/
theorem hmsgAccept_relabel (τ : Nat → Nat) (a : BitVec 256) :
    hmsgAccept (relabel τ a) = hmsgAcceptX (τ (decodeHMsg a).pos.val) a := rfl

/-- The signer's walk test is the old test on the relabelled answer, with the hash's own gate target. -/
theorem ftsAcceptG_eq (h : Hash) (skSeed : Node) (baseSalt : Salt) (msg : Message) (i : Nat) :
    ftsAcceptG h skSeed baseSalt msg i =
      hmsgAccept (relabel (gateTargetF h skSeed) (h (reqHMsgFolded (foldSalt baseSalt i) msg))) := rfl

/-- The salt walk is the old walk on relabelled answers. -/
theorem findFtsCtrF_eq (h : Hash) (skSeed : Node) (baseSalt : Salt) (msg : Message) :
    findFtsCtrF h skSeed baseSalt msg =
      findCtrAux (fun i =>
        hmsgAccept (relabel (gateTargetF h skSeed) (h (reqHMsgFolded (foldSalt baseSalt i) msg))))
        (FTS_MAX_CTR + 1) 0 := rfl

/-- The relabelled answers of a uniform answer are uniform. -/
theorem relabel_uniform (τ : Nat → Nat) :
    𝒮[relabel τ <$> ($ᵗ BitVec 256)] = 𝒮[$ᵗ BitVec 256] := by
  apply evalSPMF_ext
  intro x
  exact probOutput_map_bijective_uniformSample (BitVec 256) (relabel_bijective τ) x

/-! ### The gate target reads only top-tree queries (tags `0` and `1`) -/

section Congruence

variable {h g : Hash} (agree : ∀ q, tagOf q ≤ 1 → h q = g q)
include agree

private theorem wotsChainF_congr (layer : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    ∀ steps start (node : NodeC),
      wotsChainF h layer lf ch ta start node steps = wotsChainF g layer lf ch ta start node steps := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro start node
    simp only [wotsChainF]
    rw [agree _ (by simp [tagOf_reqWotsStep])]
    exact ih _ _

private theorem wotsLeafF_congr (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf : Nat) :
    wotsLeafF h skSeed layer ta lf = wotsLeafF g skSeed layer ta lf := by
  unfold wotsLeafF
  dsimp only
  have ends : ∀ c : Fin (htL layer),
      wotsChainF h layer lf c.val ta 0 (loNodeC (h (reqPrfWots layer.val lf c.val ta skSeed))) (htW layer - 1) =
      wotsChainF g layer lf c.val ta 0 (loNodeC (g (reqPrfWots layer.val lf c.val ta skSeed))) (htW layer - 1) := by
    intro c
    rw [agree _ (by simp [tagOf_reqPrfWots])]
    exact wotsChainF_congr agree layer lf c.val ta _ _ _
  rw [agree _ (by simp [tagOf_reqWotsCompress])]
  exact congrArg (fun F => loNodeM (g (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val lf ta F)))
    (funext ends)

theorem xmssNodeMF_congr (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) :
    ∀ k p, xmssNodeMF h skSeed layer ta k p = xmssNodeMF g skSeed layer ta k p := by
  intro k
  induction k with
  | zero => intro p; exact wotsLeafF_congr agree skSeed layer ta p
  | succ k ih =>
    intro p
    simp only [xmssNodeMF]
    rw [ih (2 * p), ih (2 * p + 1), agree _ (by simp [tagOf_reqXmssNode])]

theorem gateTargetF_congr (skSeed : Node) : gateTargetF h skSeed = gateTargetF g skSeed := by
  funext pos
  unfold gateTargetF xmssAuthF
  rw [xmssNodeMF_congr agree]

end Congruence

end ShrincsGolfCandidate.F5_2871.SecGate
