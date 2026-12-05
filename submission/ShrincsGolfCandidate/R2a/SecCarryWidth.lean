import ShrincsGolfCandidate.R2a.SecBlindGame
import ShrincsGolfCandidate.R2a.SecCarryHit

/-!
# R2a width-aware extraction

In V3/B1 the final chain re-proves the extraction lemmas with the comparison width of each output
(`ClearAtWidth`). R2a's `Extraction.Clear` already compares every output in the form the verifier
consumes (`SecBlindGame.outputForm`), so the width-aware statements are the extraction lemmas
themselves. This module keeps V3's names for the downstream chain.
-/

namespace ShrincsGolfCandidate.R2a.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode Digits
open Extraction BgsOccupancy
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt wideOutput outputForm)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- The collision equality uses precisely the form consumed by the verifier
at the output address of the query. -/
abbrev ClearAtWidth (h : Hash) (checks : List (Query × Query)) : Prop := Extraction.Clear h checks

theorem ClearAtWidth.mono {h : Hash} {xs ys : List (Query × Query)}
    (clear : ClearAtWidth h ys) (sub : xs ⊆ ys) : ClearAtWidth h xs :=
  Extraction.Clear.mono clear sub

theorem ClearAtWidth.narrow {h : Hash} {checks : List (Query × Query)}
    (clear : ClearAtWidth h checks) (_width : ∀ p ∈ checks, wideOutput p.1 = false) :
    Extraction.Clear h checks := clear

theorem chain_extract_atWidth (h : Hash) (header : Nat → BitVec 64) (tree : BitVec 64)
    (x y : Node129) (start n : Nat)
    (wide : ∀ i node, wideOutput (chainRequest header tree i node) = true)
    (clear : ClearAtWidth h (chainChecks h (chainRequest header tree) x y start n))
    (eq : chain h (chainRequest header tree) x start n =
      chain h (chainRequest header tree) y start n) : x = y :=
  Extraction.chain_extract h header tree x y start n (fun i node => SecBlindGame.outputForm_wide (wide i node)) clear eq

theorem xmssChecks_narrow (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64)
    (idx : Nat) (leaf : Node) (auth : Fin (htH l) → Node) :
    ∀ p ∈ xmssChecks h sk l tree idx leaf auth, wideOutput p.1 = false := by
  intro p hp
  obtain ⟨k, _, mem⟩ := List.mem_filterMap.mp hp
  dsimp only at mem
  split at mem
  · cases e : xmssClimbOptF h l tree idx leaf auth k.val with
    | none => simp [e] at mem
    | some x =>
      simp only [e, Option.map_some, Option.some.injEq] at mem
      rw [← mem]
      change wideOutput (reqXmssNode _ _ _ _ _ _) = false
      simp [wideOutput, kindOf_reqXmssNode]
  · cases mem

theorem wots_chain_fields_atWidth (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (child : BitVec 256) (within : t < HT_TOTAL_TREES)
    (clear : ClearAtWidth h (htLayerChecks h sk t l s child)) (r : BitVec 256)
    (ok : v3VerifyHtLayerF h t l s child = some r)
    (top : TopMatch l r (xmssRootF h sk l (htTreeAddr t l))) :
    let lf := htLeafIdx t l
    let tree := htTreeAddr t l
    let dig := wotsDigestNode h l lf s.ctr.toNat tree child
    wotsValidC l dig.1 dig.2 = true ∧ splicedAuth l s dig = xmssAuthF h sk l tree lf ∧
      ∀ c, s.wots c = chainNode h sk l lf tree c (extractDigitC l dig.1 dig.2 c) :=
  Extraction.wots_chain_fields h sk t l s child within clear r ok top

theorem ht_layer_extract_atWidth (h : Hash) (sk : Node) (t : Nat) (l : Fin 4) (s : HtLayerSig l)
    (claim canonical : BitVec 256) (within : t < HT_TOTAL_TREES)
    (cleared : carryTarget l (s.auth (authZero l)) = 0) (r : BitVec 256)
    (ok : v3VerifyHtLayerF h t l s claim = some r)
    (top : TopMatch l r (xmssRootF h sk l (htTreeAddr t l)))
    (clear : ClearAtWidth h (htLayerChecks h sk t l s claim))
    (exposed : WotsExposed h sk t l s claim canonical)
    (binding : WotsDigestBinding h sk t l s claim canonical) :
    claim = canonical ∧
      v3SignHtLayerF h sk t l canonical = some (s, xmssRootF h sk l (htTreeAddr t l)) :=
  Extraction.ht_layer_extract h sk t l s claim canonical within cleared r ok top clear exposed binding

abbrev LayerAuditAtWidth (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) : Prop := Extraction.LayerAudit h sk d l s claim

abbrev VerificationAuditAtWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig) : Prop :=
  Extraction.VerificationAudit h sk msg s

end ShrincsGolfCandidate.R2a.SecFinish
