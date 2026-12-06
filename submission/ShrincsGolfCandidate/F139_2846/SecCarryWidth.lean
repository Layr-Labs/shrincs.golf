import ShrincsGolfCandidate.F139_2846.Extraction
import ShrincsGolfCandidate.F139_2846.SecCarryHit

/-!
# F139_2846 Width-Aware Extraction Aliases (`ClearAtWidth`, `ht_layer_extract_atWidth`)
-/

namespace ShrincsGolfCandidate.F139_2846.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests Spec SecCodec BgsCode Digits
open Extraction
open SecBlindGame (Address Frame address guardAt ownerAt edgeAt topAt chainAt xmssAt wideOutput outputForm)

set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev ClearAtWidth (h : Hash) (checks : List (Query × Query)) : Prop := Extraction.Clear h checks

theorem ClearAtWidth.mono {h : Hash} {xs ys : List (Query × Query)}
    (clear : ClearAtWidth h ys) (sub : xs ⊆ ys) : ClearAtWidth h xs :=
  Extraction.Clear.mono clear sub

theorem ClearAtWidth.narrow {h : Hash} {checks : List (Query × Query)}
    (clear : ClearAtWidth h checks) (_width : ∀ p ∈ checks, wideOutput p.1 = false) :
    Extraction.Clear h checks := clear

theorem chain_extract_atWidth (h : Hash) (header : Nat → BitVec 64) (tree : BitVec 64)
    (x y : NodeC) (start n : Nat)
    (wide : ∀ i node, wideOutput (chainRequest header tree i node) = true)
    (_later : ∀ i node, SecBlindGame.firstWotsStep (chainRequest header tree i node) = false)
    (clear : ClearAtWidth h (chainChecks h (chainRequest header tree) x y start n))
    (eq : chain h (chainRequest header tree) x start n =
      chain h (chainRequest header tree) y start n) : x = y :=
  Extraction.chain_extract h header tree x y start n
    (fun i node => SecBlindGame.outputForm_wide (wide i node)) clear eq

theorem xmssChecks_narrow (h : Hash) (sk : Node) (l : Fin 4) (tree : BitVec 64)
    (idx : Nat) (leaf : NodeM) (auth : Fin (htH l) → NodeM) :
    ∀ p ∈ xmssChecks h sk l tree idx leaf auth, wideOutput p.1 = false := by
  intro p hp
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
  change wideOutput (reqXmssNode _ _ _ _ _ _) = false
  simp [wideOutput, kindOf_reqXmssNode]

abbrev wots_chain_fields_atWidth := Extraction.verifyHtPrefixF_extract

abbrev ht_layer_extract_atWidth := Extraction.ht_layer_extract

abbrev LayerAuditAtWidth (h : Hash) (sk : Node) (d : HMsgDecoded) (l : Fin 4)
    (s : HtLayerSig l) (claim : BitVec 256) : Prop := Extraction.LayerAudit h sk d l s claim

abbrev VerificationAuditAtWidth (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig) : Prop :=
  Extraction.VerificationAudit h sk msg s

end ShrincsGolfCandidate.F139_2846.SecFinish
