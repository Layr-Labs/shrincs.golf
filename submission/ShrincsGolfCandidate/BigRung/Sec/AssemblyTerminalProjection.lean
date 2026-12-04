import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalHash
import ShrincsGolfCandidate.BigRung.Sec.LayerDigest

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

open ShrincsGolf OracleComp OracleSpec AssemblyGame AssemblyStatements Sites BlindRates
open LayerDigest (LState LKey LAccept lpts)
open TapeSearch (Transcript)
open BlindDisclosure (Disc)

set_option backward.isDefEq.respectTransparency false

def layerAnswer (hash : Hash) (key : LKey) : Transcript :=
  Labels.transcriptOf hash (lpts key) (fun y => decide (LAccept key y)) 0 nL

abbrev SiteSpec := BlindSites.AdvSpec sites Disc

def project {α : Type} (hash : Hash) (answers : Message → TapeDigest.Outcome) (p : LProg3 α) :
    OracleComp SiteSpec α :=
  simulateQ (substL hash (layerAnswer hash)) (simulateQ (substD hash answers) p)

/-- Remove both tables, preserving the *same* remaining site state and log. Unstored digest
requests may be assigned arbitrary answers; this is useful for tracking real disclosures. -/
theorem project_of (dr : DigestReplay) (lr : LayerReplay) {g : Table sites.Site} {α : Type}
    {p : LProg3 α} {t : List TapeDigest.Row} {w : α × St7}
    (hw : w ∈ support ((simulateQ (H7 g) p).run (st0 t))) (hwide : w.2.2.advance = false)
    {hash : Hash} {answers : Message → TapeDigest.Outcome} (hd : Extends hash w.2.2.table)
    (hl : Extends hash w.2.1.2.table) (ha : ∀ m o, w.2.2.out m = some o → answers m = o) :
    LayerDigest.LOrigin nL w.2.1.2 ∧
      (w.1, w.2.1.1) ∈ support ((simulateQ (hbK g) (project hash answers p)).run ([], AssemblySites.init0)) := by
  let hb := (hbK g).parallelStateT (LayerDigest.layer nL)
  let p' := simulateQ (substD hash answers) p
  have hmid := dr _ _ _ nD (by decide) hb _ p (([], AssemblySites.init0), LState.init) t w hw hwide
    hash answers hd ha
  have hmem : (w.1, w.2.1) ∈ support ((simulateQ hb p').run (([], AssemblySites.init0), LState.init)) := hmid
  have horg := LayerDigest.origin_run nL (hbK g) p' ([], AssemblySites.init0) (w.1, w.2.1) hmem
  refine ⟨horg, lr _ _ _ nL (hbK g) _ p' ([], AssemblySites.init0) (w.1, w.2.1) hmem hash
    (layerAnswer hash) hl ?_⟩
  intro key tr ht
  obtain ⟨hs, he⟩ := horg.stored _ _ ht
  exact transcript_of_stored hash _ _ _ (by simp) _ _ _ hs fun j hj => by
    rw [Nat.zero_add]; exact hl _ _ (he j hj)

end ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal.project_of
