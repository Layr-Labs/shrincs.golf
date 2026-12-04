import ShrincsGolfCandidate.Bgs4.Scan.Codec
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# Ideal programs of the 2,996-byte scan scheme

Key generation and the long signer are unchanged; the public signer applies `ScanWire.pack`.
The verifier decodes `expand0 s` (HT counters `4 * base_l`) and, at every hypertree layer,
replays the signer's first-success search over the four counters `4 * base_l + j`, `j < 4`.
This is exactly what the RV64IM verifier does (`scan_dw` at `0x1d8c`).
-/

namespace ShrincsGolfCandidate.Bgs4.ScanSpec
open ShrincsGolf OracleComp OracleSpec Scheme
open ShrincsGolfCandidate.Bgs4.Wire ShrincsGolfCandidate.Bgs4.Codebook Security.FiniteTable

abbrev sizes : Sizes := ⟨2996⟩

/-- Number of counters tried per hypertree layer. -/
def SCAN_FUEL : Nat := 4

/-- Verification compression bound: the original 2,441 plus 3 extra one-block `H_wots`
    trials at each of the 4 layers. `5024 * 2453 ≤ 4121 * 2996`. -/
def SCAN_VERIFY_MAX_BLOCKS : Nat := 2453

/-- `verifyHtLoop` with the per-layer counter replaced by a 4-trial first-success scan. -/
def verifyHtScanLoop (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24) :
    Nat → Nat → Node → OracleComp HashSpec (Option Node)
  | 0, _, curRoot => pure (some curRoot)
  | rem + 1, remPos, curRoot => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let ctrL := (ctrsHt ⟨l, by dsimp only [l]; unfold D_LAYERS; omega⟩).toNat
      let found ← searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) SCAN_FUEL ctrL
      match found with
      | none => pure none
      | some (_, vHt) => do
          let base := htSigBase l
          let chains := sliceNodes nodes base (htL l)
          let auth := sliceNodes nodes (base + htL l) hl
          let nextRoot ← verifyTreeM l tree leaf hl (htVf vHt) chains auth
          verifyHtScanLoop nodes ctrsHt rem tree nextRoot

/-- The 2,996-byte verifier. -/
def verifyScanIdeal (input : Message × PublicKey × ScanWire.Short) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, s) := input
  match decodeSig (ScanWire.expand0 s) with
  | none => pure none
  | some p => do
      let hAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
      match decodeHMsg hAns with
      | none => pure none
      | some gd => do
          let forestRoot ← bgsVerifyFtsM gd p.nodes
          let topRes ← verifyHtScanLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
          match topRes with
          | none => pure none
          | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none

def programs : Programs sizes
  | .keygen, sk => keygenIdeal sk
  | .sign, x => (Option.map ScanWire.pack) <$> signIdeal x
  | .verify, input => verifyScanIdeal input

theorem compressionLimit_numeric : 5024 * SCAN_VERIFY_MAX_BLOCKS ≤ 4121 * 2996 := by decide

/-! ### Compression-block bound of the scan verifier -/

/-- A first-success search over one-block queries spends at most `fuel` blocks. -/
theorem compBlocks_searchLoop_le {β : Type} (h : Hash) (inputs : Nat → Query)
    (decode : BitVec 256 → Option β) (hb : ∀ c, (inputs c).blocks = 1) :
    ∀ fuel ctr0, compBlocks h (searchLoop inputs decode fuel ctr0) ≤ fuel := by
  intro fuel
  induction fuel with
  | zero => intro _; simp [searchLoop]
  | succ fuel ih =>
    intro ctr0
    unfold searchLoop
    rw [compBlocks_bind, compBlocks_hQuery, hb, evalWithAnswerFn_hQuery]
    cases decode (h (inputs ctr0)) with
    | some v => simp
    | none => have := ih (ctr0 + 1); dsimp only; omega

theorem compBlocks_searchLoop_wots_le (h : Hash) (l tree leaf : Nat) (root : Node) (fuel ctr0 : Nat) :
    compBlocks h (searchLoop (fun c => wireHWots l tree leaf c root) (decodeWots l) fuel ctr0) ≤ fuel :=
  compBlocks_searchLoop_le h _ _ (fun c => blocks_wireHWots l tree leaf c root) fuel ctr0

/-- Cumulative scan-verify blocks of the top `rem` HT layers
    (`SCAN_FUEL + htV l + 6 + htHeight l` per layer, i.e. `htVerBound` plus `3` per layer). -/
def htScanBound : Nat → Nat
  | 0 => 0
  | 1 => 702
  | 2 => 1328
  | 3 => 1727
  | _ => 2126

theorem compBlocks_verifyHtScanLoop_le (h : Hash) (nodes : Fin TOTAL_NODES → Node)
    (ctrsHt : Fin D_LAYERS → BitVec 24) :
    ∀ rem remPos curRoot, rem ≤ D_LAYERS →
      compBlocks h (verifyHtScanLoop nodes ctrsHt rem remPos curRoot) ≤ htScanBound rem := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [verifyHtScanLoop, htScanBound]
  | succ rem ih =>
    intro remPos curRoot hrem
    have hcases : rem = 0 ∨ rem = 1 ∨ rem = 2 ∨ rem = 3 := by unfold D_LAYERS at hrem; omega
    simp only [verifyHtScanLoop]
    rw [compBlocks_bind]
    have hs := compBlocks_searchLoop_wots_le h (D_LAYERS - (rem + 1))
      (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
      curRoot SCAN_FUEL (ctrsHt ⟨D_LAYERS - (rem + 1), by unfold D_LAYERS; omega⟩).toNat
    split
    · next hw =>
      simp only [compBlocks_pure]
      have hpos : SCAN_FUEL ≤ htScanBound (rem + 1) := by
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      omega
    · next c vHt hw =>
      rw [compBlocks_bind, compBlocks_verifyTreeM]
      simp only [sliceNodes, List.length_map, List.length_range]
      have hdec := (evalWithAnswerFn_searchLoop_some h _ _ _ _ c vHt hw).2.2
      rw [htVf_sum ((decodeWots_some_iff _ _ vHt).mp hdec).2]
      have hih := ih (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1)))
        (evalWithAnswerFn h (verifyTreeM (D_LAYERS - (rem + 1))
          (remPos / 2 ^ htHeight (D_LAYERS - (rem + 1))) (remPos % 2 ^ htHeight (D_LAYERS - (rem + 1)))
          (htHeight (D_LAYERS - (rem + 1))) (htVf vHt)
          (sliceNodes nodes (htSigBase (D_LAYERS - (rem + 1))) (htL (D_LAYERS - (rem + 1))))
          (sliceNodes nodes (htSigBase (D_LAYERS - (rem + 1)) + htL (D_LAYERS - (rem + 1)))
            (htHeight (D_LAYERS - (rem + 1)))))) (by omega)
      refine le_trans (Nat.add_le_add hs (Nat.add_le_add_left hih _)) ?_
      rcases hcases with rfl | rfl | rfl | rfl <;> decide

/-- Verification uses at most 2,453 compression blocks. -/
theorem compBlocks_verifyScanIdeal_le (h : Hash) (input : Message × PublicKey × ScanWire.Short) :
    compBlocks h (verifyScanIdeal input) ≤ SCAN_VERIFY_MAX_BLOCKS := by
  rcases input with ⟨msg, pk, s⟩
  unfold verifyScanIdeal
  dsimp only
  cases hdec : decodeSig (ScanWire.expand0 s) with
  | none => dsimp only; simp
  | some p =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, blocks_wireHMsg, evalWithAnswerFn_hQuery]
    cases hd : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg)) with
    | none => simp [SCAN_VERIFY_MAX_BLOCKS]
    | some gd =>
      dsimp only
      rw [compBlocks_bind, compBlocks_bgsVerifyFtsM, compBlocks_bind]
      have hht4 := compBlocks_verifyHtScanLoop_le h p.nodes p.ctrsHt D_LAYERS gd.pos.toNat
        (evalWithAnswerFn h (bgsVerifyFtsM gd p.nodes)) le_rfl
      have hb : htScanBound D_LAYERS = 2126 := rfl
      rw [hb] at hht4
      split
      · simp only [compBlocks_pure, BGS_VERIFY_BLOCKS, SCAN_VERIFY_MAX_BLOCKS]; omega
      · split_ifs <;> simp only [compBlocks_pure, BGS_VERIFY_BLOCKS, SCAN_VERIFY_MAX_BLOCKS] <;> omega

end ShrincsGolfCandidate.Bgs4.ScanSpec
