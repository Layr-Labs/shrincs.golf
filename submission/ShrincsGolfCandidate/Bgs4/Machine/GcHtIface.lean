import ShrincsGolfCandidate.Bgs4.Machine.SignStart
import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign
import ShrincsGolfCandidate.Bgs4.Machine.SignSigCodec
import ShrincsGolfCandidate.Bgs4.Machine.GcTable

/-!
# Gate carry (`S = 2,890 B`): the hypertree-phase interface (`GcHtIface.lean`)

`HtSpecG` is what `SignTrial` / `SignProof` consume from the hypertree phase of the gate-carry signer:
`signCode[214..301)` with the layer-`3` hooks (sign word `231` → `gsib`, `296` → `gtree`) lockstep-simulates
`Scheme.signHtLoopEG skSeed tbl`, given the top table in `TBL` (`GcTable.TblAt`). The postcondition `HtPostG` is the
pre-gate-carry `SignHt.HtPost` verbatim (same footprint `htMemG` = `SignHt.htMem`, same clobbers `htClobG` =
`SignHt.htClob`), so the table survives the phase (`htMemG` avoids `[0x20000, 0x28000)`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.GcHtIface

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.SignStart

/-- `NARR` slots `i..j` (as `SignHt.narrRng`). -/
def narrRngG (i j : Nat) : Nat × Nat := (0x3000 + 32 * i, 0x3000 + 32 * j + 24)

/-- Footprint of the hypertree phase (as `SignHt.htMem`). -/
def htMemG : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1300, 0x1318), (0x1358, 0x1388), (0x1600, 0x1740), (0x2800, 0x2980),
   (0x2a00, 0x2a80), (SIGN_SEL_LO - 48, SIGN_SEL_LO), narrRngG 8 11, narrRngG 61 140, narrRngG 144 180]

/-- Registers the hypertree phase may change (as `SignHt.htClob`). -/
def htClobG : List Reg :=
  [.x1, .x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21,
   .x22, .x26, .x27, .x28, .x29, .x30, .x31]

/-- Postcondition of the hypertree phase (as `SignHt.HtPost`). -/
def HtPostG (sk : SecretKey) (msg : Message) (pos : Nat) (s t : MachineState)
    (res : Sum Nat (List Node × List Node × List Node × List Nat)) : Prop :=
  SignStatic sk msg t ∧ MemEqOutside htMemG s t ∧ RegsPreserved htClobG s t ∧
  match res with
  | Sum.inl l => t.pc = AutoLayout.SG_PC_memo_reject ∧ l < 4 ∧ t.getReg .x3 = BitVec.ofNat 64 l ∧
      t.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos)
  | Sum.inr (s1s, oths, auths, ctrs) => t.pc = 0x1484#64 ∧
      s1s.length = 4 ∧ oths.length = 80 ∧ auths.length = 37 ∧ ctrs.length = 4 ∧
      (∀ l < 4, NarrAt t (8 + l) (s1s.getD l 0)) ∧ (∀ j < 80, NarrAt t (61 + j) (oths.getD j 0)) ∧
      (∀ j < 37, SignSigCodec.NarrAtSign t (144 + j) (auths.getD j 0)) ∧
      (∀ l < 4, t.getMem (BitVec.ofNat 64 (0x1350 + 8 * (1 + l))) =
          BitVec.ofNat 64 (ctrs.getD l 0 % htWireRadix l) ∧
        ctrs.getD l 0 < HT_RES_SPACE)

/-- **Hypertree interface (gate carry).** From sign word `214` (`pc = 0x1358`) with the signer statics, the top table
    in `TBL`, `tp = pos` and the forest children in `CHILD`, the hypertree phase lockstep-simulates
    `signHtLoopEG skSeed tbl` (layer `3`: sibling leaf and auth path read from `TBL`, target leaf by `leafSkipM`), within
    `HS` steps / `HC` cycles. -/
def HtSpecG (sk : SecretKey) (msg : Message) (HS HC : Nat) : Prop :=
  ∀ (pos : Nat) (cur : Node × Node) (tbl : Nat → Nat → BitVec 256) (s : MachineState), pos < POS_LIMIT →
    s.pc = 0x133c#64 → SignStatic sk msg s → GcTable.TblAt s tbl → s.getReg .x4 = BitVec.ofNat 64 pos →
    BuildTree.ChildAt s cur.1 cur.2 →
    SimRun signImage s (signHtLoopEG (skSeedOf sk) tbl D_LAYERS pos cur [] [] [] []) HS
      (fun t res c => HtPostG sk msg pos s t res ∧ c.steps ≤ HS ∧ c.cycles ≤ HC)

end ShrincsGolfCandidate.Bgs4.Machine.GcHtIface
