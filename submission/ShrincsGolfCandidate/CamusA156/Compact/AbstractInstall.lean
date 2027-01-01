-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Substitute


set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv OracleComp A156.Images A156.Yukon A156.Assembly
attribute [local irreducible] keygenImage verifyImage Riscv.execute Yukon.log evalWithAnswerFn Port.reference Trace.play
variable {im : Image} {budget : Nat}

variable (signer : Image)

def install (im : Image) := submitted (impl keygenImage signer im)

theorem as_reference (key : Image) {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748}
    (same : Images.Agrees im (.verify m pk sig)) (h : Hash) :
    let q := (submitted (impl key signer im)).run .verify (m,pk,sig)
    (A156.Yukon.log h q,(evalWithAnswerFn h q).output) =
      Trace.play h (Port.reference (.verify m pk sig)) := by
  have e := same h
  change (A156.Yukon.log h (machineRun (solo im) (.verify m pk sig)),
    ((evalWithAnswerFn h (machineRun (solo im) (.verify m pk sig))).output.map id)) = _ at e
  rw [Option.map_id] at e
  exact e

theorem substitute (key old : Image) (oldOK : ∀ m pk sig, Images.Agrees old (.verify m pk sig))
    (good : Price.Correct im budget) :
    Same (impl key signer im) (impl key signer old) := by
  intro h p x
  cases p with
  | keygen => exact ⟨rfl,rfl⟩
  | sign => exact ⟨rfl,rfl⟩
  | verify =>
    rcases x with ⟨m,pk,sig⟩
    have a := as_reference signer key (good.agrees m pk sig) h
    have b := as_reference signer key (oldOK m pk sig) h
    have both := a.trans b.symm
    have log := congrArg Prod.fst both
    have out := congrArg Prod.snd both
    exact ⟨log,out⟩

theorem verify_resources (key : Image) (good : Price.Correct im budget) :
    (submitted (impl key signer im)).VerificationCycles budget ∧
    (submitted (impl key signer im)).VerificationCompressionLimit := by
  constructor
  · rintro h ⟨m,pk,sig⟩
    exact good.cycles h m pk sig
  · rintro h ⟨m,pk,sig⟩
    exact (Nat.mul_le_mul_left 5024 (good.compress h m pk sig)).trans
      (by decide : 5024 * 2249 ≤ 4121 * 2748)

theorem preserve_time (key old : Image) (prev : (submitted (impl key signer old)).Termination)
    (good : Price.Correct im budget) (limit : budget ≤ 549600) :
    (submitted (impl key signer im)).Termination := by
  intro h p x
  cases p with
  | keygen => exact prev h .keygen x
  | sign => exact prev h .sign x
  | verify => exact ((verify_resources signer key good).1 h x).trans_lt (limit.trans_lt (by decide))

theorem install_cert (key old : Image) (oldOK : ∀ m pk sig, Images.Agrees old (.verify m pk sig))
    (keyFit : key.byteSize < MAX_PROGRAM_BYTES) (good : Price.Correct im budget) (limit : budget ≤ 549600)
    (small : im.byteSize < MAX_PROGRAM_BYTES) (fit : signer.byteSize < MAX_PROGRAM_BYTES)
    (cert : Certificate (submitted (impl key signer old)) 530708) :
    Certificate (submitted (impl key signer im)) budget := by
  have same := substitute signer key old oldOK good
  have res := verify_resources signer key good
  have cap : budget ≤ (submitted (impl key signer im)).sizes.signature * VERIFICATION_CYCLES_PER_BYTE := by
    rw [Images.bytes_bound]
    exact limit.trans (by decide)
  exact @ShrincsGolf.Certificate.mk (submitted (impl key signer im)) budget
    (@Images.admission key signer im keyFit fit small)
    (Same.complete same cert.completeness)
    (Same.budgets same cert.compressionBudgets) res.1 cap res.2
    (Same.secure same cert.security)
    (preserve_time signer key old cert.termination good limit)

end A156.Compact
