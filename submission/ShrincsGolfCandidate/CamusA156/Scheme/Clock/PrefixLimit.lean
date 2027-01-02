-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OracleVerification16
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.EntryContract
set_option autoImplicit false
section
namespace A156.Clock.Local
open ShrincsGolf ShrincsGolf.Riscv OracleComp A156.Images
open A156.Flow A156.Paid A156.Trace A156.Port A156.Yukon
def Prefixes (i : Implementation) : Prop :=
 ∀ (h : Hash) (m : ShrincsGolf.Message) (pk : Key) (sig : Signature),
  (log h (machineRun i (.verify m pk sig))) <+:
  (play h (reference (.verify m pk sig))).1
theorem limits {i : Implementation} (ok : Prefixes i) (h : Hash)
    (m : ShrincsGolf.Message) (pk : Key) (sig : Signature) :
    (log h (machineRun i (.verify m pk sig))).length ≤ 2243 ∧
    (check i h m pk sig).compressions ≤ 2243:=by
  obtain ⟨rest,eq⟩:=ok h m pk sig
  have cap:=verify_ceiling h pk m sig
  simp only [← eq,List.length_append,blocks,List.map_append,List.sum_append] at cap
  have paid : (check i h m pk sig).compressions =
      blocks (log h (machineRun i (.verify m pk sig))) :=
    (run_priced (submitted i) h .verify (m,pk,sig)).1
  rw [paid]
  exact ⟨Nat.le_trans (Nat.le_add_right _ _) cap.1,Nat.le_trans (Nat.le_add_right _ _) cap.2⟩
theorem from_prefixes (key sign : Image)
   (obs : ReadContract (submitted (impl key sign verifyImage)))
   (ok : Prefixes (impl key sign verifyImage)) :
   (submitted (impl key sign verifyImage)).VerificationCycles 547000 ∧
   (submitted (impl key sign verifyImage)).VerificationCompressionLimit:=by
 constructor
 · refine verify_limit _ rfl obs ?_
   intro h x
   exact (limits ok h x.1 x.2.1 x.2.2).2
 intro h x
 have price:=(limits ok h x.1 x.2.1 x.2.2).2
 change 5024 * (check (impl key sign verifyImage) h x.1 x.2.1 x.2.2).compressions ≤ 4121 * 2735
 omega
end A156.Clock.Local
end
section
namespace A156.Clock.Local.Layer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon
variable (key sign : Image)
theorem resources (bound : StoreBound key sign)
  (ok : Prefixes (impl key sign verifyImage)) :
  (submitted (impl key sign verifyImage)).VerificationCycles 547000 ∧
  (submitted (impl key sign verifyImage)).VerificationCompressionLimit :=
 from_prefixes key sign (local_contract key sign bound) ok
end A156.Clock.Local.Layer
end

