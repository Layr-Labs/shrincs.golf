import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.TreeLeafField

/-! # Native instances for the cold tree proofs (FTS-N, PR 898 port)

- `Fact (FieldAt emuSignImage NAT_PC_mulmod)` (= LEAF's `Fact NatField`, `NatField` is an abbrev in TreeCold1);
- `SeedD.SeedAt emuSignImage NAT_PC_SG_seed_d` (PR 898's `SG_seed_d` at 0x31b8, unit A/D layout). -/

namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.SgVm

instance natFieldFact : Fact (FieldAt emuSignImage NAT_PC_mulmod) := ⟨SgNat.fieldAt_nat⟩

instance seedAtNat : SeedD.SeedAt emuSignImage NAT_PC_SG_seed_d := ⟨codeAt_NAT_SG_seed_d⟩

end ShrincsGolfCandidate.S2769.Machine
