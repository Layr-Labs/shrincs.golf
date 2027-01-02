-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.KeyPrefix
noncomputable section
namespace A156.OracleCost
open ShrincsGolf A156.Trace A156.Frozen A156.Paid
local notation "W" => A156.Window.World
def signBlocks (sk : SecretKey) (m : ShrincsGolf.Message) (h : W) :=
 blocks (play h (signFull Frozen.Wire.pack sk m)).1
end A156.OracleCost
end
