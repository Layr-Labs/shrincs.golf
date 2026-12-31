-- Modified 2026-12-18 by Kasimir for the paired HT0 signer.
-- Modified 2026-12-17. Use PiHiker's shared conversion from Sikloon-btc PR 1002 and expose the existing fold code to both images.
-- PiHiker, 2026-12-16. One coefficient decoder for all four signer layers.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.TreeField
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Scheme (htCoefQuery htCoefM htCoefM_eq)
open ShrincsGolfCandidate.S2769 (wireHtCall htCalls coefsOf htCoefs)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open FieldRun (read_reg wof)
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
abbrev sharedEntry (l : Fin 4) : Word := BitVec.ofNat 64 (0x1444 + 16*l.val)
def shortHead (l : Fin 4) : List (BitVec 32) :=
  [![0x00041ab7#32, 0x00042ab7#32, 0x00041ab7#32, 0x00041ab7#32] l,
   ![0x340a8a93#32, 0x760a8a93#32, 0x1a0a8a93#32, 0x4c0a8a93#32] l,
   ![0x13200b93#32, 0x27300b93#32, 0x11800b93#32, 0x14900b93#32] l,
   ![0x0340006f#32, 0x0240006f#32, 0x0140006f#32, 0x0040006f#32] l]
def shortInit : List (BitVec 32) :=
  [0x00040a37#32,0x000a0a13#32,0x00044b37#32,0x00200c37#32,0xfffc0c13#32,0x08700c93#32]
shrincs_block fixedInit := symRun {} shortInit 0x1484#64 6
shrincs_block cfgHead0 := symRun {} (shortHead 0) 0x1444#64 4
shrincs_block cfgHead1 := symRun {} (shortHead 1) 0x1454#64 4
shrincs_block cfgHead2 := symRun {} (shortHead 2) 0x1464#64 4
shrincs_block cfgHead3 := symRun {} (shortHead 3) 0x1474#64 4
end ShrincsGolfCandidate.S2769.Machine.TreeField
-- The PR 998 table generator by RKursatV, as used in Sikloon-btc PR 1008.
namespace ShrincsGolfCandidate.S2769.Machine.FoldGen
def tabCode : List (BitVec 32) := [
  0x00900713#32, 0x00015283#32, 0x00210113#32, 0x00052023#32, 0x00450513#32, 0x00003337#32, 0x5c030313#32, 0x00060393#32,
  0x00000e13#32, 0x02de7e33#32, 0x001e0e13#32, 0x00f2fe93#32, 0x01de0e33#32, 0x00fe7e13#32, 0x0042d293#32, 0x01cf1eb3#32,
  0x01d36333#32, 0x03fe0eb3#32, 0x006e8eb3#32, 0x01d52023#32, 0x00450513#32, 0xfff38393#32, 0xfc0396e3#32, 0xfff70713#32,
  0xfa0712e3#32, 0x00052023#32, 0x00450513#32, 0x00008067#32]
theorem tabCode_length : tabCode.length = 28 := rfl
end ShrincsGolfCandidate.S2769.Machine.FoldGen
