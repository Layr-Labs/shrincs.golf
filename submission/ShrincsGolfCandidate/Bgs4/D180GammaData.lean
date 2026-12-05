import ShrincsGolfCandidate.Bgs4.D180Sel

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf

/-- 9 little-endian pairs of anchor rank and bit position (36 B), followed by
    Elias-gamma gaps (321 B, total 357 B). Bits within each byte are read LSB-first. -/
def d180GammaPacked : Nat := 0x143841eb076e06486ed731bbb27081bb5e22abb5ebe4576bd7dda053c0ac406e8538c81ae8dad7af915daf5eb3c1bb5f2157ffaf915a5f317a67d2c8a1322e601a0493b9202d2241112d576bd7af9f0516989926945b3a4d194593492694d164941bfaeb4fd7a493fada4d194ff21346524ff268c6534f7840d903bd0813ded88144b5ca109dbae5692aad5f4e0dd19618633e448c653ff49269a77f4b06922d50fa1419fd020ca7f9346534eff4ab5e67ffff55bfa4d09fd62134633f92946319fe8c6329fe8c632927e902f5d33ffebd33faebd7c6835a625ffffd3ff5d7eb4fffe5bbae4163fffffe97d2694fe9a46309ffd268ca49ffd09333fffffd6ba4633f2114318be450c653fc9a319493fffd75a7ffff5f6ba4633f48318bf60cdf4194ff463194effffffffbff5f6bff520419fec18bfa0c62f883194f6534d24ff08e80c5107b309e506780866051105f003f604bc03090395021a027c0107014900000000

def gammaByte (i : Nat) : Byte := BitVec.ofNat 8 (d180GammaPacked >>> (8 * i))

def d180GammaData : List Byte := (List.range 357).map gammaByte

theorem d180GammaData_length : d180GammaData.length = 357 := by
  simp [d180GammaData]

theorem gammaByte_eq (i : Nat) (hi : i < 357) : gammaByte i = d180GammaData.getD i 0#8 := by
  simp [d180GammaData, List.getD_eq_getElem?_getD, hi]

end ShrincsGolfCandidate.Bgs4
