import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard
import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard

set_option Elab.async false
namespace F5Caps2833.Occupancy.FastLoc
set_option autoImplicit false
open private r0 r1 from ShrincsGolfCandidate.Caps2833.Occupancy.FastLoc in
def packed (r:Bool) (j k:Nat):Nat:=(if r then r1 else r0) j k
theorem entry_packed (r:Bool) (j i:Nat) : entry r j i= (packed r j (i/8) >>> (225*(i%8)))%2^225 := rfl
end F5Caps2833.Occupancy.FastLoc
