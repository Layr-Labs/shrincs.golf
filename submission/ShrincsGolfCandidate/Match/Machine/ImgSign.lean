import ShrincsGolfCandidate.Match.Machine.ImgSignLayout1
import ShrincsGolfCandidate.Match.Machine.ImgSignLayout2
import ShrincsGolfCandidate.Match.Machine.ImgSignLayout3
import ShrincsGolfCandidate.Match.Machine.ImgSignLayout4
import ShrincsGolfCandidate.Match.Machine.ImgSignLayout5
import ShrincsGolfCandidate.Match.Machine.ImgSignLayout6

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem wotsAt_SG : WotsAt signImage SG_PC_divmod_128_64 := ⟨codeAt_SG_divmod_128_64, codeAt_SG_unrank_wots, codeAt_SG_unrank_half⟩

end ShrincsGolfCandidate.S2769.Machine
