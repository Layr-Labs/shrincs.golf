-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.FirSum2B
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.FirSum2C
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.FirSum2D
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
open FirSum2
private structure Work (m z g r k a y u value : Nat) : Prop where
  eq : u + phiU m z g r k a y = value

private theorem next_block {m z g len k a y u a' y' u' total : Nat}
    (r : Nat) (h : segment m z g len k a y u = (a',y',u'))
    (e : Work m z g r (k+len) a' y' u' total) :
    Work m z g (r+len) k a y u total :=
  ⟨join_segment r h e.eq⟩

private theorem last_block {m z g k a y u total : Nat}
    (e : u + 2 * (a * expFast y g 0 S / S + 1) = total) :
    Work m z g 0 k a y u total := by
  constructor
  rw [phiU, ← expFast_eq]
  exact e

private theorem by_sum {b n T mn zn f e val : Nat}
    (p : Work mn zn f f 0 S (S*mn/D+1) 0 val)
    (q : (let L:=exL (2 ^ b * mn) n 0 S
          Nat.ble (powU b val * S * D ^ T * 2 ^ (e + 10))
            (1023 * zn ^ T * (L * L)) && Nat.ble 1 L && Nat.ble 1 zn && Nat.ble zn D &&
            Nat.ble (2 * mn) ((f + 1) * D)) = true) : check b n T mn zn f e = true := by
  have hh := p.eq
  rw [Nat.zero_add] at hh
  unfold check
  rw [hh]
  exact q
private theorem sum_checked : Work 4688816 4088 2494 2494 0 S (S*4688816/D+1) 0 0x38512181f001f543fde6c65949a671dd7edb93a43cae21825096ae020288977be3a6a0283c937700885d34c64d03faff70da73a7632017419e0e827c18dca6e07118dd3699545aafe15617ff02feee40a99fe3004df8f15e3d43d3b5903494e5fe9ff386fc0d09212c7b481bcae75193f7b1b5ccfb6cf280abb8dd1db0c2dd420eb2043cb67cb0870e060da23b3012d948af9b6c75c1f052b6a3f2b2169b68848fb7a044a7ee2a162dcec369a694fca743c01ef8e447895bed1ce372849536ba7d6936c5a74b10a62728b0748d283b2a598e282836b518cfccaa08256b6d29aee516597524a91818d96855073d3d9199b0427f2cc318c6c152b29087c82b507938edf9e4882844 := by
  apply next_block 2444 block0
  apply next_block 2384 block50
  apply next_block 2314 block110
  apply next_block 2234 block180
  apply next_block 2144 block260
  apply next_block 2034 block350
  apply next_block 1904 block460
  apply next_block 1734 block590
  apply next_block 1524 block760
  apply next_block 1254 block970
  apply next_block 914 block1240
  apply next_block 484 block1580
  apply next_block 0 block2010
  apply last_block
  decide +kernel
theorem s2_0 : check 3 3714 1698244 4688816 4088 2494 50=true:=by
  apply by_sum sum_checked
  decide +kernel
end A156.MatchCheck
end
