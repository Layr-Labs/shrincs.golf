-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.FirSum1B
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.FirSum1C
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.FirSum1D
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
open FirSum1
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
private theorem sum_checked : Work 3845573 4086 2062 2062 0 S (S*3845573/D+1) 0 0x15a24beef1a7b3b34844eb4220f38205fad8f5b9b039189c37b9b55d917d55b70603eb9eeedd380c73258056cb5d0f9257fc4d17af538d752723fbb590d965c282c5023aad7509ed0b4997b1dff5368bbb783af6ce8e1cd3d74eaa19a9196c3cfef1b61da36b3aebb8f1aa3cb27fa56b03300533b11d52e8dc7d2313ca10fc4a9e47c7f2c544f2ff42a273c9163af82162324b574eb184768d18c6af33d63731486acdedfd73aa7e1e82dfdb20803b49257bf8c40d907311193324bd1b9f94e27ac4d9a7b03193ef1356172e33f41faf28fe4762b9a28e378958 := by
  apply next_block 2012 block0
  apply next_block 1952 block50
  apply next_block 1882 block110
  apply next_block 1802 block180
  apply next_block 1712 block260
  apply next_block 1602 block350
  apply next_block 1472 block460
  apply next_block 1302 block590
  apply next_block 1092 block760
  apply next_block 822 block970
  apply next_block 482 block1240
  apply next_block 0 block1580
  apply last_block
  decide +kernel
theorem s1_0 : check 3 3013 1114582 3845573 4086 2062 46=true:=by
  apply by_sum sum_checked
  decide +kernel
end A156.MatchCheck
end
