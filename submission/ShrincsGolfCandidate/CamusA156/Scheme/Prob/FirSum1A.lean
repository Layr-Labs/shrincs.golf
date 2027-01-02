-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
section
namespace A156.MatchCheck
namespace FirSum1
noncomputable def segment (m z g : Nat) (len : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat × Nat × Nat)
    (fun _ a y u => (a,y,u))
    (fun _ recFn k a y u =>
      recFn (Nat.succ k)
        (Nat.succ (Nat.div (Nat.mul a m) (Nat.mul D (Nat.succ k))))
        (Nat.succ (Nat.div (Nat.mul y z) D))
        (Nat.add u (Nat.succ (Nat.div (Nat.mul a (expFast y g 0 S)) S)))) len

theorem sum_segment (m z g len r k a y u : Nat) :
    let q := segment m z g len k a y u
    u + phiU m z g (r+len) k a y =
      q.2.2 + phiU m z g r (k+len) q.1 q.2.1 := by
  induction len generalizing k a y u with
  | zero => rfl
  | succ len ih =>
    rw [← Nat.add_assoc r len 1, phiU, ← expFast_eq, ← Nat.add_assoc u]
    rw [show k+(len+1)=k+1+len by omega]
    exact ih _ _ _ _

theorem join_segment {m z g len k a y u a' y' u' total : Nat}
    (r : Nat) (h : segment m z g len k a y u = (a',y',u'))
    (e : u' + phiU m z g r (k+len) a' y' = total) :
    u + phiU m z g (r+len) k a y = total := by
  rw [sum_segment]
  rw [h]
  exact e
theorem block0 : segment 3845573 4086 2062 50 0 0x10000000000000000000000000000000000000000 0x3aadc50000000000000000000000000000000000001 0x0 =
    (0xb8d9ddef8a6a722a110dde341798f9aa3fa5bc100997e6a6107047d68488aea608cf967cb1fa828092eb2d8a2241438d333dacecf1c6b1,0x33ed935d2c08502ef93d8d82c6e059db09a6eb4febe,0x31473d162b8a31282f35a37cd70f8d3117063159b657fda511a6003949d106c8c2b9f4727e8bf5e2b8d396a50a67421babf15180269b164fc5b808aef3b4a499902d95d1d2e21f8c715b27af4db4712a2faa8ad11009a0c2115abd3430f747c367239cac9bd17be793225a15bef6992df3efd7476daf818ec060a22dda573fdcd3def93d98458caf6dd9287395e9e4d079d315e36b081d1f8f86e64ca2ca3638e16387632c287017c28e940ee08f83e3e2fe90077ac6bfa1f8362b77ba5e4c2592da473e28d88c5e1c73a12b5a) := by decide +kernel
theorem block50 : segment 3845573 4086 2062 60 50 0xb8d9ddef8a6a722a110dde341798f9aa3fa5bc100997e6a6107047d68488aea608cf967cb1fa828092eb2d8a2241438d333dacecf1c6b1 0x33ed935d2c08502ef93d8d82c6e059db09a6eb4febe 0x31473d162b8a31282f35a37cd70f8d3117063159b657fda511a6003949d106c8c2b9f4727e8bf5e2b8d396a50a67421babf15180269b164fc5b808aef3b4a499902d95d1d2e21f8c715b27af4db4712a2faa8ad11009a0c2115abd3430f747c367239cac9bd17be793225a15bef6992df3efd7476daf818ec060a22dda573fdcd3def93d98458caf6dd9287395e9e4d079d315e36b081d1f8f86e64ca2ca3638e16387632c287017c28e940ee08f83e3e2fe90077ac6bfa1f8362b77ba5e4c2592da473e28d88c5e1c73a12b5a =
    (0x4c4eb3437da8a7d107e5b3e5e2906369fe66a656ad64ba2b2b6838eb46d0afb9378e9fc40f116e18de234c8ebd52bc937473c0052a07287b9903527a6b48d9aa31a999624f670a95c9dcbb66e6d29cdb0bd4,0x2cd8205d6502c2115fa22d8758143afad98d9a680de,0x564e9ddaf99bd3ddcd6b6054be7c9ee3b72a4ca16c1cc05a92064402ded27667046b2bb9c0b42304c22a24edb3ccbb1b1ec21b738890456bc02788595c7a0d0ff68324ed002e74a10b06a874501148d86e779095faa1df3f2f615e3c67ecc52783111eee7a56c7ce47a6ff993de7542ffb8e0bb0df91920521742255ebfc4460c5729ae54ec721ba0c43a812cff880c758cc5ec30eb40aa1539384cca3fc5e28f098534f7709a4f2efb5ab3daa966b4bd23ec26a17ef908ca1ea723f2f1f50f9cdb6dc9b92441652b3f6596f51b428c05144f0f) := by decide +kernel
theorem block110 : segment 3845573 4086 2062 70 110 0x4c4eb3437da8a7d107e5b3e5e2906369fe66a656ad64ba2b2b6838eb46d0afb9378e9fc40f116e18de234c8ebd52bc937473c0052a07287b9903527a6b48d9aa31a999624f670a95c9dcbb66e6d29cdb0bd4 0x2cd8205d6502c2115fa22d8758143afad98d9a680de 0x564e9ddaf99bd3ddcd6b6054be7c9ee3b72a4ca16c1cc05a92064402ded27667046b2bb9c0b42304c22a24edb3ccbb1b1ec21b738890456bc02788595c7a0d0ff68324ed002e74a10b06a874501148d86e779095faa1df3f2f615e3c67ecc52783111eee7a56c7ce47a6ff993de7542ffb8e0bb0df91920521742255ebfc4460c5729ae54ec721ba0c43a812cff880c758cc5ec30eb40aa1539384cca3fc5e28f098534f7709a4f2efb5ab3daa966b4bd23ec26a17ef908ca1ea723f2f1f50f9cdb6dc9b92441652b3f6596f51b428c05144f0f =
    (0xb9c2801c5bc29f56cfd9e1404fd32bca1ab1a54084c40c24e9215057898b6c28c7ae758ccfbf6e9842df6d011a22bbf84a2e8be432c66d3ac4b8952c7400cf94a1bbe3244a92a6ffef4c4c365a8b2015f54f5f1bb74ae2e84e894180190399807fea11797f26d7472a2,0x25caa8bed48bd99f628722eef89bb6aee29658acb54,0x4a42ea646b6638b554fae308aa77ac15e0ee4bf393439ab59f63a078e38b46bb577b4509e87f30b676674827ed1265459df4ab3ad228c6d874d2a6b8a090cd7744be4a1f7e2acbe97333e325cac7fc75614cd96aec68aa58c70915a20e953556e3874a7fdeceee32b08928ed88e806592d474fb0bdae6a3e8d05c5be47d8d67ebcf9139440c075d27844dfcce2fb75eb797a4cbedb7f8b686e10934cbfd3fb5e3758757c2a099951c33190809014bb2e8d4a32bdaef4e54f39b8910b01d684cc3eb08160500b78b97814d07d5b1f4f415f1a079e00b622) := by decide +kernel
end FirSum1
end A156.MatchCheck
end
