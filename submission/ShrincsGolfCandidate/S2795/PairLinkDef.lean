import ShrincsGolfCandidate.S2795.PairLink
import ShrincsGolfCandidate.S2795.PairMid
import ShrincsGolfCandidate.S2795.PairLastMid
set_option debug.skipKernelTC true
/-! # What the kernel programs of rounds 0 and 1 must prove (`PairLinkDef.lean`)

`L1T.Ok`, `R0T.Ok 28`: local laws (`r1_*` and `L0_ok` of `ErAll.lean`). `Num1`: the numerical facts of round 1 at load `q`, for the integers `S2 q` of `PairMid.lean`. `Cert`: `Num1` and the round-0 sum `r0B`. All weights are the numbers of `ErAll.lean`. -/
namespace P512P
open Finset
open P512S

/-- Local tables of round 1. -/
structure L1T where
  KO : Tb3
  KV : Tb3
  K0 : Tb3
  B0 : Tb3
  B1 : Tb3
  F0 : Tb3
  F1 : Tb3
  KH : L16 → Tb3
  KD : L16 → Tb3
  T : L16 → Tb4
  T8 : Tb4
  S : L16 → Tb4
  S8 : Tb4
  J : Tb4
/-- Their laws, as in `ErAll.lean`. -/
structure L1T.Ok (L : L1T) : Prop where
  kO : K2OK 28 (1536 / 1024) L.KO
  kV : K2OK 28 (1382 / 1024) L.KV
  k0 : KWOK 28 (1292 / 1024) 1 L.K0
  b0 : KWOK 28 (2640 / 1024) (1058 / 1024) L.B0
  b1 : KWOK 28 (3656 / 1024) 1 L.B1
  f0 : KWOK 28 (1409 / 1024) (1058 / 1024) L.F0
  f1 : KWOK 28 (1409 / 1024) 1 L.F1
  kH : KPOK 28 (1229 / 1024) (3994 / 1024) L.KH
  kD : KPOK 28 (1229 / 1024) (1229 / 1024) L.KD
  t : TDOK 28 (1229 / 1024) L.T
  t8 : ∀ z : ℚ, 0 ≤ z → z ≤ 1058 / 1024 → T8OK 28 z L.T8
  s : SDOK 28 (1229 / 1024) L.S
  s8 : ∀ z : ℚ, 0 ≤ z → z ≤ 1058 / 1024 → S8OK 28 z L.S8
  j : J1OK 28 (1382 / 1024) L.J

/-- Data of one load. `W` to `Y`: the tables of `S2 q`, raised until they are closed. `u1`, `u2`: weights of the merge families. `w`, `w8`: roots of second moments. `MO` to `PD`: output of round 1. -/
structure Dt1 where
  W : Tab
  G : Tab
  VX : Tab
  VO : Tab
  Y : Tab
  u1 : ℚ
  u2 : ℚ
  w : ℕ → Tb4
  w8 : ℕ → Tb4
  MO : Tab
  MT : Tab
  U : Tb4
  V0 : Tb4
  V1 : Tb4
  V2 : Tb4
  V3 : Tb4
  V4 : Tb4
  PH : Tab
  PD : Tab
/-- The output of round 1, with the weights that `W1` of `ErAll.lean` asks for. -/
def Dt1.X (D : Dt1) : R1T where
  MO := D.MO
  MT := D.MT
  U := D.U
  fH := [⟨D.V0, 3431 / 1024, 1233 / 1024, 1058 / 1024⟩, ⟨D.V1, 4, 1256 / 1024, 1102 / 1024⟩, ⟨D.V2, 4, 1353 / 1024, 1073 / 1024⟩]
  fD := [⟨D.V3, 4, 1179 / 1024, 1102 / 1024⟩, ⟨D.V4, 4, 1213 / 1024, 1073 / 1024⟩]
  PH := D.PH
  PD := D.PD
  kO := 1382 / 1024
  kM := 1434 / 1024
  kU := 1229 / 1024
  kb := 4
  kh := 1229 / 1024

/-- The families of `S`: different last leaves (`F1`, `F2`), same last leaf and different groups (`G1`, `G2`). -/
noncomputable def F1 (S : St) : Fam := famQ S.f1 S.g1
noncomputable def F2 (S : St) : Fam := famQ S.f2 S.g2
noncomputable def G1 (S : St) : Fam := famQ S.n1 S.h1
noncomputable def G2 (S : St) : Fam := famQ S.n2 S.h2
/-- Same group, different owners. -/
noncomputable def E2 (S : St) (x y : ℕ) : ℚ := ((ShrincsGolfCandidate.M167_2832.SplitFast.nth 0 (ShrincsGolfCandidate.M167_2832.SplitFast.nth [] S.E x) y : ℕ) : ℚ) * 1048577 / 2 ^ (S.eE + 20)
/-- `u1` for `F1`, `u2` for `F2`. -/
noncomputable def Dt1.u (D : Dt1) (S : St) (f : Fam) : ℚ := @ite _ (f = F1 S) (Classical.propDecidable _) D.u1 D.u2
/-- The 15 other leaves of one group: `T` sums the 14 far leaves, `T8` is the leaf `l + 8`. -/
noncomputable def Dt1.m (D : Dt1) (S : St) (T T8 : ℕ → ℕ → ℚ) (s H O : ℕ) : ℚ := dmV (k1Q PD0.KT) D.W D.G [F1 S, F2 S] (D.u S) [G1 S, G2 S] T (fun _ => T8) s H O

/-- **Round 1 at load `q`, all numerical facts.** -/
structure Num1 (q : ℕ) (S : St) (L : L1T) (D : Dt1) : Prop where
  -- tables of round 2, raised
  rW : ∀ a b h, a + b + h ≤ q → tabQ S.W S.eW a b h ≤ D.W a b h
  rG : ∀ a b h, a + b + h ≤ q → tabQ S.X S.eG a b h ≤ D.G a b h
  rV : ∀ a b h, a + b + h ≤ q → tabQ S.V S.eV a b h ≤ D.VX a b h
  rO : ∀ a b h, a + b + h ≤ q → tabQ S.O S.eO a b h ≤ D.VO a b h
  rY : ∀ a b h, a + b + h ≤ q → tabQ S.Y S.eY a b h ≤ D.Y a b h
  yW : YOk q D.W
  yG : YOk q D.G
  cW : HClo q (1229 / 1024) D.W
  cG : HClo q (1229 / 1024) D.G
  cV : HClo q (1382 / 1024) D.VX
  cO : HClo q (1536 / 1024) D.VO
  yb : YClo q (3994 / 1024) D.Y
  yh : HClo q (1229 / 1024) D.Y
  u1 : (F1 S).u ≤ D.u1 ∧ (F1 S).v ≤ 1229 / 1024 * D.u1
  u2 : (F2 S).u ≤ D.u2 ∧ (F2 S).v ≤ 1229 / 1024 * D.u2
  w : Rt q (fun a b x z => ∑ e ∈ E14, L.S e a b x z) D.w
  w8 : Rt q L.S8 D.w8
  -- output of round 1
  ok : D.X.Ok q
  pH : PrOK q (14 / 16) L.KH D.Y D.PH
  pD : PrOK q ((12 + 2 * (1229 / 1024)) / 16) L.KD D.Y D.PD
  dO : ∀ a b h, a + b + h ≤ q → ∑ x ∈ range (a + b + 1), L.KO a b x * b16 (14 / 16) D.VO x h (q - a - b - h) +
    D.m S (fun x z => ∑ e ∈ E14, L.T e a b x z) (L.T8 a b) (a + b) h (q - a - b - h) ≤ D.MO a b h
  dV : ∀ a b h, a + b + h ≤ q → ∑ x ∈ range (a + b + 1), L.KV a b x * b16 (14 / 16) D.VX x h (q - a - b - h) +
    D.m S (fun x z => ∑ e ∈ E14, L.T e a b x z) (L.T8 a b) (a + b) h (q - a - b - h) ≤ D.MT a b h
  dU : ∀ a a' c H, a + a' + c + H ≤ q → ∑ x ∈ range (a + a' + c + 1), L.J a a' c x * b16 (14 / 16) D.VX x H (q - (a + a' + c) - H) +
    D.m S (D.w a a' c) (D.w8 a a' c) (a + a' + c) H (q - (a + a' + c) - H) ≤ D.U a a' c H
  v0 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 L.K0 (E2 S) a b a' b' ≤ D.V0 a b a' b'
  v1 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 L.B0 (G1 S).E a b a' b' ≤ D.V1 a b a' b'
  v2 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 L.B1 (G2 S).E a b a' b' ≤ D.V2 a b a' b'
  v3 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 L.F0 (G1 S).E a b a' b' ≤ D.V3 a b a' b'
  v4 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 L.F1 (G2 S).E a b a' b' ≤ D.V4 a b a' b'

/-- **The certificate of rounds 0 and 1** at load `q`, for `2 go` groups of `g` first owners: round 1 (`Num1`), and round 0 is at most `B`. -/
def Cert (L : L1T) (L0 : R0T) (q go g : ℕ) (B : ℚ) : Prop := ∃ D : Dt1, Num1 q (S2 q) L D ∧ r0B q go g D.X L0 ≤ B
end P512P
