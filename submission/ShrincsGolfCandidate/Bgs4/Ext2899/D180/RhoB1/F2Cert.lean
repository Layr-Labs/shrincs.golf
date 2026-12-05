import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Bridge
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Assemble
import ShrincsGolfCandidate.Fable.T1.BgsRhoTables
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_0
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_1
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_2
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_3
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_4
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_6
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_7
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Cert.f2V5_8

/-! Kernel-checked local coverage certificate. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180

attribute [local irreducible] XB XH

def f2TopLit : Nat × Nat :=
  (pk320 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x22585f0e6, 0xb5abb9ecb43a, 0x4b2299557ad20260,
      0x21b9bb0d755a673d5598, 0xfcb1ee0c469d452e14e3bd4, 0x797a80681852020234c60eb0e98,
      0x3b75bc5213cee260398679926d85d4c, 0x1d7d58d4ecfb3584d4f1434081efee4ce00,
      0xec5e1b87e909466e4d37ea5fe109afaedcfd14, 0x775797228623e98da35f0ca1647cf72b9eb08c8348,
      0x4dbe1ac0838, 0x1d74a8067f23e7c, 0xd05d69feba2e9465ce, 0x622503eaa30096b9538cba,
      0x2fc5bacf06d6cc64525e039da2, 0x17b84d61ce1dd20da70adcddae6caa, 0xbef62d94ffde7679b7772c2b4508c46ea,
      0x61010356f0e648acef45e6c66bc2cb4721ca2, 0x31a074339c34d9c84406afc6d13560f1c356a1442,
      0x19871f4402986c8d945081f5e3baf98b536401875857a, 0xe57f225504cb2, 0x5f2776bfe1534a56a,
      0x2c3588598b8327a55bb50, 0x158e92f05ac8d70e8ff2b2610, 0xac657717a24983931d252ae1dc94,
      0x576fe50454b88e5c8355dd4b32095fc0, 0x2cc5e09083e08cffd02423a9ac3d8097507c,
      0x1714a0d6a2f28d7c6949548f23b521b7fa8586f8, 0xbf4ef5c03a7c8c11f57a629be871ddfafb21eb6c6b4,
      0x637a019db72aed07400f8bf6f2221f7e69759ee78d96d10, 0x30df49bf74743b50, 0x159b75afb4b39df4c5f4,
      0xa67fbb85667399316c0baf6, 0x532907067e19b822566bc54f2c2, 0x2a4e1d879f9e83efe022d4ce5aacfaa,
      0x15c070ab118a95b380e950f7e5ae00c5e12, 0xb42c1a74c0691daa70aa563768f8b6cddfe952,
      0x5db77f79ecb6679b2eb54224afb7620b58f9389daa, 0x30ea1beb2be7bf8f74ec114126bf417c493733cd24140a,
      0x1998a3c1e57e68f2bcd22e9ac973fe9a32b50badda80cfc422], pk320 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x22585ec86, 0xb5a1e2627fb5, 0x4afe6093d7c0286d,
      0x2189489f722a031f7853, 0xf9ecfbcfdb9e9b48767aaa1, 0x77594ae0772e6a1a851bd468bb3,
      0x39f87131a81555073be4c539ce9c9d9, 0x1c820dd9fd49dc75d36dfda563bb5ad3b1b,
      0xe26d7c6fb47ef528eed967c36ce1d7fe075361, 0x713bc4c3e126972fca383d8b5a19a356653b199ce3,
      0x4da2da9f318, 0x1d26d44b8134af3, 0xcad63b85062ea71ca7, 0x5da434aed7e9d9fc9a3ec9,
      0x2c9c708896b31597e418a428bb, 0x15aaab4df3350a938353aa5ce922e9, 0xaa979f6f2d15db1a420098ccca25dffd3,
      0x54c167332ac3f775c3cf51088273036f6f991, 0x2a6b776f9c878fa07bac031c5a3b633d5249002bb,
      0x155af5b4a0a66e32c285da3ddeb87b49c3f68f229ee99, 0xe1c0d68983ff6, 0x5a6ad2a958485bb59,
      0x2851ba8ddff66c480f615, 0x12e0b9ccca68603caf8517b13, 0x914118c9fffa90a10b1b8161fd01,
      0x4706aec7815b0de717313b9aff31bcc3, 0x2320fcc37eb4a3519d6d3347fae674c08079,
      0x1185605644e3eef14bcef67d631ff15ba39a010b, 0x8cbc02f2ac82c84491e40f17f41c4d02b7cfc335961,
      0x470597b254f591457e615a8273bddd2339d63fa3035c0f3, 0x2e324a7cad3aa078, 0x132140bcd597077c13db,
      0x8a37018b5eeaa602b60aff7, 0x41258acf28ded84b7fe2a5a4ea9, 0x1f76c1d68a8a3cb2f6dd017e9579c7b,
      0xf6e8c39f44d168748b44f3c627d580f069, 0x7a649aa849115286b8a72fea49cc1d3fda5013,
      0x3d26424665b68b1a5f2e2abe26744be79150123ed1, 0x1ebd3ad351d787a029d7fc53029fa66fadcef9ce5465bb,
      0xf8771c82befabc9f5a5f061f1f55eae9940ee43fd570f5219])

private def f2Slices : List (Nat × Nat) :=
  [f2V5_0_value, f2V5_1_value, f2V5_2_value, f2V5_3_value, f2V5_4_value, f2V5_5_value, f2V5_6_value, f2V5_7_value, f2V5_8_value]

private theorem f2Slice (a : Nat) (ha : a < 9) :
    pdfs leafF2 (rows 1 4) 1 (pstep 0 a pinit) = f2Slices.getD a (0, 0) := by
  interval_cases a
  exacts [f2V5_0_eq, f2V5_1_eq, f2V5_2_eq, f2V5_3_eq, f2V5_4_eq, f2V5_5_eq, f2V5_6_eq, f2V5_7_eq, f2V5_8_eq]

theorem f2Top_lit : f2Top = f2TopLit := by
  have hsplit := pdfs_level leafF2 leafF2_zero 0 4 pinit
  change f2Top = ((List.range 9).map fun a =>
    pdfs leafF2 (rows 1 4) 1 (pstep 0 a pinit)).sum at hsplit
  rw [hsplit]
  have hmap :
      ((List.range 9).map fun a => pdfs leafF2 (rows 1 4) 1 (pstep 0 a pinit)) =
        (List.range 9).map (fun a => f2Slices.getD a (0, 0)) := by
    exact List.map_congr_left (fun a ha => f2Slice a (List.mem_range.mp ha))
  rw [hmap]
  decide +kernel

/-- Fable T1 `f2` literal (`2^96` scale). -/
def f2Lit (m v : Nat) : Nat := (ShrincsGolfCandidate.Fable.T1.BgsRhoTables.f2UbD180.getD m []).getD v 0

/-- Exact `f2` numerator read off the evaluator total. -/
def f2Num (m v : Nat) : Int := balAt XB 50 ((f2TopLit.1 : Int) - f2TopLit.2) (10 * v + (m - v))

def f2In (m v : Nat) : Bool := decide (1 ≤ v) && decide (v ≤ m)

def f2Ok (m v : Nat) : Bool :=
  decide (f2Num m v * 2 ^ 96 ≤ (f2Lit m v : Int) * (BGS_NK : Int) ^ (m + 2) * 31 ^ (m - v))

set_option maxRecDepth 100000 in
theorem f2Check : (List.range 11).all (fun m => (List.range 5).all (fun v => !(f2In m v) || f2Ok m v)) = true := by
  decide +kernel

theorem ieF2Sum_val (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hm : v ≤ m) (hm10 : m ≤ 10) :
    ieF2Sum m v = f2Num m v := by
  rw [ieF2Sum_eq_bal m v hv hv4 hm hm10, f2Num, f2Top_lit]; rfl

set_option maxRecDepth 100000 in
theorem f2Pos : (List.range 11).all (fun m => (List.range 5).all (fun v => !(f2In m v) || decide (0 ≤ f2Num m v))) = true := by
  decide +kernel

theorem ieF2Sum_nonneg (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hm : v ≤ m) (hm10 : m ≤ 10) : 0 ≤ ieF2Sum m v := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp f2Pos m (List.mem_range.mpr (by omega))) v
    (List.mem_range.mpr (by omega))
  have hin : f2In m v = true := by simp only [f2In, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv, hm⟩
  simp only [hin, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
  rw [ieF2Sum_val m v hv hv4 hm hm10]; exact hc

/-- **Certified `f2` table**: `f2[m][v] = ieF2Sum / (N'^(m+2) · 31^(m-v)) ≤ f2UbD180[m][v] / 2^96`. -/
theorem ieF2Sum_le (m v : Nat) (hv : 1 ≤ v) (hv4 : v ≤ 4) (hm : v ≤ m) (hm10 : m ≤ 10) :
    (ieF2Sum m v : ℚ) / ((BGS_NK : ℚ) ^ (m + 2) * 31 ^ (m - v)) ≤ (f2Lit m v : ℚ) / 2 ^ 96 := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp f2Check m (List.mem_range.mpr (by omega))) v
    (List.mem_range.mpr (by omega))
  have hin : f2In m v = true := by simp only [f2In, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hv, hm⟩
  simp only [hin, Bool.not_true, Bool.false_or, f2Ok, decide_eq_true_eq] at hc
  rw [ieF2Sum_val m v hv hv4 hm hm10]
  have hden1 : (0 : ℚ) < (BGS_NK : ℚ) ^ (m + 2) * 31 ^ (m - v) := by unfold BGS_NK; positivity
  rw [div_le_div_iff₀ hden1 (by positivity)]
  have hq : ((f2Num m v * 2 ^ 96 : Int) : ℚ) ≤
      (((f2Lit m v : Int) * (BGS_NK : Int) ^ (m + 2) * 31 ^ (m - v) : Int) : ℚ) := by exact_mod_cast hc
  push_cast at hq ⊢; linarith

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
