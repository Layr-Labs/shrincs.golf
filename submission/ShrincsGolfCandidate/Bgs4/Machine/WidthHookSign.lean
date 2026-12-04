import ShrincsGolfCandidate.Bgs4.Machine.WidthHookGraph
import ShrincsGolfCandidate.Bgs4.Machine.WidthImages
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base WidthProject
set_option maxRecDepth 45000
set_option maxHeartbeats 2000000
def signLocation (k : Fin 9) : Location := ⟨WidthImages.signImage,
  BitVec.ofNat 64 (11220+648*k.val), ([0x105c,0x1264,0x1a0c,0x1b68,0x1c78,0x1e38,0x1f38,0x2094,0x2188] : List Word).getD k.val 0⟩

private def common : List (BitVec 32) := [
0x28029263#32,0x00053283#32,0x0002d293#32,0x0ff2f293#32,0x00028293#32,0x00028463#32,0x2440006f#32,0x00053283#32,
0x0082d293#32,0x00f2f293#32,0x00028293#32,0x08028063#32,0x0040006f#32,0x00053283#32,0x0082d293#32,0x00f2f293#32,
0xfff28293#32,0x22028263#32,0x0040006f#32,0x00053283#32,0x0082d293#32,0x00f2f293#32,0xffe28293#32,0x0e028063#32,
0x0040006f#32,0x00053283#32,0x0082d293#32,0x00f2f293#32,0xffd28293#32,0x12028463#32,0x0040006f#32,0x00053283#32,
0x0082d293#32,0x00f2f293#32,0xffb28293#32,0x18028463#32,0x0040006f#32,0x00053283#32,0x0082d293#32,0x00f2f293#32,
0xffa28293#32,0x18028463#32,0x1b40006f#32,0x00053283#32,0x0212d293#32,0x0012f293#32,0xfff28293#32,0x00028463#32,
0x19c0006f#32,0x00053283#32,0x00c2d293#32,0x00f2f293#32,0x00028293#32,0x02028c63#32,0x0040006f#32,0x00053283#32,
0x00c2d293#32,0x00f2f293#32,0xfff28293#32,0x02028063#32,0x0040006f#32,0x00053283#32,0x00c2d293#32,0x00f2f293#32,
0xffe28293#32,0x02028063#32,0x1600006f#32,0x00053283#32,0x0212d293#32,0x07f2f293#32,0xfdd28293#32,0x14028063#32,
0x1480006f#32,0x00053283#32,0x0212d293#32,0x07f2f293#32,0xfbf28293#32,0x12028463#32,0x1300006f#32,0x00053283#32,
0x01c2d293#32,0x0012f293#32,0xfff28293#32,0x00028463#32,0x10c0006f#32,0x00053283#32,0x00c2d293#32,0x00f2f293#32,
0xffd28293#32,0x00028463#32,0x01c0006f#32,0x00053283#32,0x01c2d293#32,0x01f2f293#32,0xff928293#32,0x0e028063#32,
0x0e80006f#32,0x00053283#32,0x01c2d293#32,0x01f2f293#32,0xff728293#32,0x0c028463#32,0x0d00006f#32,0x00053283#32,
0x01c2d293#32,0x01f2f293#32,0xfff28293#32,0x02028c63#32,0x0040006f#32,0x00053283#32,0x01c2d293#32,0x01f2f293#32,
0xffd28293#32,0x02028063#32,0x0040006f#32,0x00053283#32,0x01c2d293#32,0x01f2f293#32,0xffa28293#32,0x00028463#32,
0x01c0006f#32,0x00053283#32,0x0212d293#32,0x0012f293#32,0xfff28293#32,0x06028a63#32,0x0640006f#32,0x00053283#32,
0x0212d293#32,0x0012f293#32,0x00028293#32,0x04028e63#32,0x04c0006f#32,0x00053283#32,0x01c2d293#32,0x0012f293#32,
0x00028293#32,0x04028263#32,0x0340006f#32,0x00053283#32,0x01c2d293#32,0x01f2f293#32,0xffb28293#32,0x02028063#32,
0x0040006f#32,0x00053283#32,0x01c2d293#32,0x0012f293#32,0xfff28293#32,0x00028a63#32,0x0040006f#32,0x00000293#32,
0x00000073#32]
private theorem slice0 : CodeAt WidthImages.signImage 11220#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice1 : CodeAt WidthImages.signImage 11868#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice2 : CodeAt WidthImages.signImage 12516#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice3 : CodeAt WidthImages.signImage 13164#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice4 : CodeAt WidthImages.signImage 13812#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice5 : CodeAt WidthImages.signImage 14460#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice6 : CodeAt WidthImages.signImage 15108#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice7 : CodeAt WidthImages.signImage 15756#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice8 : CodeAt WidthImages.signImage 16404#64 common :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
private theorem slice (k : Fin 9) : CodeAt (signLocation k).im (signLocation k).start common := by
  fin_cases k
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8
private def decoded (w : BitVec 32) := do
  let i ← decodeInstruction w
  let m ← classify i
  pure (m,instructionCycles i)

private theorem fromWord (k : Fin 9) (idx : Nat) (w : BitVec 32) {p : Word} {m : Micro}
    (found : common[idx]?=some w) (eq : p=(signLocation k).start+BitVec.ofNat 64 (4*idx))
    (value : decoded w=some (m,1)) : Op (signLocation k).im p m := by
  unfold Op atMicro
  rw [CodeAt.fetch_at (slice k) idx w found (initialMachine.setPC p) eq]
  exact value

private theorem sign_code_tag (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 4) 0 255 0 (loc (signLocation k) 28) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 28-(loc (signLocation k) 4+16)=8#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 4+20)=580#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 1 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 2 0x0002d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 3 0x0ff2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 4 0x00028293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 5 0x00028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 6 0x2440006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_kind0 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 28) 8 15 0 (loc (signLocation k) 172) (loc (signLocation k) 52) := by
  unfold TestCode
  have b : loc (signLocation k) 172-(loc (signLocation k) 28+16)=128#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 52-(loc (signLocation k) 28+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 7 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 8 0x0082d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 9 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 10 0x00028293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 11 0x08028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 12 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_kind1 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 52) 8 15 1 (loc (signLocation k) 616) (loc (signLocation k) 76) := by
  unfold TestCode
  have b : loc (signLocation k) 616-(loc (signLocation k) 52+16)=548#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 76-(loc (signLocation k) 52+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 13 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 14 0x0082d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 15 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 16 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 17 0x22028263#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 18 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_kind2 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 76) 8 15 2 (loc (signLocation k) 316) (loc (signLocation k) 100) := by
  unfold TestCode
  have b : loc (signLocation k) 316-(loc (signLocation k) 76+16)=224#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 100-(loc (signLocation k) 76+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 19 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 20 0x0082d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 21 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 22 0xffe28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 23 0x0e028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 24 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_kind3 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 100) 8 15 3 (loc (signLocation k) 412) (loc (signLocation k) 124) := by
  unfold TestCode
  have b : loc (signLocation k) 412-(loc (signLocation k) 100+16)=296#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 124-(loc (signLocation k) 100+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 25 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 26 0x0082d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 27 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 28 0xffd28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 29 0x12028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 30 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_kind5 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 124) 8 15 5 (loc (signLocation k) 532) (loc (signLocation k) 148) := by
  unfold TestCode
  have b : loc (signLocation k) 532-(loc (signLocation k) 124+16)=392#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 148-(loc (signLocation k) 124+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 31 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 32 0x0082d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 33 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 34 0xffb28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 35 0x18028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 36 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_kind6 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 148) 8 15 6 (loc (signLocation k) 556) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 556-(loc (signLocation k) 148+16)=392#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 148+20)=436#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 37 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 38 0x0082d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 39 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 40 0xffa28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 41 0x18028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 42 0x1b40006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_f_odd (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 172) 33 1 1 (loc (signLocation k) 196) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 196-(loc (signLocation k) 172+16)=8#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 172+20)=412#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 43 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 44 0x0212d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 45 0x0012f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 46 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 47 0x00028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 48 0x19c0006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_fl0 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 196) 12 15 0 (loc (signLocation k) 268) (loc (signLocation k) 220) := by
  unfold TestCode
  have b : loc (signLocation k) 268-(loc (signLocation k) 196+16)=56#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 220-(loc (signLocation k) 196+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 49 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 50 0x00c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 51 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 52 0x00028293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 53 0x02028c63#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 54 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_fl1 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 220) 12 15 1 (loc (signLocation k) 268) (loc (signLocation k) 244) := by
  unfold TestCode
  have b : loc (signLocation k) 268-(loc (signLocation k) 220+16)=32#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 244-(loc (signLocation k) 220+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 55 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 56 0x00c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 57 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 58 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 59 0x02028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 60 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_fl2 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 244) 12 15 2 (loc (signLocation k) 292) (loc (signLocation k) 616) := by
  unfold TestCode
  have b : loc (signLocation k) 292-(loc (signLocation k) 244+16)=32#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 616-(loc (signLocation k) 244+20)=352#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 61 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 62 0x00c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 63 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 64 0xffe28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 65 0x02028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 66 0x1600006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_f35 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 268) 33 127 35 (loc (signLocation k) 604) (loc (signLocation k) 616) := by
  unfold TestCode
  have b : loc (signLocation k) 604-(loc (signLocation k) 268+16)=320#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 616-(loc (signLocation k) 268+20)=328#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 67 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 68 0x0212d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 69 0x07f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 70 0xfdd28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 71 0x14028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 72 0x1480006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_f65 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 292) 33 127 65 (loc (signLocation k) 604) (loc (signLocation k) 616) := by
  unfold TestCode
  have b : loc (signLocation k) 604-(loc (signLocation k) 292+16)=296#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 616-(loc (signLocation k) 292+20)=304#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 73 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 74 0x0212d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 75 0x07f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 76 0xfbf28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 77 0x12028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 78 0x1300006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_h_odd (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 316) 28 1 1 (loc (signLocation k) 340) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 340-(loc (signLocation k) 316+16)=8#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 316+20)=268#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 79 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 80 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 81 0x0012f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 82 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 83 0x00028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 84 0x10c0006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_hl3 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 340) 12 15 3 (loc (signLocation k) 364) (loc (signLocation k) 388) := by
  unfold TestCode
  have b : loc (signLocation k) 364-(loc (signLocation k) 340+16)=8#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 388-(loc (signLocation k) 340+20)=28#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 85 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 86 0x00c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 87 0x00f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 88 0xffd28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 89 0x00028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 90 0x01c0006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_h7 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 364) 28 31 7 (loc (signLocation k) 604) (loc (signLocation k) 616) := by
  unfold TestCode
  have b : loc (signLocation k) 604-(loc (signLocation k) 364+16)=224#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 616-(loc (signLocation k) 364+20)=232#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 91 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 92 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 93 0x01f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 94 0xff928293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 95 0x0e028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 96 0x0e80006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_h9 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 388) 28 31 9 (loc (signLocation k) 604) (loc (signLocation k) 616) := by
  unfold TestCode
  have b : loc (signLocation k) 604-(loc (signLocation k) 388+16)=200#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 616-(loc (signLocation k) 388+20)=208#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 97 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 98 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 99 0x01f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 100 0xff728293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 101 0x0c028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 102 0x0d00006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_g1 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 412) 28 31 1 (loc (signLocation k) 484) (loc (signLocation k) 436) := by
  unfold TestCode
  have b : loc (signLocation k) 484-(loc (signLocation k) 412+16)=56#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 436-(loc (signLocation k) 412+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 103 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 104 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 105 0x01f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 106 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 107 0x02028c63#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 108 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_g3 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 436) 28 31 3 (loc (signLocation k) 484) (loc (signLocation k) 460) := by
  unfold TestCode
  have b : loc (signLocation k) 484-(loc (signLocation k) 436+16)=32#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 460-(loc (signLocation k) 436+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 109 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 110 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 111 0x01f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 112 0xffd28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 113 0x02028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 114 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_g6 (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 460) 28 31 6 (loc (signLocation k) 484) (loc (signLocation k) 508) := by
  unfold TestCode
  have b : loc (signLocation k) 484-(loc (signLocation k) 460+16)=8#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 508-(loc (signLocation k) 460+20)=28#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 115 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 116 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 117 0x01f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 118 0xffa28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 119 0x00028463#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 120 0x01c0006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_godd (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 484) 33 1 1 (loc (signLocation k) 616) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 616-(loc (signLocation k) 484+16)=116#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 484+20)=100#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 121 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 122 0x0212d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 123 0x0012f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 124 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 125 0x06028a63#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 126 0x0640006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_geven (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 508) 33 1 0 (loc (signLocation k) 616) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 616-(loc (signLocation k) 508+16)=92#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 508+20)=76#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 127 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 128 0x0212d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 129 0x0012f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 130 0x00028293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 131 0x04028e63#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 132 0x04c0006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_bnode (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 532) 28 1 0 (loc (signLocation k) 616) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 616-(loc (signLocation k) 532+16)=68#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 532+20)=52#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 133 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 134 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 135 0x0012f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 136 0x00028293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 137 0x04028263#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 138 0x0340006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_mtop (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 556) 28 31 5 (loc (signLocation k) 604) (loc (signLocation k) 580) := by
  unfold TestCode
  have b : loc (signLocation k) 604-(loc (signLocation k) 556+16)=32#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 580-(loc (signLocation k) 556+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 139 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 140 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 141 0x01f2f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 142 0xffb28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 143 0x02028063#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 144 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_code_modd (k : Fin 9) : TestCode (signLocation k).im (loc (signLocation k) 580) 28 1 1 (loc (signLocation k) 616) (loc (signLocation k) 604) := by
  unfold TestCode
  have b : loc (signLocation k) 616-(loc (signLocation k) 580+16)=20#64 := by unfold loc;bv_omega
  have j : loc (signLocation k) 604-(loc (signLocation k) 580+20)=4#64 := by unfold loc;bv_omega
  rw [b,j]
  exact ⟨fromWord k 145 0x00053283#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 146 0x01c2d293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 147 0x0012f293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 148 0xfff28293#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 149 0x00028a63#32 rfl (by unfold loc;bv_omega) rfl,
    fromWord k 150 0x0040006f#32 rfl (by unfold loc;bv_omega) rfl⟩
private theorem sign_jump_in (k : Fin 9) : Op (signLocation k).im ((signLocation k).entry) (.jal .x0 ((signLocation k).start - (signLocation k).entry)) := by
  fin_cases k <;> exact rfl
private theorem sign_check_in (k : Fin 9) : Op (signLocation k).im ((signLocation k).start) (.branch .ne .x5 .x0 644) := by
  fin_cases k <;> exact rfl
private theorem sign_zero_w (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 604) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
  fin_cases k <;> exact rfl
private theorem sign_wide_back (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 612) (.jal .x0 (((signLocation k).entry+4)-loc (signLocation k) 612)) := by
  fin_cases k <;> exact rfl
private theorem sign_zero_n (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 616) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
  fin_cases k <;> exact rfl
private theorem sign_load_n (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 624) (.load .d .x5 .x12 16) := by
  fin_cases k <;> exact rfl
private theorem sign_mask_n (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 628) (.alu .x5 .and (.reg .x5) (.imm (~~~1#64))) := by
  fin_cases k <;> exact rfl
private theorem sign_store_n (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 632) (.store .d .x12 .x5 16) := by
  fin_cases k <;> exact rfl
private theorem sign_reset_n (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 636) (.alu .x5 .add (.reg .x0) (.imm 0)) := by
  fin_cases k <;> exact rfl
private theorem sign_back_n (k : Fin 9) : Op (signLocation k).im (loc (signLocation k) 640) (.jal .x0 (((signLocation k).entry+4)-loc (signLocation k) 640)) := by
  fin_cases k <;> exact rfl
instance signCode (k : Fin 9) : Code (signLocation k) where
  code_tag := sign_code_tag k
  code_kind0 := sign_code_kind0 k
  code_kind1 := sign_code_kind1 k
  code_kind2 := sign_code_kind2 k
  code_kind3 := sign_code_kind3 k
  code_kind5 := sign_code_kind5 k
  code_kind6 := sign_code_kind6 k
  code_f_odd := sign_code_f_odd k
  code_fl0 := sign_code_fl0 k
  code_fl1 := sign_code_fl1 k
  code_fl2 := sign_code_fl2 k
  code_f35 := sign_code_f35 k
  code_f65 := sign_code_f65 k
  code_h_odd := sign_code_h_odd k
  code_hl3 := sign_code_hl3 k
  code_h7 := sign_code_h7 k
  code_h9 := sign_code_h9 k
  code_g1 := sign_code_g1 k
  code_g3 := sign_code_g3 k
  code_g6 := sign_code_g6 k
  code_godd := sign_code_godd k
  code_geven := sign_code_geven k
  code_bnode := sign_code_bnode k
  code_mtop := sign_code_mtop k
  code_modd := sign_code_modd k
  jump_in := sign_jump_in k
  check_in := sign_check_in k
  zero_w := sign_zero_w k
  wide_back := sign_wide_back k
  zero_n := sign_zero_n k
  load_n := sign_load_n k
  mask_n := sign_mask_n k
  store_n := sign_store_n k
  reset_n := sign_reset_n k
  back_n := sign_back_n k
  hashOp b s hs := by
    unfold fetch;rw [hs]; fin_cases k <;> cases b <;> rfl
#print axioms signCode
end ShrincsGolfCandidate.Bgs4.Machine.WidthHooks
