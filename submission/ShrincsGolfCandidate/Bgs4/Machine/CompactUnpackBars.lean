import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

private theorem gate_on (r n d : Word) (h : n.toNat≤r.toNat) :
    hit r n d=d := by
  have no : ¬r.ult n := by rw [BitVec.ult_iff_toNat_lt];omega
  simp only [hit,if_neg no]
  exact BitVec.allOnes_and

private theorem gate_off (r n d : Word) (h : r.toNat < n.toNat) :
    hit r n d=0 := by
  have yes : r.ult n := BitVec.ult_iff_toNat_lt.mpr h
  simp only [hit,if_pos yes]
  exact BitVec.zero_and
private theorem bucket4_3 (r : Word) (lo : 0 ≤ r.toNat) (hi : r.toNat < 1) :
    bar4 r 3 = 3 ∧ amount4 r 0 = 0 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_off r 1 d (by change r.toNat<1; omega)
  have h5 (d : Word) := gate_off r 5 d (by change r.toNat<5; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 70 d (by change r.toNat<70; omega)
  have h9 (d : Word) := gate_off r 126 d (by change r.toNat<126; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_4 (r : Word) (lo : 1 ≤ r.toNat) (hi : r.toNat < 5) :
    bar4 r 3 = 4 ∧ amount4 r 0 = 1 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_off r 5 d (by change r.toNat<5; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 70 d (by change r.toNat<70; omega)
  have h9 (d : Word) := gate_off r 126 d (by change r.toNat<126; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_5 (r : Word) (lo : 5 ≤ r.toNat) (hi : r.toNat < 15) :
    bar4 r 3 = 5 ∧ amount4 r 0 = 5 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 70 d (by change r.toNat<70; omega)
  have h9 (d : Word) := gate_off r 126 d (by change r.toNat<126; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_6 (r : Word) (lo : 15 ≤ r.toNat) (hi : r.toNat < 35) :
    bar4 r 3 = 6 ∧ amount4 r 0 = 15 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 70 d (by change r.toNat<70; omega)
  have h9 (d : Word) := gate_off r 126 d (by change r.toNat<126; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_7 (r : Word) (lo : 35 ≤ r.toNat) (hi : r.toNat < 70) :
    bar4 r 3 = 7 ∧ amount4 r 0 = 35 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_off r 70 d (by change r.toNat<70; omega)
  have h9 (d : Word) := gate_off r 126 d (by change r.toNat<126; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_8 (r : Word) (lo : 70 ≤ r.toNat) (hi : r.toNat < 126) :
    bar4 r 3 = 8 ∧ amount4 r 0 = 70 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_off r 126 d (by change r.toNat<126; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_9 (r : Word) (lo : 126 ≤ r.toNat) (hi : r.toNat < 210) :
    bar4 r 3 = 9 ∧ amount4 r 0 = 126 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_off r 210 d (by change r.toNat<210; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_10 (r : Word) (lo : 210 ≤ r.toNat) (hi : r.toNat < 330) :
    bar4 r 3 = 10 ∧ amount4 r 0 = 210 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_off r 330 d (by change r.toNat<330; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_11 (r : Word) (lo : 330 ≤ r.toNat) (hi : r.toNat < 495) :
    bar4 r 3 = 11 ∧ amount4 r 0 = 330 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 330 d (by change 330≤r.toNat; omega)
  have h12 (d : Word) := gate_off r 495 d (by change r.toNat<495; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_12 (r : Word) (lo : 495 ≤ r.toNat) (hi : r.toNat < 715) :
    bar4 r 3 = 12 ∧ amount4 r 0 = 495 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 330 d (by change 330≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 495 d (by change 495≤r.toNat; omega)
  have h13 (d : Word) := gate_off r 715 d (by change r.toNat<715; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_13 (r : Word) (lo : 715 ≤ r.toNat) (hi : r.toNat < 1001) :
    bar4 r 3 = 13 ∧ amount4 r 0 = 715 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 330 d (by change 330≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 495 d (by change 495≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 715 d (by change 715≤r.toNat; omega)
  have h14 (d : Word) := gate_off r 1001 d (by change r.toNat<1001; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_14 (r : Word) (lo : 1001 ≤ r.toNat) (hi : r.toNat < 1365) :
    bar4 r 3 = 14 ∧ amount4 r 0 = 1001 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 330 d (by change 330≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 495 d (by change 495≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 715 d (by change 715≤r.toNat; omega)
  have h14 (d : Word) := gate_on r 1001 d (by change 1001≤r.toNat; omega)
  have h15 (d : Word) := gate_off r 1365 d (by change r.toNat<1365; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_15 (r : Word) (lo : 1365 ≤ r.toNat) (hi : r.toNat < 1820) :
    bar4 r 3 = 15 ∧ amount4 r 0 = 1365 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 330 d (by change 330≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 495 d (by change 495≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 715 d (by change 715≤r.toNat; omega)
  have h14 (d : Word) := gate_on r 1001 d (by change 1001≤r.toNat; omega)
  have h15 (d : Word) := gate_on r 1365 d (by change 1365≤r.toNat; omega)
  have h16 (d : Word) := gate_off r 1820 d (by change r.toNat<1820; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
private theorem bucket4_16 (r : Word) (lo : 1820 ≤ r.toNat) (hi : r.toNat < 2380) :
    bar4 r 3 = 16 ∧ amount4 r 0 = 1820 := by
  unfold bar4 amount4
  have h4 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 5 d (by change 5≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 70 d (by change 70≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 126 d (by change 126≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 210 d (by change 210≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 330 d (by change 330≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 495 d (by change 495≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 715 d (by change 715≤r.toNat; omega)
  have h14 (d : Word) := gate_on r 1001 d (by change 1001≤r.toNat; omega)
  have h15 (d : Word) := gate_on r 1365 d (by change 1365≤r.toNat; omega)
  have h16 (d : Word) := gate_on r 1820 d (by change 1820≤r.toNat; omega)
  simp only [h4 1, h5 1, h5 4, h6 1, h6 10, h7 1, h7 20, h8 1, h8 35, h9 1, h9 56, h10 1, h10 84, h11 1, h11 120, h12 1, h12 165, h13 1, h13 220, h14 1, h14 286, h15 1, h15 364, h16 1, h16 455]
  exact ⟨rfl,rfl⟩
theorem bracket4 (r : Word) (b : Nat) (ble : 3 ≤ b) (blt : b ≤ 16)
    (lo : b.choose 4 ≤ r.toNat) (hi : r.toNat < (b+1).choose 4) :
    bar4 r 3 = BitVec.ofNat 64 b ∧ amount4 r 0 = BitVec.ofNat 64 (b.choose 4) := by
  have which : b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bucket4_3 r lo hi
  · exact bucket4_4 r lo hi
  · exact bucket4_5 r lo hi
  · exact bucket4_6 r lo hi
  · exact bucket4_7 r lo hi
  · exact bucket4_8 r lo hi
  · exact bucket4_9 r lo hi
  · exact bucket4_10 r lo hi
  · exact bucket4_11 r lo hi
  · exact bucket4_12 r lo hi
  · exact bucket4_13 r lo hi
  · exact bucket4_14 r lo hi
  · exact bucket4_15 r lo hi
  · exact bucket4_16 r lo hi
private theorem bucket3_2 (r : Word) (lo : 0 ≤ r.toNat) (hi : r.toNat < 1) :
    bar3 r 2 = 2 ∧ amount3 r 0 = 0 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_off r 1 d (by change r.toNat<1; omega)
  have h4 (d : Word) := gate_off r 4 d (by change r.toNat<4; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 20 d (by change r.toNat<20; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 56 d (by change r.toNat<56; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_3 (r : Word) (lo : 1 ≤ r.toNat) (hi : r.toNat < 4) :
    bar3 r 2 = 3 ∧ amount3 r 0 = 1 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_off r 4 d (by change r.toNat<4; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 20 d (by change r.toNat<20; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 56 d (by change r.toNat<56; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_4 (r : Word) (lo : 4 ≤ r.toNat) (hi : r.toNat < 10) :
    bar3 r 2 = 4 ∧ amount3 r 0 = 4 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 20 d (by change r.toNat<20; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 56 d (by change r.toNat<56; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_5 (r : Word) (lo : 10 ≤ r.toNat) (hi : r.toNat < 20) :
    bar3 r 2 = 5 ∧ amount3 r 0 = 10 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_off r 20 d (by change r.toNat<20; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 56 d (by change r.toNat<56; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_6 (r : Word) (lo : 20 ≤ r.toNat) (hi : r.toNat < 35) :
    bar3 r 2 = 6 ∧ amount3 r 0 = 20 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_off r 35 d (by change r.toNat<35; omega)
  have h8 (d : Word) := gate_off r 56 d (by change r.toNat<56; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_7 (r : Word) (lo : 35 ≤ r.toNat) (hi : r.toNat < 56) :
    bar3 r 2 = 7 ∧ amount3 r 0 = 35 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_off r 56 d (by change r.toNat<56; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_8 (r : Word) (lo : 56 ≤ r.toNat) (hi : r.toNat < 84) :
    bar3 r 2 = 8 ∧ amount3 r 0 = 56 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_off r 84 d (by change r.toNat<84; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_9 (r : Word) (lo : 84 ≤ r.toNat) (hi : r.toNat < 120) :
    bar3 r 2 = 9 ∧ amount3 r 0 = 84 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_off r 120 d (by change r.toNat<120; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_10 (r : Word) (lo : 120 ≤ r.toNat) (hi : r.toNat < 165) :
    bar3 r 2 = 10 ∧ amount3 r 0 = 120 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 120 d (by change 120≤r.toNat; omega)
  have h11 (d : Word) := gate_off r 165 d (by change r.toNat<165; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_11 (r : Word) (lo : 165 ≤ r.toNat) (hi : r.toNat < 220) :
    bar3 r 2 = 11 ∧ amount3 r 0 = 165 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 120 d (by change 120≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 165 d (by change 165≤r.toNat; omega)
  have h12 (d : Word) := gate_off r 220 d (by change r.toNat<220; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_12 (r : Word) (lo : 220 ≤ r.toNat) (hi : r.toNat < 286) :
    bar3 r 2 = 12 ∧ amount3 r 0 = 220 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 120 d (by change 120≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 165 d (by change 165≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 220 d (by change 220≤r.toNat; omega)
  have h13 (d : Word) := gate_off r 286 d (by change r.toNat<286; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_13 (r : Word) (lo : 286 ≤ r.toNat) (hi : r.toNat < 364) :
    bar3 r 2 = 13 ∧ amount3 r 0 = 286 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 120 d (by change 120≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 165 d (by change 165≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 220 d (by change 220≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 286 d (by change 286≤r.toNat; omega)
  have h14 (d : Word) := gate_off r 364 d (by change r.toNat<364; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_14 (r : Word) (lo : 364 ≤ r.toNat) (hi : r.toNat < 455) :
    bar3 r 2 = 14 ∧ amount3 r 0 = 364 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 120 d (by change 120≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 165 d (by change 165≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 220 d (by change 220≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 286 d (by change 286≤r.toNat; omega)
  have h14 (d : Word) := gate_on r 364 d (by change 364≤r.toNat; omega)
  have h15 (d : Word) := gate_off r 455 d (by change r.toNat<455; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
private theorem bucket3_15 (r : Word) (lo : 455 ≤ r.toNat) (hi : r.toNat < 560) :
    bar3 r 2 = 15 ∧ amount3 r 0 = 455 := by
  unfold bar3 amount3
  have h3 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 4 d (by change 4≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 20 d (by change 20≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 35 d (by change 35≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 56 d (by change 56≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 84 d (by change 84≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 120 d (by change 120≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 165 d (by change 165≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 220 d (by change 220≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 286 d (by change 286≤r.toNat; omega)
  have h14 (d : Word) := gate_on r 364 d (by change 364≤r.toNat; omega)
  have h15 (d : Word) := gate_on r 455 d (by change 455≤r.toNat; omega)
  simp only [h3 1, h4 1, h4 3, h5 1, h5 6, h6 1, h6 10, h7 1, h7 15, h8 1, h8 21, h9 1, h9 28, h10 1, h10 36, h11 1, h11 45, h12 1, h12 55, h13 1, h13 66, h14 1, h14 78, h15 1, h15 91]
  exact ⟨rfl,rfl⟩
theorem bracket3 (r : Word) (b : Nat) (ble : 2 ≤ b) (blt : b ≤ 15)
    (lo : b.choose 3 ≤ r.toNat) (hi : r.toNat < (b+1).choose 3) :
    bar3 r 2 = BitVec.ofNat 64 b ∧ amount3 r 0 = BitVec.ofNat 64 (b.choose 3) := by
  have which : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bucket3_2 r lo hi
  · exact bucket3_3 r lo hi
  · exact bucket3_4 r lo hi
  · exact bucket3_5 r lo hi
  · exact bucket3_6 r lo hi
  · exact bucket3_7 r lo hi
  · exact bucket3_8 r lo hi
  · exact bucket3_9 r lo hi
  · exact bucket3_10 r lo hi
  · exact bucket3_11 r lo hi
  · exact bucket3_12 r lo hi
  · exact bucket3_13 r lo hi
  · exact bucket3_14 r lo hi
  · exact bucket3_15 r lo hi
private theorem bucket2_1 (r : Word) (lo : 0 ≤ r.toNat) (hi : r.toNat < 1) :
    bar2 r 1 = 1 ∧ amount2 r 0 = 0 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_off r 1 d (by change r.toNat<1; omega)
  have h3 (d : Word) := gate_off r 3 d (by change r.toNat<3; omega)
  have h4 (d : Word) := gate_off r 6 d (by change r.toNat<6; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 21 d (by change r.toNat<21; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_2 (r : Word) (lo : 1 ≤ r.toNat) (hi : r.toNat < 3) :
    bar2 r 1 = 2 ∧ amount2 r 0 = 1 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_off r 3 d (by change r.toNat<3; omega)
  have h4 (d : Word) := gate_off r 6 d (by change r.toNat<6; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 21 d (by change r.toNat<21; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_3 (r : Word) (lo : 3 ≤ r.toNat) (hi : r.toNat < 6) :
    bar2 r 1 = 3 ∧ amount2 r 0 = 3 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_off r 6 d (by change r.toNat<6; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 21 d (by change r.toNat<21; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_4 (r : Word) (lo : 6 ≤ r.toNat) (hi : r.toNat < 10) :
    bar2 r 1 = 4 ∧ amount2 r 0 = 6 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_off r 10 d (by change r.toNat<10; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 21 d (by change r.toNat<21; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_5 (r : Word) (lo : 10 ≤ r.toNat) (hi : r.toNat < 15) :
    bar2 r 1 = 5 ∧ amount2 r 0 = 10 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_off r 15 d (by change r.toNat<15; omega)
  have h7 (d : Word) := gate_off r 21 d (by change r.toNat<21; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_6 (r : Word) (lo : 15 ≤ r.toNat) (hi : r.toNat < 21) :
    bar2 r 1 = 6 ∧ amount2 r 0 = 15 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_off r 21 d (by change r.toNat<21; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_7 (r : Word) (lo : 21 ≤ r.toNat) (hi : r.toNat < 28) :
    bar2 r 1 = 7 ∧ amount2 r 0 = 21 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_off r 28 d (by change r.toNat<28; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_8 (r : Word) (lo : 28 ≤ r.toNat) (hi : r.toNat < 36) :
    bar2 r 1 = 8 ∧ amount2 r 0 = 28 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_off r 36 d (by change r.toNat<36; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_9 (r : Word) (lo : 36 ≤ r.toNat) (hi : r.toNat < 45) :
    bar2 r 1 = 9 ∧ amount2 r 0 = 36 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 36 d (by change 36≤r.toNat; omega)
  have h10 (d : Word) := gate_off r 45 d (by change r.toNat<45; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_10 (r : Word) (lo : 45 ≤ r.toNat) (hi : r.toNat < 55) :
    bar2 r 1 = 10 ∧ amount2 r 0 = 45 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 36 d (by change 36≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 45 d (by change 45≤r.toNat; omega)
  have h11 (d : Word) := gate_off r 55 d (by change r.toNat<55; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_11 (r : Word) (lo : 55 ≤ r.toNat) (hi : r.toNat < 66) :
    bar2 r 1 = 11 ∧ amount2 r 0 = 55 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 36 d (by change 36≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 45 d (by change 45≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 55 d (by change 55≤r.toNat; omega)
  have h12 (d : Word) := gate_off r 66 d (by change r.toNat<66; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_12 (r : Word) (lo : 66 ≤ r.toNat) (hi : r.toNat < 78) :
    bar2 r 1 = 12 ∧ amount2 r 0 = 66 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 36 d (by change 36≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 45 d (by change 45≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 55 d (by change 55≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 66 d (by change 66≤r.toNat; omega)
  have h13 (d : Word) := gate_off r 78 d (by change r.toNat<78; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_13 (r : Word) (lo : 78 ≤ r.toNat) (hi : r.toNat < 91) :
    bar2 r 1 = 13 ∧ amount2 r 0 = 78 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 36 d (by change 36≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 45 d (by change 45≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 55 d (by change 55≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 66 d (by change 66≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 78 d (by change 78≤r.toNat; omega)
  have h14 (d : Word) := gate_off r 91 d (by change r.toNat<91; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
private theorem bucket2_14 (r : Word) (lo : 91 ≤ r.toNat) (hi : r.toNat < 105) :
    bar2 r 1 = 14 ∧ amount2 r 0 = 91 := by
  unfold bar2 amount2
  have h2 (d : Word) := gate_on r 1 d (by change 1≤r.toNat; omega)
  have h3 (d : Word) := gate_on r 3 d (by change 3≤r.toNat; omega)
  have h4 (d : Word) := gate_on r 6 d (by change 6≤r.toNat; omega)
  have h5 (d : Word) := gate_on r 10 d (by change 10≤r.toNat; omega)
  have h6 (d : Word) := gate_on r 15 d (by change 15≤r.toNat; omega)
  have h7 (d : Word) := gate_on r 21 d (by change 21≤r.toNat; omega)
  have h8 (d : Word) := gate_on r 28 d (by change 28≤r.toNat; omega)
  have h9 (d : Word) := gate_on r 36 d (by change 36≤r.toNat; omega)
  have h10 (d : Word) := gate_on r 45 d (by change 45≤r.toNat; omega)
  have h11 (d : Word) := gate_on r 55 d (by change 55≤r.toNat; omega)
  have h12 (d : Word) := gate_on r 66 d (by change 66≤r.toNat; omega)
  have h13 (d : Word) := gate_on r 78 d (by change 78≤r.toNat; omega)
  have h14 (d : Word) := gate_on r 91 d (by change 91≤r.toNat; omega)
  simp only [h2 1, h3 1, h3 2, h4 1, h4 3, h5 1, h5 4, h6 1, h6 5, h7 1, h7 6, h8 1, h8 7, h9 1, h9 8, h10 1, h10 9, h11 1, h11 10, h12 1, h12 11, h13 1, h13 12, h14 1, h14 13]
  exact ⟨rfl,rfl⟩
theorem bracket2 (r : Word) (b : Nat) (ble : 1 ≤ b) (blt : b ≤ 14)
    (lo : b.choose 2 ≤ r.toNat) (hi : r.toNat < (b+1).choose 2) :
    bar2 r 1 = BitVec.ofNat 64 b ∧ amount2 r 0 = BitVec.ofNat 64 (b.choose 2) := by
  have which : b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bucket2_1 r lo hi
  · exact bucket2_2 r lo hi
  · exact bucket2_3 r lo hi
  · exact bucket2_4 r lo hi
  · exact bucket2_5 r lo hi
  · exact bucket2_6 r lo hi
  · exact bucket2_7 r lo hi
  · exact bucket2_8 r lo hi
  · exact bucket2_9 r lo hi
  · exact bucket2_10 r lo hi
  · exact bucket2_11 r lo hi
  · exact bucket2_12 r lo hi
  · exact bucket2_13 r lo hi
  · exact bucket2_14 r lo hi
end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
