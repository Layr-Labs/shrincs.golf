import ShrincsGolfCandidate.Bgs4.Machine.CompactUnpackModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

private theorem lt_on (r n : Word) (h : r.toNat < n.toNat) : lt r n = 1 := by
  have yes : r.ult n := BitVec.ult_iff_toNat_lt.mpr h
  simp only [lt,if_pos yes]

private theorem lt_off (r n : Word) (h : n.toNat ≤ r.toNat) : lt r n = 0 := by
  have no : ¬r.ult n := by rw [BitVec.ult_iff_toNat_lt];omega
  simp only [lt,if_neg no]

private theorem formulas : ∀ x : Fin 32,
    CompactSign.two (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 (x.val.choose 2) ∧
    CompactSign.three (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 (x.val.choose 3) ∧
    CompactSign.four (BitVec.ofNat 64 x.val)=BitVec.ofNat 64 (x.val.choose 4) := by decide +kernel
private theorem bucket4_3 (r : Word) (lo : 0 ≤ r.toNat) (hi : r.toNat < 1) :
    bar4 r 16 = 3 ∧ amount4 r 16 = 0 := by
  have h0 := lt_on r 1 (by change r.toNat<1; omega)
  have h1 := lt_on r 5 (by change r.toNat<5; omega)
  have h2 := lt_on r 15 (by change r.toNat<15; omega)
  have h3 := lt_on r 35 (by change r.toNat<35; omega)
  have h4 := lt_on r 70 (by change r.toNat<70; omega)
  have h5 := lt_on r 126 (by change r.toNat<126; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 3 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨3,by decide⟩).2.2
private theorem bucket4_4 (r : Word) (lo : 1 ≤ r.toNat) (hi : r.toNat < 5) :
    bar4 r 16 = 4 ∧ amount4 r 16 = 1 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_on r 5 (by change r.toNat<5; omega)
  have h2 := lt_on r 15 (by change r.toNat<15; omega)
  have h3 := lt_on r 35 (by change r.toNat<35; omega)
  have h4 := lt_on r 70 (by change r.toNat<70; omega)
  have h5 := lt_on r 126 (by change r.toNat<126; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 4 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨4,by decide⟩).2.2
private theorem bucket4_5 (r : Word) (lo : 5 ≤ r.toNat) (hi : r.toNat < 15) :
    bar4 r 16 = 5 ∧ amount4 r 16 = 5 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_on r 15 (by change r.toNat<15; omega)
  have h3 := lt_on r 35 (by change r.toNat<35; omega)
  have h4 := lt_on r 70 (by change r.toNat<70; omega)
  have h5 := lt_on r 126 (by change r.toNat<126; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 5 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨5,by decide⟩).2.2
private theorem bucket4_6 (r : Word) (lo : 15 ≤ r.toNat) (hi : r.toNat < 35) :
    bar4 r 16 = 6 ∧ amount4 r 16 = 15 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_on r 35 (by change r.toNat<35; omega)
  have h4 := lt_on r 70 (by change r.toNat<70; omega)
  have h5 := lt_on r 126 (by change r.toNat<126; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 6 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨6,by decide⟩).2.2
private theorem bucket4_7 (r : Word) (lo : 35 ≤ r.toNat) (hi : r.toNat < 70) :
    bar4 r 16 = 7 ∧ amount4 r 16 = 35 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_on r 70 (by change r.toNat<70; omega)
  have h5 := lt_on r 126 (by change r.toNat<126; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 7 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨7,by decide⟩).2.2
private theorem bucket4_8 (r : Word) (lo : 70 ≤ r.toNat) (hi : r.toNat < 126) :
    bar4 r 16 = 8 ∧ amount4 r 16 = 70 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_on r 126 (by change r.toNat<126; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 8 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨8,by decide⟩).2.2
private theorem bucket4_9 (r : Word) (lo : 126 ≤ r.toNat) (hi : r.toNat < 210) :
    bar4 r 16 = 9 ∧ amount4 r 16 = 126 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_on r 210 (by change r.toNat<210; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 9 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨9,by decide⟩).2.2
private theorem bucket4_10 (r : Word) (lo : 210 ≤ r.toNat) (hi : r.toNat < 330) :
    bar4 r 16 = 10 ∧ amount4 r 16 = 210 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_on r 330 (by change r.toNat<330; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 10 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨10,by decide⟩).2.2
private theorem bucket4_11 (r : Word) (lo : 330 ≤ r.toNat) (hi : r.toNat < 495) :
    bar4 r 16 = 11 ∧ amount4 r 16 = 330 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_off r 330 (by change 330≤r.toNat; omega)
  have h8 := lt_on r 495 (by change r.toNat<495; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 11 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨11,by decide⟩).2.2
private theorem bucket4_12 (r : Word) (lo : 495 ≤ r.toNat) (hi : r.toNat < 715) :
    bar4 r 16 = 12 ∧ amount4 r 16 = 495 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_off r 330 (by change 330≤r.toNat; omega)
  have h8 := lt_off r 495 (by change 495≤r.toNat; omega)
  have h9 := lt_on r 715 (by change r.toNat<715; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 12 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨12,by decide⟩).2.2
private theorem bucket4_13 (r : Word) (lo : 715 ≤ r.toNat) (hi : r.toNat < 1001) :
    bar4 r 16 = 13 ∧ amount4 r 16 = 715 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_off r 330 (by change 330≤r.toNat; omega)
  have h8 := lt_off r 495 (by change 495≤r.toNat; omega)
  have h9 := lt_off r 715 (by change 715≤r.toNat; omega)
  have h10 := lt_on r 1001 (by change r.toNat<1001; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 13 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨13,by decide⟩).2.2
private theorem bucket4_14 (r : Word) (lo : 1001 ≤ r.toNat) (hi : r.toNat < 1365) :
    bar4 r 16 = 14 ∧ amount4 r 16 = 1001 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_off r 330 (by change 330≤r.toNat; omega)
  have h8 := lt_off r 495 (by change 495≤r.toNat; omega)
  have h9 := lt_off r 715 (by change 715≤r.toNat; omega)
  have h10 := lt_off r 1001 (by change 1001≤r.toNat; omega)
  have h11 := lt_on r 1365 (by change r.toNat<1365; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 14 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨14,by decide⟩).2.2
private theorem bucket4_15 (r : Word) (lo : 1365 ≤ r.toNat) (hi : r.toNat < 1820) :
    bar4 r 16 = 15 ∧ amount4 r 16 = 1365 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_off r 330 (by change 330≤r.toNat; omega)
  have h8 := lt_off r 495 (by change 495≤r.toNat; omega)
  have h9 := lt_off r 715 (by change 715≤r.toNat; omega)
  have h10 := lt_off r 1001 (by change 1001≤r.toNat; omega)
  have h11 := lt_off r 1365 (by change 1365≤r.toNat; omega)
  have h12 := lt_on r 1820 (by change r.toNat<1820; omega)
  have hb : bar4 r 16 = 15 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨15,by decide⟩).2.2
private theorem bucket4_16 (r : Word) (lo : 1820 ≤ r.toNat) (hi : r.toNat < 2380) :
    bar4 r 16 = 16 ∧ amount4 r 16 = 1820 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 5 (by change 5≤r.toNat; omega)
  have h2 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h3 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h4 := lt_off r 70 (by change 70≤r.toNat; omega)
  have h5 := lt_off r 126 (by change 126≤r.toNat; omega)
  have h6 := lt_off r 210 (by change 210≤r.toNat; omega)
  have h7 := lt_off r 330 (by change 330≤r.toNat; omega)
  have h8 := lt_off r 495 (by change 495≤r.toNat; omega)
  have h9 := lt_off r 715 (by change 715≤r.toNat; omega)
  have h10 := lt_off r 1001 (by change 1001≤r.toNat; omega)
  have h11 := lt_off r 1365 (by change 1365≤r.toNat; omega)
  have h12 := lt_off r 1820 (by change 1820≤r.toNat; omega)
  have hb : bar4 r 16 = 16 := by
    unfold bar4
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount4
  rw [hb]
  exact (formulas ⟨16,by decide⟩).2.2
theorem bracket4 (r : Word) (b : Nat) (ble : 3 ≤ b) (blt : b ≤ 16)
    (lo : b.choose 4 ≤ r.toNat) (hi : r.toNat < (b+1).choose 4) :
    bar4 r 16 = BitVec.ofNat 64 b ∧ amount4 r 16 = BitVec.ofNat 64 (b.choose 4) := by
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
    bar3 r 15 = 2 ∧ amount3 r 15 = 0 := by
  have h0 := lt_on r 1 (by change r.toNat<1; omega)
  have h1 := lt_on r 4 (by change r.toNat<4; omega)
  have h2 := lt_on r 10 (by change r.toNat<10; omega)
  have h3 := lt_on r 20 (by change r.toNat<20; omega)
  have h4 := lt_on r 35 (by change r.toNat<35; omega)
  have h5 := lt_on r 56 (by change r.toNat<56; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 2 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨2,by decide⟩).2.1
private theorem bucket3_3 (r : Word) (lo : 1 ≤ r.toNat) (hi : r.toNat < 4) :
    bar3 r 15 = 3 ∧ amount3 r 15 = 1 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_on r 4 (by change r.toNat<4; omega)
  have h2 := lt_on r 10 (by change r.toNat<10; omega)
  have h3 := lt_on r 20 (by change r.toNat<20; omega)
  have h4 := lt_on r 35 (by change r.toNat<35; omega)
  have h5 := lt_on r 56 (by change r.toNat<56; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 3 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨3,by decide⟩).2.1
private theorem bucket3_4 (r : Word) (lo : 4 ≤ r.toNat) (hi : r.toNat < 10) :
    bar3 r 15 = 4 ∧ amount3 r 15 = 4 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_on r 10 (by change r.toNat<10; omega)
  have h3 := lt_on r 20 (by change r.toNat<20; omega)
  have h4 := lt_on r 35 (by change r.toNat<35; omega)
  have h5 := lt_on r 56 (by change r.toNat<56; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 4 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨4,by decide⟩).2.1
private theorem bucket3_5 (r : Word) (lo : 10 ≤ r.toNat) (hi : r.toNat < 20) :
    bar3 r 15 = 5 ∧ amount3 r 15 = 10 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_on r 20 (by change r.toNat<20; omega)
  have h4 := lt_on r 35 (by change r.toNat<35; omega)
  have h5 := lt_on r 56 (by change r.toNat<56; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 5 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨5,by decide⟩).2.1
private theorem bucket3_6 (r : Word) (lo : 20 ≤ r.toNat) (hi : r.toNat < 35) :
    bar3 r 15 = 6 ∧ amount3 r 15 = 20 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_on r 35 (by change r.toNat<35; omega)
  have h5 := lt_on r 56 (by change r.toNat<56; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 6 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨6,by decide⟩).2.1
private theorem bucket3_7 (r : Word) (lo : 35 ≤ r.toNat) (hi : r.toNat < 56) :
    bar3 r 15 = 7 ∧ amount3 r 15 = 35 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_on r 56 (by change r.toNat<56; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 7 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨7,by decide⟩).2.1
private theorem bucket3_8 (r : Word) (lo : 56 ≤ r.toNat) (hi : r.toNat < 84) :
    bar3 r 15 = 8 ∧ amount3 r 15 = 56 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_on r 84 (by change r.toNat<84; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 8 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨8,by decide⟩).2.1
private theorem bucket3_9 (r : Word) (lo : 84 ≤ r.toNat) (hi : r.toNat < 120) :
    bar3 r 15 = 9 ∧ amount3 r 15 = 84 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_on r 120 (by change r.toNat<120; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 9 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨9,by decide⟩).2.1
private theorem bucket3_10 (r : Word) (lo : 120 ≤ r.toNat) (hi : r.toNat < 165) :
    bar3 r 15 = 10 ∧ amount3 r 15 = 120 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_off r 120 (by change 120≤r.toNat; omega)
  have h8 := lt_on r 165 (by change r.toNat<165; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 10 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨10,by decide⟩).2.1
private theorem bucket3_11 (r : Word) (lo : 165 ≤ r.toNat) (hi : r.toNat < 220) :
    bar3 r 15 = 11 ∧ amount3 r 15 = 165 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_off r 120 (by change 120≤r.toNat; omega)
  have h8 := lt_off r 165 (by change 165≤r.toNat; omega)
  have h9 := lt_on r 220 (by change r.toNat<220; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 11 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨11,by decide⟩).2.1
private theorem bucket3_12 (r : Word) (lo : 220 ≤ r.toNat) (hi : r.toNat < 286) :
    bar3 r 15 = 12 ∧ amount3 r 15 = 220 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_off r 120 (by change 120≤r.toNat; omega)
  have h8 := lt_off r 165 (by change 165≤r.toNat; omega)
  have h9 := lt_off r 220 (by change 220≤r.toNat; omega)
  have h10 := lt_on r 286 (by change r.toNat<286; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 12 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨12,by decide⟩).2.1
private theorem bucket3_13 (r : Word) (lo : 286 ≤ r.toNat) (hi : r.toNat < 364) :
    bar3 r 15 = 13 ∧ amount3 r 15 = 286 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_off r 120 (by change 120≤r.toNat; omega)
  have h8 := lt_off r 165 (by change 165≤r.toNat; omega)
  have h9 := lt_off r 220 (by change 220≤r.toNat; omega)
  have h10 := lt_off r 286 (by change 286≤r.toNat; omega)
  have h11 := lt_on r 364 (by change r.toNat<364; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 13 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨13,by decide⟩).2.1
private theorem bucket3_14 (r : Word) (lo : 364 ≤ r.toNat) (hi : r.toNat < 455) :
    bar3 r 15 = 14 ∧ amount3 r 15 = 364 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_off r 120 (by change 120≤r.toNat; omega)
  have h8 := lt_off r 165 (by change 165≤r.toNat; omega)
  have h9 := lt_off r 220 (by change 220≤r.toNat; omega)
  have h10 := lt_off r 286 (by change 286≤r.toNat; omega)
  have h11 := lt_off r 364 (by change 364≤r.toNat; omega)
  have h12 := lt_on r 455 (by change r.toNat<455; omega)
  have hb : bar3 r 15 = 14 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨14,by decide⟩).2.1
private theorem bucket3_15 (r : Word) (lo : 455 ≤ r.toNat) (hi : r.toNat < 560) :
    bar3 r 15 = 15 ∧ amount3 r 15 = 455 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 4 (by change 4≤r.toNat; omega)
  have h2 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h3 := lt_off r 20 (by change 20≤r.toNat; omega)
  have h4 := lt_off r 35 (by change 35≤r.toNat; omega)
  have h5 := lt_off r 56 (by change 56≤r.toNat; omega)
  have h6 := lt_off r 84 (by change 84≤r.toNat; omega)
  have h7 := lt_off r 120 (by change 120≤r.toNat; omega)
  have h8 := lt_off r 165 (by change 165≤r.toNat; omega)
  have h9 := lt_off r 220 (by change 220≤r.toNat; omega)
  have h10 := lt_off r 286 (by change 286≤r.toNat; omega)
  have h11 := lt_off r 364 (by change 364≤r.toNat; omega)
  have h12 := lt_off r 455 (by change 455≤r.toNat; omega)
  have hb : bar3 r 15 = 15 := by
    unfold bar3
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount3
  rw [hb]
  exact (formulas ⟨15,by decide⟩).2.1
theorem bracket3 (r : Word) (b : Nat) (ble : 2 ≤ b) (blt : b ≤ 15)
    (lo : b.choose 3 ≤ r.toNat) (hi : r.toNat < (b+1).choose 3) :
    bar3 r 15 = BitVec.ofNat 64 b ∧ amount3 r 15 = BitVec.ofNat 64 (b.choose 3) := by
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
    bar2 r 14 = 1 ∧ amount2 r 14 = 0 := by
  have h0 := lt_on r 1 (by change r.toNat<1; omega)
  have h1 := lt_on r 3 (by change r.toNat<3; omega)
  have h2 := lt_on r 6 (by change r.toNat<6; omega)
  have h3 := lt_on r 10 (by change r.toNat<10; omega)
  have h4 := lt_on r 15 (by change r.toNat<15; omega)
  have h5 := lt_on r 21 (by change r.toNat<21; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 1 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨1,by decide⟩).1
private theorem bucket2_2 (r : Word) (lo : 1 ≤ r.toNat) (hi : r.toNat < 3) :
    bar2 r 14 = 2 ∧ amount2 r 14 = 1 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_on r 3 (by change r.toNat<3; omega)
  have h2 := lt_on r 6 (by change r.toNat<6; omega)
  have h3 := lt_on r 10 (by change r.toNat<10; omega)
  have h4 := lt_on r 15 (by change r.toNat<15; omega)
  have h5 := lt_on r 21 (by change r.toNat<21; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 2 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨2,by decide⟩).1
private theorem bucket2_3 (r : Word) (lo : 3 ≤ r.toNat) (hi : r.toNat < 6) :
    bar2 r 14 = 3 ∧ amount2 r 14 = 3 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_on r 6 (by change r.toNat<6; omega)
  have h3 := lt_on r 10 (by change r.toNat<10; omega)
  have h4 := lt_on r 15 (by change r.toNat<15; omega)
  have h5 := lt_on r 21 (by change r.toNat<21; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 3 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨3,by decide⟩).1
private theorem bucket2_4 (r : Word) (lo : 6 ≤ r.toNat) (hi : r.toNat < 10) :
    bar2 r 14 = 4 ∧ amount2 r 14 = 6 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_on r 10 (by change r.toNat<10; omega)
  have h4 := lt_on r 15 (by change r.toNat<15; omega)
  have h5 := lt_on r 21 (by change r.toNat<21; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 4 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨4,by decide⟩).1
private theorem bucket2_5 (r : Word) (lo : 10 ≤ r.toNat) (hi : r.toNat < 15) :
    bar2 r 14 = 5 ∧ amount2 r 14 = 10 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_on r 15 (by change r.toNat<15; omega)
  have h5 := lt_on r 21 (by change r.toNat<21; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 5 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨5,by decide⟩).1
private theorem bucket2_6 (r : Word) (lo : 15 ≤ r.toNat) (hi : r.toNat < 21) :
    bar2 r 14 = 6 ∧ amount2 r 14 = 15 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_on r 21 (by change r.toNat<21; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 6 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨6,by decide⟩).1
private theorem bucket2_7 (r : Word) (lo : 21 ≤ r.toNat) (hi : r.toNat < 28) :
    bar2 r 14 = 7 ∧ amount2 r 14 = 21 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_on r 28 (by change r.toNat<28; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 7 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨7,by decide⟩).1
private theorem bucket2_8 (r : Word) (lo : 28 ≤ r.toNat) (hi : r.toNat < 36) :
    bar2 r 14 = 8 ∧ amount2 r 14 = 28 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_on r 36 (by change r.toNat<36; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 8 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨8,by decide⟩).1
private theorem bucket2_9 (r : Word) (lo : 36 ≤ r.toNat) (hi : r.toNat < 45) :
    bar2 r 14 = 9 ∧ amount2 r 14 = 36 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_off r 36 (by change 36≤r.toNat; omega)
  have h8 := lt_on r 45 (by change r.toNat<45; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 9 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨9,by decide⟩).1
private theorem bucket2_10 (r : Word) (lo : 45 ≤ r.toNat) (hi : r.toNat < 55) :
    bar2 r 14 = 10 ∧ amount2 r 14 = 45 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_off r 36 (by change 36≤r.toNat; omega)
  have h8 := lt_off r 45 (by change 45≤r.toNat; omega)
  have h9 := lt_on r 55 (by change r.toNat<55; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 10 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨10,by decide⟩).1
private theorem bucket2_11 (r : Word) (lo : 55 ≤ r.toNat) (hi : r.toNat < 66) :
    bar2 r 14 = 11 ∧ amount2 r 14 = 55 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_off r 36 (by change 36≤r.toNat; omega)
  have h8 := lt_off r 45 (by change 45≤r.toNat; omega)
  have h9 := lt_off r 55 (by change 55≤r.toNat; omega)
  have h10 := lt_on r 66 (by change r.toNat<66; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 11 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨11,by decide⟩).1
private theorem bucket2_12 (r : Word) (lo : 66 ≤ r.toNat) (hi : r.toNat < 78) :
    bar2 r 14 = 12 ∧ amount2 r 14 = 66 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_off r 36 (by change 36≤r.toNat; omega)
  have h8 := lt_off r 45 (by change 45≤r.toNat; omega)
  have h9 := lt_off r 55 (by change 55≤r.toNat; omega)
  have h10 := lt_off r 66 (by change 66≤r.toNat; omega)
  have h11 := lt_on r 78 (by change r.toNat<78; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 12 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨12,by decide⟩).1
private theorem bucket2_13 (r : Word) (lo : 78 ≤ r.toNat) (hi : r.toNat < 91) :
    bar2 r 14 = 13 ∧ amount2 r 14 = 78 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_off r 36 (by change 36≤r.toNat; omega)
  have h8 := lt_off r 45 (by change 45≤r.toNat; omega)
  have h9 := lt_off r 55 (by change 55≤r.toNat; omega)
  have h10 := lt_off r 66 (by change 66≤r.toNat; omega)
  have h11 := lt_off r 78 (by change 78≤r.toNat; omega)
  have h12 := lt_on r 91 (by change r.toNat<91; omega)
  have hb : bar2 r 14 = 13 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨13,by decide⟩).1
private theorem bucket2_14 (r : Word) (lo : 91 ≤ r.toNat) (hi : r.toNat < 105) :
    bar2 r 14 = 14 ∧ amount2 r 14 = 91 := by
  have h0 := lt_off r 1 (by change 1≤r.toNat; omega)
  have h1 := lt_off r 3 (by change 3≤r.toNat; omega)
  have h2 := lt_off r 6 (by change 6≤r.toNat; omega)
  have h3 := lt_off r 10 (by change 10≤r.toNat; omega)
  have h4 := lt_off r 15 (by change 15≤r.toNat; omega)
  have h5 := lt_off r 21 (by change 21≤r.toNat; omega)
  have h6 := lt_off r 28 (by change 28≤r.toNat; omega)
  have h7 := lt_off r 36 (by change 36≤r.toNat; omega)
  have h8 := lt_off r 45 (by change 45≤r.toNat; omega)
  have h9 := lt_off r 55 (by change 55≤r.toNat; omega)
  have h10 := lt_off r 66 (by change 66≤r.toNat; omega)
  have h11 := lt_off r 78 (by change 78≤r.toNat; omega)
  have h12 := lt_off r 91 (by change 91≤r.toNat; omega)
  have hb : bar2 r 14 = 14 := by
    unfold bar2
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    rfl
  refine ⟨hb,?_⟩
  unfold amount2
  rw [hb]
  exact (formulas ⟨14,by decide⟩).1
theorem bracket2 (r : Word) (b : Nat) (ble : 1 ≤ b) (blt : b ≤ 14)
    (lo : b.choose 2 ≤ r.toNat) (hi : r.toNat < (b+1).choose 2) :
    bar2 r 14 = BitVec.ofNat 64 b ∧ amount2 r 14 = BitVec.ofNat 64 (b.choose 2) := by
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
