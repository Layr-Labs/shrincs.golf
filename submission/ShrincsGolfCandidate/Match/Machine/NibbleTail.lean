import ShrincsGolfCandidate.S2795.Machine.Base

namespace ShrincsGolfCandidate.S2769.Machine.NibbleTail

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- Two consecutive path widths are stored in the low and high nibble of one byte. -/
def low (x : BitVec 8) : BitVec 8 := x &&& 15
def high (x : BitVec 8) : BitVec 8 := x >>> 4

theorem low_eq (b : BitVec 8) : ((b.zeroExtend 64) &&& 15#64).truncate 8 = low b := by
  revert b
  decide +kernel

theorem high_eq (b : BitVec 8) : ((b.zeroExtend 64) >>> 4).truncate 8 = high b := by
  revert b
  decide +kernel

/-- The output cursor remains below unread input before every iteration. -/
theorem room (i j : Nat) (hi : i < 72) (hj : i < j) : 0xffff70 + 2 * i + 1 < 0xffffb8 + j := by omega

def loopWords : List (BitVec 32) :=
  [0x00014283#32, 0x00f2f393#32, 0x00730023#32, 0x0042d293#32, 0x005300a3#32, 0x00110113#32, 0x00230313#32, 0xfff162e3#32]

private def andWords : List (BitVec 32) := (loopWords.drop 1).take 1
private def shiftWords : List (BitVec 32) := (loopWords.drop 3).take 1
private def backWords : List (BitVec 32) := (loopWords.drop 5).take 3

shrincs_block andProof := symRun {} andWords 0x1000#64 2
shrincs_block shiftProof := symRun {} shiftWords 0x1000#64 2
shrincs_block backProof := symRun {} backWords 0x1000#64 4

private theorem andIndep : allPcIndep andWords = true := rfl
private theorem shiftIndep : allPcIndep shiftWords = true := rfl
private theorem backIndep : allPcIndep backWords = true := rfl
private theorem andPres : regFilePreserved [.x7] andProof.res.st.regs = true := rfl
private theorem shiftPres : regFilePreserved [.x5] shiftProof.res.st.regs = true := rfl
private theorem backPres : regFilePreserved [.x2, .x6] backProof.res.st.regs = true := rfl
private theorem andMem : andProof.res.st.mem = [] := rfl
private theorem shiftMem : shiftProof.res.st.mem = [] := rfl
private theorem backMem : backProof.res.st.mem = [] := rfl

private theorem setByte_mem_congr {s t : MachineState} (hm : ∀ a, s.getMem a = t.getMem a)
    (p : Word) (v : BitVec 8) (a : Word) : (s.setByte p v).getMem a = (t.setByte p v).getMem a := by
  by_cases h : a = alignToDword p
  · subst a
    simp only [MachineState.setByte, MachineState.getMem_setMem_eq, hm]
  · rw [getMem_setByte_ne _ _ _ _ h, getMem_setByte_ne _ _ _ _ h, hm]

def writePair (s : MachineState) (p : Word) (b : BitVec 8) : MachineState :=
  (s.setByte p (low b)).setByte (p + 1#64) (high b)

/-- Run one iteration of the suffix expander, including its loop backedge. -/
theorem one {image : Image} {R : Word} (hcode : CodeAt image R loopWords)
    (s : MachineState) (j : Nat) (hj : j < 72) (hp : s.pc = R)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + j))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * j))
    (h31 : s.getReg .x31 = 0x1000000#64) :
    ∃ t, Steps image s 8 8 t ∧
      t.pc = (if j + 1 < 72 then R else R + 32#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + (j + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * (j + 1)) ∧
      RegsPreserved [.x2, .x5, .x6, .x7] s t ∧
      (∀ a, t.getMem a = (writePair s (BitVec.ofNat 64 (0xffff70 + 2*j))
        (s.getByte (BitVec.ofNat 64 (0xffffb8 + j)))).getMem a) := by
  let src : Word := BitVec.ofNat 64 (0xffffb8 + j)
  let dst : Word := BitVec.ofNat 64 (0xffff70 + 2 * j)
  let b := s.getByte src
  have src_nat : src.toNat = 0xffffb8 + j := bv_ofNat_toNat_of_lt (by omega)
  have dst_nat : dst.toNat = 0xffff70 + 2*j := bv_ofNat_toNat_of_lt (by omega)
  have dst1_nat : (dst + 1#64).toNat = 0xffff70 + 2*j + 1 := by
    change (BitVec.ofNat 64 (0xffff70 + 2*j) + BitVec.ofNat 64 1).toNat = _
    rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
  have av (a : Word) (ha : a.toNat < 0x1000000) : accessValid a 1 = true :=
    accessValid_of_nat a 1 (by unfold MEMORY_BYTES; omega) (by omega)
  have hf0 : fetch image s = some (.base (.LBU .x5 .x2 0#12)) := by
    rw [CodeAt.fetch_at hcode 0 0x00014283#32 rfl s (by simpa using hp)]
    rfl
  have hs0 := Steps.of_lbu hf0 (by simpa [h2, src, signExtend12] using av src (by omega))
  let u := (s.setReg .x5 (b.zeroExtend 64)).setPC (s.pc + 4#64)
  have hu0 : Steps image s 1 1 u := by simpa [u, b, src, h2, signExtend12] using hs0
  have hup : u.pc = R + 4#64 := by change s.pc + _ = _; rw [hp]
  have ur : RegsPreserved [.x5] s u := fun r hr => by
    change ((s.setReg .x5 _).setPC _).getReg r = _
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have as := symRun_reloc andProof andIndep (CodeAt.sub hcode 1 1 (by decide)) u hup trivial
  let v := andProof.res.st.toState u (andProof.res.pc.eval u + ((R + 4#64) - 0x1000#64))
  have vp : v.pc = R + 8#64 := by
    change andProof.res.pc.eval u + ((R + 4#64) - 0x1000#64) = _
    simp only [andProof.res, E.eval]; bv_omega
  have vr := SymState.regsPreserved andPres u v.pc
  have v6 : v.getReg .x6 = dst := ((vr .x6 (by decide)).trans (ur .x6 (by decide))).trans h6
  have v7 : (v.getReg .x7).truncate 8 = low b := by
    change ((b.zeroExtend 64) &&& 15#64).truncate 8 = _
    exact low_eq b
  have hf2 : fetch image v = some (.base (.SB .x6 .x7 0#12)) := by
    rw [CodeAt.fetch_at hcode 2 0x00730023#32 rfl v vp]
    rfl
  have hs2 := Steps.of_sb hf2 (by simpa [v6, signExtend12] using av dst (by omega))
  let w := (v.setByte dst (low b)).setPC (v.pc + 4#64)
  have hw : Steps image v 1 1 w := by simpa [w, v6, v7, signExtend12] using hs2
  have wp : w.pc = R + 12#64 := by
    change v.pc + _ = _
    rw [vp]; bv_omega
  have sh := symRun_reloc shiftProof shiftIndep (CodeAt.sub hcode 3 1 (by decide)) w wp trivial
  let x := shiftProof.res.st.toState w (shiftProof.res.pc.eval w + ((R + 12#64) - 0x1000#64))
  have xp : x.pc = R + 16#64 := by
    change shiftProof.res.pc.eval w + ((R + 12#64) - 0x1000#64) = _
    simp only [shiftProof.res, E.eval]; bv_omega
  have wr : ∀ r, w.getReg r = v.getReg r := fun r => rfl
  have xr := SymState.regsPreserved shiftPres w x.pc
  have x6 : x.getReg .x6 = dst := ((xr .x6 (by decide)).trans (wr .x6)).trans v6
  have x5 : (x.getReg .x5).truncate 8 = high b := by
    have old : w.getReg .x5 = b.zeroExtend 64 := (wr .x5).trans (vr .x5 (by decide))
    change (w.getReg .x5 >>> 4).truncate 8 = _
    rw [old]; exact high_eq b
  have hf4 : fetch image x = some (.base (.SB .x6 .x5 1#12)) := by
    rw [CodeAt.fetch_at hcode 4 0x005300a3#32 rfl x xp]
    rfl
  have hs4 := Steps.of_sb hf4 (by rw [x6]; exact av (dst + 1#64) (by omega))
  let y := (x.setByte (dst + 1#64) (high b)).setPC (x.pc + 4#64)
  have hy : Steps image x 1 1 y := by simpa [y, x6, x5, signExtend12] using hs4
  have yp : y.pc = R + 20#64 := by
    change x.pc + _ = _
    rw [xp]; bv_omega
  have ys : RegsPreserved [.x5, .x7] s y := fun r hr => by
    have h5 : r ≠ .x5 := fun h => hr (by simp [h])
    have h7 : r ≠ .x7 := fun h => hr (by simp [h])
    exact (xr r (by simpa using h5)).trans
      ((wr r).trans ((vr r (by simpa using h7)).trans (ur r (by simpa using h5))))
  have y2 : y.getReg .x2 = src := (ys .x2 (by decide)).trans h2
  have y6 : y.getReg .x6 = dst := (ys .x6 (by decide)).trans h6
  have y31 : y.getReg .x31 = 0x1000000#64 := (ys .x31 (by decide)).trans h31
  have ht := symRun_reloc backProof backIndep (CodeAt.sub hcode 5 3 (by decide)) y yp trivial
  let t := backProof.res.st.toState y (backProof.res.pc.eval y + ((R + 20#64) - 0x1000#64))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 (0xffffb8 + (j + 1)) := by
    change y.getReg .x2 + 1#64 = _
    rw [y2]; exact bv_ofNat_add _ _
  have t6 : t.getReg .x6 = BitVec.ofNat 64 (0xffff70 + 2 * (j + 1)) := by
    change y.getReg .x6 + 2#64 = _
    rw [y6, show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hcmp : BitVec.ult (y.getReg .x2 + 1#64) (y.getReg .x31) = decide (j + 1 < 72) := by
    rw [y2, y31]
    change BitVec.ult (BitVec.ofNat 64 (0xffffb8 + j) + BitVec.ofNat 64 1) _ = _
    rw [bv_ofNat_add]
    unfold BitVec.ult
    rw [bv_ofNat_toNat_of_lt (by omega), show (0x1000000#64).toNat = 0x1000000 from rfl]
    exact decide_eq_decide.mpr (by constructor <;> omega)
  refine ⟨t, (((((hu0.trans as).trans hw).trans sh).trans hy).trans ht), ?_, t2, t6, ?_, ?_⟩
  · change backProof.res.pc.eval y + ((R + 20#64) - 0x1000#64) = _
    simp only [backProof.res, E.eval, CmpOp.eval, BinOp.eval, hcmp]
    by_cases h : j + 1 < 72 <;> simp [h] <;> bv_omega
  · exact ys.trans (SymState.regsPreserved backPres y t.pc)
      (by intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h])
      (by intro r h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h <;> simp [h])
  · intro a
    have hmT : ∀ a, t.getMem a = y.getMem a := SymState.memEq_of_nil backMem y t.pc
    have hmX : ∀ a, x.getMem a = w.getMem a := SymState.memEq_of_nil shiftMem w x.pc
    have hmV : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil andMem u v.pc a).trans rfl
    simp only [hmT, y, MachineState.getMem_setPC, writePair]
    apply setByte_mem_congr
    intro a'
    simp only [hmX, w, MachineState.getMem_setPC]
    exact setByte_mem_congr hmV dst (low b) a'

private def source (j : Nat) : Word := BitVec.ofNat 64 (0xffffb8 + j)
private def output (j : Nat) : Word := BitVec.ofNat 64 (0xffff70 + 2 * j)
private def outputHi (j : Nat) : Word := output j + 1#64

private theorem source_nat {i : Nat} (hi : i < 72) : (source i).toNat = 0xffffb8 + i :=
  bv_ofNat_toNat_of_lt (by omega)

private theorem output_nat {i : Nat} (hi : i < 72) : (output i).toNat = 0xffff70 + 2 * i :=
  bv_ofNat_toNat_of_lt (by omega)

private theorem outputHi_nat {i : Nat} (hi : i < 72) : (outputHi i).toNat = 0xffff70 + 2 * i + 1 := by
  unfold outputHi output; rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
    bv_ofNat_toNat_of_lt (by omega)]

private theorem getByte_mem_congr {s t : MachineState} (hm : ∀ a, s.getMem a = t.getMem a) (a : Word) :
    s.getByte a = t.getByte a := by
  unfold MachineState.getByte; rw [hm]

private theorem apart {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun hab => h (congrArg BitVec.toNat hab)

private theorem unaffected {s : MachineState} (j : Nat) (hj : j < 72) (b : BitVec 8)
    (a : Word) (ha : a.toNat < 0xffff70) : (writePair s (output j) b).getMem a = s.getMem a := by
  have ha0 : a ≠ alignToDword (output j) := by
    apply apart; rw [alignToDword_toNat, output_nat hj]; omega
  have ha1 : a ≠ alignToDword (outputHi j) := by
    apply apart; rw [alignToDword_toNat, outputHi_nat hj]; omega
  unfold writePair outputHi at *
  rw [getMem_setByte_ne _ _ _ a ha1, getMem_setByte_ne _ _ _ a ha0]

private theorem keepByte {s : MachineState} (j : Nat) (hj : j < 72)
    (b : BitVec 8) (a : Word)
    (ha : a.toNat < 0xffff70 + 2*j ∨ 0xffff70 + 2*j + 1 < a.toNat) :
    (writePair s (output j) b).getByte a = s.getByte a := by
  have h0 : a ≠ output j := by apply apart; rw [output_nat hj]; omega
  have h1 : a ≠ outputHi j := by apply apart; rw [outputHi_nat hj]; omega
  unfold writePair outputHi at *
  rw [getByte_setByte_ne _ _ _ _ h1, getByte_setByte_ne _ _ _ _ h0]

private theorem added {s : MachineState} (j : Nat) (hj : j < 72) (b : BitVec 8) :
    (writePair s (output j) b).getByte (output j) = low b ∧
    (writePair s (output j) b).getByte (outputHi j) = high b := by
  have h : output j ≠ outputHi j := by
    apply apart; rw [output_nat hj, outputHi_nat hj]; omega
  unfold writePair
  exact ⟨(getByte_setByte_ne _ _ _ _ h).trans (getByte_setByte_eq _ _ _), getByte_setByte_eq _ _ _⟩

private def InputAt (s : MachineState) (data : Nat → BitVec 8) (j : Nat) : Prop :=
  ∀ i, j ≤ i → i < 72 → s.getByte (source i) = data i

private def OutputAt (s : MachineState) (data : Nat → BitVec 8) (j : Nat) : Prop :=
  ∀ i < j, s.getByte (output i) = low (data i) ∧ s.getByte (outputHi i) = high (data i)

/-- The input and output ranges overlap only where the input bytes have already been read. -/
private theorem complete {image : Image} {R : Word} (hcode : CodeAt image R loopWords) (data : Nat → BitVec 8) :
    ∀ n j : Nat, n + j = 72 → ∀ s : MachineState,
    s.pc = (if j < 72 then R else R + 32#64) →
    s.getReg .x2 = source j → s.getReg .x6 = output j → s.getReg .x31 = 0x1000000#64 →
    InputAt s data j → OutputAt s data j →
    ∃ t, Steps image s (8 * n) (8 * n) t ∧ t.pc = R + 32#64 ∧
      RegsPreserved [.x2, .x5, .x6, .x7] s t ∧ OutputAt t data 72 ∧
      (∀ a, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧ t.getReg .x6 = 0x1000000#64 := by
  intro n
  induction n with
  | zero =>
    intro j h s hp _ h6 _ _ hw
    have hj : j = 72 := by omega
    subst j
    exact ⟨s, Steps.refl s, by simpa using hp, RegsPreserved.refl _ _, hw, (fun _ _ => rfl), h6⟩
  | succ n ih =>
    intro j h s hp h2 h6 h31 hin hout
    have hj : j < 72 := by omega
    obtain ⟨u, hstep, up, u2, u6, ur, um⟩ := one hcode s j hj (by simpa [hj] using hp) h2 h6 h31
    have hb : ∀ a, u.getByte a = (writePair s (output j) (data j)).getByte a :=
      getByte_mem_congr (fun a => by rw [← hin j le_rfl hj]; exact um a)
    have huout : OutputAt u data (j+1) := by
      intro i hi
      by_cases he : i = j
      · subst i
        rw [hb, hb]
        exact added _ hj _
      · have hij : i < j := by omega
        have h0 : (output i).toNat < 0xffff70 + 2*j := by rw [output_nat (by omega)]; omega
        have h1 : (outputHi i).toNat < 0xffff70 + 2*j := by rw [outputHi_nat (by omega)]; omega
        rw [hb, hb, keepByte j hj _ _ (.inl h0), keepByte j hj _ _ (.inl h1)]
        exact hout i hij
    have huin : InputAt u data (j+1) := by
      intro i hi h72
      have ha : 0xffff70 + 2*j + 1 < (source i).toNat := by rw [source_nat h72]; exact room j i hj (by omega)
      rw [hb, keepByte j hj _ _ (.inr ha)]
      exact hin i (by omega) h72
    have hum : ∀ a, a.toNat < 0xffff70 → u.getMem a = s.getMem a := fun a ha =>
      (um a).trans (unaffected j hj _ a ha)
    obtain ⟨t, hrest, tp, tr, tout, tm, t6⟩ := ih (j+1) (by omega) u up u2 u6
      ((ur .x31 (by decide)).trans h31) huin huout
    exact ⟨t, Steps.of_eq (hstep.trans hrest) (by omega) (by omega), tp,
      ur.trans tr (fun _ h => h) (fun _ h => h), tout, (fun a ha => (tm a ha).trans (hum a ha)), t6⟩

theorem run {image : Image} {R : Word} (hcode : CodeAt image R loopWords) (data : Nat → BitVec 8)
    (s : MachineState) (hp : s.pc = R) (h2 : s.getReg .x2 = 0xffffb8#64)
    (h6 : s.getReg .x6 = 0xffff70#64) (h31 : s.getReg .x31 = 0x1000000#64)
    (hin : ∀ i < 72, s.getByte (source i) = data i) :
    ∃ t, Steps image s 576 576 t ∧ t.pc = R + 32#64 ∧
      RegsPreserved [.x2, .x5, .x6, .x7] s t ∧
      (∀ i < 72, t.getByte (output i) = low (data i) ∧ t.getByte (outputHi i) = high (data i)) ∧
      (∀ a, a.toNat < 0xffff70 → t.getMem a = s.getMem a) ∧ t.getReg .x6 = 0x1000000#64 := by
  exact complete hcode data 72 0 rfl s hp h2 h6 h31 (fun i _ hi => hin i hi) (by simp [OutputAt])

private theorem wordOfBytes (s : MachineState) (a : Nat) (hal : a % 8 = 0)
    (hra : a + 8 < 2 ^ 64) (w : Word)
    (h : ∀ b < 8, s.getByte (BitVec.ofNat 64 (a + b)) = extractByte w b) :
    s.getMem (BitVec.ofNat 64 a) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let addr := BitVec.ofNat 64 a
  have ha : addr.toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have he := getByte_aligned_eq s addr (by rw [ha]; exact hal) 0 (k / 8) (by omega) (by rw [ha]; omega)
  rw [ha, Nat.mul_zero, Nat.zero_add, show (BitVec.ofNat 64 (8 * 0)) = 0#64 from rfl, BitVec.add_zero] at he
  have hh : extractByte (s.getMem addr) (k/8) = extractByte w (k/8) := he.symm.trans (h _ (by omega))
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (k%8)) hh
  change (extractByte (s.getMem addr) (k/8)).getLsbD (k%8) =
    (extractByte w (k/8)).getLsbD (k%8) at eq
  rw [extractByte_getLsbD, extractByte_getLsbD, show (k / 8) * 8 + k % 8 = k by omega,
      decide_eq_true (show k % 8 < 8 by omega)] at eq
  simpa using eq

theorem words {s : MachineState} {data : Nat → BitVec 8} (h : OutputAt s data 72)
    (table : Nat → Word)
    (check : ∀ k < 18, ∀ b < 4, low (data (4*k+b)) = extractByte (table k) (2*b) ∧
      high (data (4*k+b)) = extractByte (table k) (2*b+1)) :
    ∀ k < 18, s.getMem (BitVec.ofNat 64 (0xffff70 + 8*k)) = table k := by
  intro k hk
  apply wordOfBytes _ _ (by omega) (by omega)
  intro b hb
  obtain ⟨hl, hh⟩ := h (4*k+b/2) (by omega)
  obtain ⟨cl, ch⟩ := check k hk (b/2) (by omega)
  by_cases e : b % 2 = 0
  · have eb : 2 * (b/2) = b := by omega
    rw [eb] at cl
    have ep : output (4*k + b/2) = BitVec.ofNat 64 (0xffff70 + 8*k + b) := by
      unfold output; congr 1; omega
    rw [ep] at hl
    exact hl.trans cl
  · have eb : 2 * (b/2) + 1 = b := by omega
    rw [eb] at ch
    have ep : outputHi (4*k + b/2) = BitVec.ofNat 64 (0xffff70 + 8*k + b) := by
      unfold outputHi output; rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      congr 1; omega
    rw [ep] at hh
    exact hh.trans ch

end ShrincsGolfCandidate.S2769.Machine.NibbleTail
