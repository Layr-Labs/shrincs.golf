import ShrincsGolfCandidate.BigRung.M.Grouped.Buffer
import ShrincsGolfCandidate.BigRung.GroupedWire
import ShrincsGolfCandidate.BigRung.M.Ver.StartState

namespace ShrincsGolfCandidate.BigRung.M.Grouped

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Ver

/-- The actual public 3,307-byte verifier inputs loaded by the competition harness. -/
abbrev shortInit (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :=
  initialState Image.groupedSubmission .verify (msg,pk,s)

private def prior (msg : Message) (pk : PublicKey) :=
  let table := Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase Image.verifyImage)) Image.verifyImage.data
  (table.writeBytesAsWords 0 (bytes msg)).writeBytesAsWords 64 (bytes pk)

private theorem short_eq (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    shortInit msg pk s = ((prior msg pk).writeBytesAsWords (BitVec.ofNat 64 2048) (bytes s)).setReg .x2
      (BitVec.ofNat 64 (dataBase Image.verifyImage)) := rfl

private theorem long_eq (msg : Message) (pk : PublicKey) (s : GroupedWire.Long) :
    Ver.Input.S0 msg pk s = ((prior msg pk).writeBytesAsWords (BitVec.ofNat 64 2048) (bytes s)).setReg .x2
      (BitVec.ofNat 64 (dataBase Image.verifyImage)) := rfl

private theorem wbw_pc (b : Word) : ∀ (l : List Byte) (s : MachineState),
    (s.writeBytesAsWords b l).pc = s.pc := by
  intro l
  induction h : l.length using Nat.strong_induction_on generalizing l b with
  | _ n ih =>
    intro s
    match l with
    | [] => simp
    | x :: xs =>
      rw [MachineState.writeBytesAsWords,ih _ (by simp at h ⊢; omega) _ _ rfl]
      rfl

theorem short_pc (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    (shortInit msg pk s).pc = 0x1000 := by
  rw [short_eq]; simp only [MachineState.pc_setReg,wbw_pc,prior]; rfl

theorem short_sp (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    (shortInit msg pk s).getReg .x2 = Ver.Start.W (Rv.DATA.base + 512) := by
  rw [short_eq,Image.getReg_setReg_x2]
  exact congrArg (BitVec.ofNat 64) (Image.dataBase_image .verify)

set_option maxRecDepth 100000 in
/-- The count-table area is still zero when the verifier starts. -/
theorem short_zero (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    ∀ j < 64, (shortInit msg pk s).getMem (Lib.CntInit.tabAddr j) = 0 := by
  intro j hj
  have ha : (Lib.CntInit.tabAddr j).toNat = Rv.DATA.base + 8 * j := by
    unfold Lib.CntInit.tabAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]
  have hD : dataBase Image.verifyImage = Rv.DATA.base + 512 := Image.dataBase_image .verify
  rw [short_eq, Image.getMem_setReg, Image.wbw_frame _ _ _ (by simp [bytes]) _ (Or.inr (by
      simp only [bytes, List.length_map, List.length_range, ha, Rv.DATA]; omega))]
  simp only [prior]
  rw [show (64 : Word) = BitVec.ofNat 64 64 from rfl, Image.wbw_frame _ _ _ (by simp [bytes]) _ (Or.inr (by
      simp only [bytes, List.length_map, List.length_range, ha, Rv.DATA]; omega)),
    show (0 : Word) = BitVec.ofNat 64 0 from rfl, Image.wbw_frame _ _ _ (by simp [bytes]) _ (Or.inr (by
      simp only [bytes, List.length_map, List.length_range, ha, Rv.DATA]; omega)),
    Image.wbw_frame _ _ _ (by rw [Image.verifyImage_data_length, hD]; simp only [Rv.DATA]; norm_num) _ (Or.inl (by
      rw [ha, hD]; omega))]
  rfl

/-- Reading the public input buffer only depends on memory outside the count tables. -/
theorem read_congr {u t : MachineState} {n : ℕ} (hn : n ≤ 3312)
    (h : ∀ a, ¬ Lib.CntInit.InTab a → u.getMem a = t.getMem a) :
    readBuffer u 2048 n = readBuffer t 2048 n := by
  have hb : ∀ i ∈ Finset.range n, (u.getByte (BitVec.ofNat 64 (2048 + i))).toNat * 2 ^ (8 * i) =
      (t.getByte (BitVec.ofNat 64 (2048 + i))).toNat * 2 ^ (8 * i) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    unfold MachineState.getByte
    rw [h]
    unfold Lib.CntInit.InTab
    rw [Lib.align_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (BitVec.ofNat 64 (2048 + i)).toNat / 8 * 8)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 2048 + i) (by omega)]
    simp only [Rv.DATA]; omega
  unfold readBuffer
  rw [Finset.sum_congr rfl hb]

private theorem last_short (s : GroupedWire.Short) :
    bytesToWordLE (((bytes s).drop (8*413)).take 8) = s.extractLsb' (64*413) 64 := by
  simp [bytesToWordLE, bytes]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  interval_cases j <;> simp (disch := decide)

private theorem short_word (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) (k : Nat) (hk : k<414) :
    (shortInit msg pk s).getMem (BitVec.ofNat 64 (2048+8*k)) = s.extractLsb' (64*k) 64 := by
  rw [short_eq,Image.getMem_setReg,(Image.wbw_getMem (bytes s) (prior msg pk) 2048
    (by rw [Ver.Input.length_bytes]; norm_num)).1 k (by rw [Ver.Input.length_bytes]; omega)]
  by_cases last : k = 413
  · subst k; exact last_short _
  · exact Ver.Input.encoded_word _ _ (by omega)

theorem short_read (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    readBuffer (shortInit msg pk s) 2048 3307 = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 26456 at hi
  rw [bufferWordBit _ _ _ hi (by decide),short_word _ _ _ _ (by omega)]
  simp only [BitVec.getLsbD_extractLsb',show i%64 < 64 from Nat.mod_lt _ (by decide),
    decide_true,Bool.true_and,Nat.div_add_mod]

private theorem word_of_buffer (s : MachineState) (k : Nat) (hk : k<414) :
    s.getMem (BitVec.ofNat 64 (2048+8*k)) = (readBuffer s 2048 3312).extractLsb' (64*k) 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb',bufferWordBit _ _ _ (by omega) (by decide)]
  simp [hi,show (64*k+i)/64=k by omega,show (64*k+i)%64=i by omega]

/-- Addresses not written by an aligned word-list load preserve their original value;
    this covers unaligned addresses in the memory model as well. -/
private theorem wbw_ne (s : MachineState) (base : Word) (bs : List Byte) (a : Word)
    (h : ∀ k, 8 * k < bs.length → a ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getMem a = s.getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
      · intro k hk
        simp only [List.length_drop, List.length_cons] at hk
        have hne := h (k + 1) (by simp; omega)
        intro heq; apply hne
        rw [heq, BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have h8 : (8 : Word).toNat = 8 := rfl
        rw [h8]; omega

/-- Public input outside the 414 signature words occupies exactly the same memory
    before short expansion and after loading the logical long signature. -/
private theorem off_sig (m : Message) (pk : PublicKey) (s : GroupedWire.Short) (raw : GroupedWire.Long)
    (a : Word) (ha : ∀ k < 414, a ≠ BitVec.ofNat 64 (2048+8*k)) :
    (shortInit m pk s).getMem a = (Ver.Input.S0 m pk raw).getMem a := by
  rw [short_eq,long_eq,Image.getMem_setReg,Image.getMem_setReg]
  rw [wbw_ne,wbw_ne]
  all_goals
    intro k hk; rw [Ver.Input.length_bytes] at hk
    exact (ha k (by omega)) ∘ (fun he => he.trans (BitVec.ofNat_add 2048 (8*k)).symm)

theorem keep_of_expanded (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) (u t : MachineState)
    (sp : t.getReg .x2 = Ver.Start.W Rv.DATA.base)
    (hu : ∀ a, ¬ Lib.CntInit.InTab a → u.getMem a = (shortInit msg pk s).getMem a)
    (tabu : ∀ j < 64, u.getMem (Lib.CntInit.tabAddr j) = Image.dataDw j)
    (hm : ∀ a, t.getMem a = expandMemory u a)
    (buf : readBuffer t 2048 3312 = GroupedWire.expand0 s) :
    Start.Keep ⟨msg,pk,GroupedWire.expand0 s⟩ t := by
  let raw := GroupedWire.expand0 s
  have mem (a : Word) (ha : ¬ Lib.CntInit.InTab a) : t.getMem a = (Ver.Input.S0 msg pk raw).getMem a := by
    by_cases hit : ∃ k < 414, a = BitVec.ofNat 64 (2048+8*k)
    · obtain ⟨k,hk,rfl⟩ := hit
      rw [word_of_buffer t k hk,buf]
      exact (Ver.Input.mem_sig msg pk raw k hk).symm
    · push Not at hit
      rw [hm,expandMemory]
      have n0 := hit 410 (by decide)
      have n1 := hit 411 (by decide)
      have n2 := hit 412 (by decide)
      have n3 := hit 413 (by decide)
      change a ≠ 5328 at n0; change a ≠ 5336 at n1; change a ≠ 5344 at n2; change a ≠ 5352 at n3
      simp only [n0,n1,n2,n3,if_false]
      rw [hu a ha]
      exact off_sig _ _ _ _ a hit
  refine ⟨sp,fun a _ ha => mem a ha,
    ⟨(mem 176 (by decide)).trans (Ver.Input.mem_zero _ _ _ _ (by decide) (by decide)),
    (mem 184 (by decide)).trans (Ver.Input.mem_zero _ _ _ _ (by decide) (by decide))⟩, ?_⟩
  intro j hj
  have ha : (Lib.CntInit.tabAddr j).toNat = Rv.DATA.base + 8 * j := by
    unfold Lib.CntInit.tabAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Rv.DATA]; omega)]
  have ne (c : Word) (hc : c.toNat < 6000) : Lib.CntInit.tabAddr j ≠ c := by
    intro e; rw [e] at ha; simp only [Rv.DATA] at ha; omega
  rw [hm, expandMemory, if_neg (ne 5352 (by decide)), if_neg (ne 5344 (by decide)), if_neg (ne 5336 (by decide)),
    if_neg (ne 5328 (by decide))]
  exact tabu j hj

end ShrincsGolfCandidate.BigRung.M.Grouped
