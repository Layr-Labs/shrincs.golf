import ShrincsGolfCandidate.Wct5.Machine.GroupedNormalWords
import ShrincsGolfCandidate.Wct5.Machine.GroupedNormalEntry
import ShrincsGolfCandidate.Wct5.GroupedFields
import ShrincsGolfCandidate.Wct5.GroupedFastBridge
import ShrincsGolfCandidate.Wct5.GroupedBudget

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyOuter

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire GroupedScheme GroupedFast
open Machine.Rv Machine.Images Machine.Helpers Machine.GroupedNormalize
open Security.FiniteTable
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem base_bit (s : Short) (i : Nat) (hi : i < 27391) :
    (baseWire s).getLsbD i = s.getLsbD i := by
  rw [baseWire,bit_amend _ _ _ (by omega),replayBit,if_pos hi]

private theorem pure_extract (s : Short) (j n : Nat) (hi : j+n ≤ 27391) :
    (baseWire s).extractLsb' j n = s.extractLsb' j n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  simp only [BitVec.getLsbD_extractLsb',h,decide_true,Bool.true_and,base_bit _ _ (by omega : j+i<27391)]

private theorem base_parsed {sig : Short} {p : ParsedSig} (hd : decodeSig (baseWire sig) = some p) :
    p = parsedAt (baseWire sig) := by
  exact (Option.some.inj hd).symm

private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Short) :
    initialState submission .verify (msg, pk, sig) =
      (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  have hdb : Riscv.dataBase verifyImage = MEMORY_BYTES := by decide
  have hdata : verifyImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]
  rfl

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Short) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Short) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Short)
    (i : Nat) (hi : i < 3435) :
    (initialState submission .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) =
      sig.extractLsb' (8 * i) 8 := by
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi

private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Short)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Short)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_sig_r (msg : Message) (pk : PublicKey) (sig : Short)
    {p : ParsedSig} (hdec : decodeSig (baseWire sig) = some p) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64 := by
  have hbytes : ∀ i < 3435, (initialState submission .verify (msg, pk, sig)).getByte
      (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8 * i) 8 := fun i hi => by
    rw [bv_ofNat_add]; exact initialState_verify_sigBytes msg pk sig i hi
  have rEq : p.r = sig.extractLsb' 0 128 := by
    rw [base_parsed hdec]
    exact pure_extract sig 0 128 (by decide)
  rw [rEq]
  have hm0 := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 0 (by decide)
  have hm1 := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 1 (by decide)
  constructor
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 LAYOUT_SIG := by decide
    rw [ha] at hm0; rw [hm0]
    change sig.extractLsb' 0 64 = (sig.extractLsb' 0 128).extractLsb' 0 64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, Nat.zero_add, show i < 128 by omega, decide_true, Bool.true_and]
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 1) = BitVec.ofNat 64 (LAYOUT_SIG + 8) := by decide
    rw [ha] at hm1; rw [hm1]
    change sig.extractLsb' 64 64 = (sig.extractLsb' 0 128).extractLsb' 64 64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, Nat.zero_add, show 64+i < 128 by omega, decide_true, Bool.true_and]

private theorem public_node_at (s : MachineState) (sig : Short) (p : ParsedSig)
    (hbytes : ∀ i < 3435, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hdec : decodeSig (baseWire sig) = some p) (k : Fin TOTAL_NODES) :
    SigNodeAt s k.val (p.nodes k) := by
  have hbase_al : (BitVec.ofNat 64 LAYOUT_SIG).toNat % 8 = 0 := by decide
  have hbytes' : ∀ i < 3435, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) =
      sig.extractLsb' (8 * i) 8 := by
    intro i hi
    have hadd : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i = BitVec.ofNat 64 (LAYOUT_SIG + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hadd]; exact hbytes i hi
  have hn : p.nodes k = mkNode (sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128)
      (sig.getLsbD (8 * OFF_HI + k.val)) := by
    rw [base_parsed hdec]
    change BitVec.cons ((baseWire sig).getLsbD (27136+k.val))
      ((baseWire sig).extractLsb' (128+128*k.val) 128) = _
    have hk := k.isLt
    simp only [TOTAL_NODES] at hk
    rw [base_bit sig _ (by omega),pure_extract sig _ _ (by omega)]
    rw [show 128 + 128*k.val = 8*(OFF_NODES+16*k.val) by unfold OFF_NODES; omega]
    rfl
  rw [hn]
  have hk := k.isLt
  have hlo0 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val)) =
      sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 64 := by
    have hm := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
      (by simp [LAYOUT_SIG]) hbytes' (2 + 2 * k.val)
      (by simp [TOTAL_NODES] at *; omega)
    have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * (2 + 2 * k.val)) =
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG, OFF_NODES]; omega
    rw [ha] at hm
    simpa [OFF_NODES, show 64 * (2 + 2 * k.val) = 8 * (16 + 16 * k.val) by omega] using hm
  have hlo1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (OFF_NODES + 16 * k.val) + 64) 64 := by
    have hm := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
      (by simp [LAYOUT_SIG]) hbytes' (2 + 2 * k.val + 1)
      (by simp [TOTAL_NODES] at *; omega)
    have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * (2 + 2 * k.val + 1)) =
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG, OFF_NODES]; omega
    rw [ha] at hm
    simpa [OFF_NODES, show 64 * (2 + 2 * k.val + 1) = 8 * (16 + 16 * k.val) + 64 by omega] using hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo0, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ↓reduceIte]
  · rw [hlo1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo1, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ↓reduceIte, Nat.add_assoc]
  · rw [nodeHi_mkNode]
    have hb := hbytes (OFF_HI + k.val / 8) (by simp [OFF_HI, TOTAL_NODES] at *; omega)
    rw [show LAYOUT_SIG + (OFF_HI + k.val / 8) = LAYOUT_SIG + OFF_HI + k.val / 8 by omega] at hb
    rw [hb, BitVec.getLsbD_extractLsb']
    have hlt8 : k.val % 8 < 8 := Nat.mod_lt _ (by decide)
    simp [hlt8, show 8 * (OFF_HI + k.val / 8) + k.val % 8 = 8 * OFF_HI + k.val by omega]

abbrev Inner : Prop := ∀ (msg : Message) (pk : PublicKey) (sig : Short)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1004#64)
    (hbase₀ : s₀.getReg .x5 = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hnodes₀ : ∀ p, decodeSig (baseWire sig) = some p → ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hctrFts₀ : ∀ p, decodeSig (baseWire sig) = some p →
      (s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 19 28 = p.ctrFts)
    (hsigR₀ : ∀ p, decodeSig (baseWire sig) = some p →
      s₀.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
      s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hctrHt₀ : ∀ p, decodeSig (baseWire sig) = some p → ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (hbaseF : ∀ p, decodeSig (baseWire sig) = some p → p.ctrFts.toNat % 4 = 0)
    (hbaseHt : ∀ p, decodeSig (baseWire sig) = some p → ∀ l, (p.ctrsHt l).toNat % 2 = 0),
    SimRun verifyImage s₀ (verifyFast (msg, pk, sig)) 160000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 100001 ≤ 687000)

/-- Read the last three public bytes in the aligned final machine word. -/
private theorem publicLast24 (s : MachineState) (sig : Short)
    (hbytes : ∀ i < 3435, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8*i) 8) :
    (s.getMem 0xdb8#64).extractLsb' 0 24 = sig.extractLsb' 27456 24 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  let b := j / 8
  let r := j % 8
  have hb : b < 3 := by dsimp [b]; omega
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have ha := getByte_aligned_eq s (BitVec.ofNat 64 LAYOUT_SIG) (by decide) 429 b (by omega) (by change 80+8*429+b < 2^64; omega)
  have ha' : BitVec.ofNat 64 ((BitVec.ofNat 64 LAYOUT_SIG).toNat+(8*429+b)) =
      BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8*429+b) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [ha',hbytes _ (by omega)] at ha
  have hv := congrArg (fun x : BitVec 8 => x.getLsbD r) ha
  rw [extractByte_getLsbD] at hv
  have hm : b*8+r=j := by dsimp [b,r]; omega
  have hw : 8*(8*429+b)+r=27456+j := by omega
  simp only [hr, hj, decide_true, Bool.true_and, BitVec.getLsbD_extractLsb', Nat.zero_add, hm, hw] at hv ⊢
  exact hv.symm

/-- Expand the grouped counters before running the tree verifier. -/
private theorem verify_simRun (verify_simRun_aux : Inner) (msg : Message) (pk : PublicKey) (sig : Short) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig)) (verifyFast (msg, pk, sig)) 210000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ 687000) := by
  let s := initialState submission .verify (msg, pk, sig)
  have hb : ∀ i < 3435, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i)) = sig.extractLsb' (8*i) 8 :=
    initialState_verify_sigBytes msg pk sig
  have hba : ∀ i < 3435, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8*i) 8 :=
    fun i hi => by rw [bv_ofNat_add]; exact hb i hi
  let a := s.getMem 0xda8#64
  let m := s.getMem 0xdb0#64
  let n := s.getMem 0xdb8#64
  have ha : a = sig.extractLsb' 27328 64 := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hba 427 (by decide)
  have hm : m = sig.extractLsb' 27392 64 := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hba 428 (by decide)
  have hn : n.extractLsb' 0 24 = sig.extractLsb' 27456 24 := publicLast24 s sig hba
  let t := pre s
  have t0 : t.getMem 0xda8#64 = (baseWire sig).extractLsb' 27328 64 := by
    rw [show t=pre s by rfl,pre_mem]
    exact normalized_a sig a ha
  have t1 : t.getMem 0xdb0#64 = (baseWire sig).extractLsb' 27392 64 := by
    rw [show t=pre s by rfl,pre_mem]
    exact normalized_m sig a m ha hm
  have t2 : (t.getMem 0xdb8#64).extractLsb' 0 32 = (baseWire sig).extractLsb' 27456 32 := by
    rw [show t=pre s by rfl,pre_mem]
    exact normalized_n sig m n hm hn
  have hw := entrySteps (img:=verifyImage)
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
    (CodeAt.of_take (by decide) (by decide) (by decide) rfl)
    s (initialState_verify_pc msg pk sig)
  have below (i : Nat) (hi : i < 3496) : (UnpackEntry.post t).getMem (BitVec.ofNat 64 i) = s.getMem (BitVec.ofNat 64 i) :=
    (UnpackEntry.below t i hi).trans (pre_below s i hi)
  have hinner := verify_simRun_aux msg pk sig (UnpackEntry.post t) (UnpackEntry.pc t) (UnpackEntry.base t)
    ((UnpackEntry.sp t).trans ((pre_sp s).trans (initialState_verify_sp msg pk sig)))
    (fun p hd k => UnpackEntry.node_preserved t k _ (pre_node s k _ (public_node_at s sig p hb hd k)))
    (fun k hk => (below _ (by unfold LAYOUT_PK; omega)).trans (initialState_verify_pk msg pk sig k hk))
    (fun k hk => (below _ (by unfold LAYOUT_MSG; omega)).trans (initialState_verify_msg msg pk sig k hk))
    (fun p hd => by
      change ((UnpackEntry.post t).getMem 0xda8#64).extractLsb' 19 28 = _
      rw [UnpackEntry.mem]
      exact UnpackFields.ctrFts (baseWire sig) _ _ _ t0 t1 t2 p hd)
    (fun p hd => by
      obtain ⟨h0,h1⟩ := initialState_verify_sig_r msg pk sig hd
      exact ⟨(below _ (by decide)).trans h0,(below _ (by decide)).trans h1⟩)
    (fun p hd l j hj => by
      have h := UnpackFields.ctrHt (baseWire sig) _ _ _ t0 t1 t2 p hd l j hj
      change Fin 5 at l
      fin_cases l <;> interval_cases j <;> simp only [MachineState.getByte,UnpackEntry.mem] <;> exact h)
    (fun p hd => (base_aligned hd).1) (fun p hd => (base_aligned hd).2)
  refine (SimRun.steps_then hw hinner).conseq (m₂ := 210000) (by decide) ?_
  rintro t idealOut cost ⟨c,⟨hf,hx,hout,hcy⟩,_,rfl⟩ _
  exact ⟨hf,hx,hout,by simp only [ExecCost.add]; omega⟩

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (inner : Inner) (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ 687000)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (verifyFast input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun inner msg pk sig).halt (by decide : 210000 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨hf, hx5, hout, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-! ### Exported `Certificate` Verification Requirements -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = Helpers.hashCalls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = 1 + Helpers.hashCalls h (k (h q))
    rw [ih (h q)]

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      calls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [calls_bind]
  simp only [calls_pure, Nat.add_zero]

theorem verify_output (inner : Inner) (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (verifyFast input) := by
  rw [(run_verify_eval_fields h submission input).1]
  exact ((verify_execSim inner input).eval h).1

theorem verify_compressions (inner : Inner) (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (verifyFast input) := by
  rw [(run_verify_eval_fields h submission input).2.1]
  exact ((verify_execSim inner input).eval h).2.1

theorem verify_calls (inner : Inner) (h : Hash) (input : Input submission.sizes .verify) :
    calls h (verifyFast input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, calls_eq_hashCalls, calls_eq_hashCalls]
  exact le_of_eq ((verify_execSim inner input).hashCalls_eq h).symm

theorem verify_cycles (inner : Inner) : submission.VerificationCycles 687000 := by
  intro h input
  rw [(run_verify_eval_fields h submission input).2.2]
  exact ((verify_execSim inner input).eval h).2.2

theorem verify_compressionLimit (inner : Inner) : submission.VerificationCompressionLimit := by
  rintro h ⟨msg,pk,s⟩
  rw [verify_compressions inner h _,blocks_fast]
  exact (Nat.mul_le_mul_left _ (GroupedBudget.expand_blocks h msg pk s)).trans (by decide)

theorem verify_termination (inner : Inner) (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles inner h input) (by decide)

end ShrincsGolfCandidate.Wct5.Machine.GroupedVerifyOuter
