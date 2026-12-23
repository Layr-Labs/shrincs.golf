-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the `ht_verify` call block is the single call at entry word 46 (the moves before it are skipped).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.Machine.Hash


namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

structure SigInMem (s : MachineState) (p : ParsedSig) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  top : W2At s 0x1090#64 p.authTopRem
  carried : ∀ l < 4, W2At s (BitVec.ofNat 64 (0x10a0 + 16*l)) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, s.getMem (BitVec.ofNat 64 (0x1a20 + 8*t)) = BitVec.ofNat 64 (p.non t)
  zeroCtr : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8*l)) = 0
  hi : ∀ j : Fin N_MERKLE, s.getMem (BitVec.ofNat 64 (0x4000 + 8*(143+j.val))) = BitVec.ofNat 64 (p.hi j)

theorem sigInMem_of_raw {s : MachineState} {sig : Sig} {p : ParsedSig}
    (hd : decodeSig sig = some p) {ds : List Nat}
    (hs : FracCodec.decodeChecked smallRad (sig.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds)
    (h : RawSigAt s (rawFields sig ds))
    (hz : ∀ l < 4, s.getMem (BitVec.ofNat 64 (0x1070 + 8*l)) = 0) : SigInMem s p := by
  obtain ⟨ds', hs', _, hr, hg, hc, ht, ha, hn, hh, _⟩ := decodeSig_fields hd
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  refine ⟨h.salt.1.trans ?_, h.salt.2.trans ?_, ht.symm ▸ h.top, ?_, ?_, ?_, hz, ?_⟩
  · rw [← hr]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat]
  · rw [← hr]
    apply BitVec.eq_of_toNat_eq
    have hu : p.r.toNat < 2^91 := p.r.isLt
    simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, SALT_HI, SALT_BITS]
    omega
  · intro l hl
    rw [ParsedSig.carried, dif_pos hl, ha]
    exact h.carried ⟨l,hl⟩
  · intro i hi
    rw [ParsedSig.chainLike]
    by_cases hz : i = 0
    · subst i; rw [if_pos rfl, hg]; exact h.chains _ hi
    · rw [if_neg hz, dif_pos (by unfold N_CHAINS; omega), hc]
      dsimp only
      rw [show 1 + (i-1) = i by omega]
      exact h.chains _ hi
  · intro t ht
    rw [ParsedSig.non, dif_pos ht, hn]
    exact h.nonces _ ht
  · intro j
    rw [hh]
    have hj : j.val < 36 := j.isLt
    exact h.digits _ (by omega)

namespace VerifyTopP


def Sim (s : MachineState) {α : Type} (ideal : OracleComp HashSpec α) (n K : Nat) (Q : MachineState → α → Prop) : Prop :=
  SimRun verifyImage s ideal n (fun t r c => Q t r ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K)

theorem Sim.mono {s : MachineState} {α : Type} {i : OracleComp HashSpec α} {n K n' K' : Nat} {Q : MachineState → α → Prop}
    (h : Sim s i n K Q) (hn : n ≤ n') (hK : K ≤ K') : Sim s i n' K' Q :=
  SimRun.conseq h hn fun _ _ _ ⟨hq, h1⟩ _ => ⟨hq, by omega⟩

theorem Sim.pure {s : MachineState} {α : Type} {a : α} {Q : MachineState → α → Prop} (h : Q s a) : Sim s (pure a) 0 0 Q :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c ⟨ht, hb, hc⟩ _ => by subst ht hb hc; exact ⟨h, by simp⟩

theorem Sim.steps {s t : MachineState} {k cyc : Nat} {α : Type} {i : OracleComp HashSpec α} {n K : Nat} {Q : MachineState → α → Prop}
    (hs : Steps verifyImage s k cyc t) (b : Nat) (h1 : k ≤ b) (h2 : cyc ≤ b) (h : Sim t i n K Q) : Sim s i (b + n) (b + K) Q :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c ⟨c', ⟨hq, h3⟩, _, hc⟩ _ => by
    subst hc; exact ⟨hq, by simp only [ExecCost.add, Nat.zero_add]; omega⟩

theorem Sim.bind {s : MachineState} {α β : Type} {i : OracleComp HashSpec α} {j : α → OracleComp HashSpec β} {n K n' K' : Nat}
    {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Sim s i n K P) (h' : ∀ t a, P t a → Sim t (j a) n' K' Q) : Sim s (i >>= j) (n + n') (K + K') Q :=
  SimRun.bind_flat h fun t a c ⟨hp, h1⟩ _ => (h' t a hp).conseq le_rfl fun u b c' ⟨hq, h3⟩ _ =>
    ⟨hq, by simp only [ExecCost.add, Nat.mul_add] at *; omega⟩


def EqOn (rs : List (Nat × Nat)) (s t : MachineState) : Prop := ∀ a : Word, (∃ r ∈ rs, r.1 ≤ a.toNat ∧ a.toNat < r.2) → t.getMem a = s.getMem a

def disj (rs ws : List (Nat × Nat)) : Bool := rs.all fun r => ws.all fun w => decide (r.2 ≤ w.1) || decide (w.2 ≤ r.1)

theorem eqOn {rs ws : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside ws s t) (d : disj rs ws = true) : EqOn rs s t := by
  rintro a ⟨r, hr, h1, h2⟩
  refine h a fun w hw => ?_
  have := List.all_eq_true.mp (List.all_eq_true.mp d r hr) w hw
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem EqOn.trans {rs : List (Nat × Nat)} {s t u : MachineState} (h : EqOn rs s t) (h' : EqOn rs t u) : EqOn rs s u :=
  fun a ha => (h' a ha).trans (h a ha)

theorem EqOn.at {rs : List (Nat × Nat)} {s t : MachineState} (h : EqOn rs s t) (a : Nat) (ha : a < 2 ^ 64) (hr : ∃ r ∈ rs, r.1 ≤ a ∧ a < r.2) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ (by rwa [bv_ofNat_toNat_of_lt ha])

theorem EqOn.two {rs : List (Nat × Nat)} {s t : MachineState} (h : EqOn rs s t) (b k : Nat) (ha : b + k < 2 ^ 64) (hr : ∃ r ∈ rs, r.1 ≤ b + k ∧ b + k < r.2) :
    t.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k) = s.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k) := by
  rw [bv_ofNat_add]; exact h.at _ ha hr

theorem EqOn.three {rs : List (Nat × Nat)} {s t : MachineState} (h : EqOn rs s t) (b k j : Nat) (ha : b + k + j < 2 ^ 64)
    (hr : ∃ r ∈ rs, r.1 ≤ b + k + j ∧ b + k + j < r.2) :
    t.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k + BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 b + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  rw [bv_ofNat_add]; exact h.two _ _ ha hr

def roR : List (Nat × Nat) := [(RO_FOLD_ODD, MEMORY_BYTES)]
def ioR : List (Nat × Nat) := [(32, 80)]
def sigR : List (Nat × Nat) := [(0x1060, 0x10e0), (0x1a00, 0x30a0), (0x4000, 0x4598)]
abbrev dgR := digestRange
def slR : List (Nat × Nat) := [(0x30a0, 0x3520)]
def atR : List (Nat × Nat) := [(0x3520, 0x3538)]

theorem ro_keep {s t : MachineState} (h : RodataAt s) (e : EqOn roR s t) : RodataAt t := by
  intro i hi
  rw [verifyData_length] at hi
  refine (e.at (RO_FOLD_ODD + 8*i) (by unfold RO_FOLD_ODD; omega)
    ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, ?_⟩).trans (h i (by rw [verifyData_length]; exact hi))
  simp only [RO_FOLD_ODD, MEMORY_BYTES]; omega

theorem pk_keep {s t : MachineState} {pk : PublicKey} (h : PkInMem s pk) (e : EqOn ioR s t) : PkInMem t pk :=
  ⟨(e.at 32 (by decide) (by decide)).trans h.1, (e.at 40 (by decide) (by decide)).trans h.2⟩
theorem msg_keep {s t : MachineState} {m : Message} (h : MsgInMem s m) (e : EqOn ioR s t) : MsgInMem t m := fun i hi =>
  (e.at (48 + 8 * i) (by omega) ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩).trans (h i hi)
theorem node_keep {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} {nd : Node} (h : NodeAt s (BitVec.ofNat 64 a) nd) (e : EqOn rs s t) (ha : a + 24 < 2 ^ 64)
    (hr : ∃ r ∈ rs, r.1 ≤ a ∧ a + 24 ≤ r.2) : NodeAt t (BitVec.ofNat 64 a) nd := by
  obtain ⟨r, hr, h1, h2⟩ := hr
  exact ⟨(e.at a (by omega) ⟨r, hr, h1, by omega⟩).trans h.1, (e.two a 8 (by omega) ⟨r, hr, by omega, by omega⟩).trans h.2.1,
    (e.two a 16 (by omega) ⟨r, hr, by omega, by omega⟩).trans h.2.2⟩

theorem sig_keep {s t : MachineState} {p : ParsedSig} (h : SigInMem s p) (e : EqOn sigR s t) : SigInMem t p := by
  have m1 : ((0x1060, 0x10e0) : Nat × Nat) ∈ sigR := by simp [sigR]
  have m2 : ((0x1a00, 0x30a0) : Nat × Nat) ∈ sigR := by simp [sigR]
  exact {
    r0 := (e.at 0x1060 (by decide) (by decide)).trans h.r0
    r1 := (e.two 0x1060 8 (by decide) (by decide)).trans h.r1
    top := ⟨(e.at 0x1090 (by decide) (by decide)).trans h.top.1, (e.two 0x1090 8 (by decide) (by decide)).trans h.top.2⟩
    carried := fun l hl => ⟨(e.at (0x10a0 + 16*l) (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.carried l hl).1,
      (e.two (0x10a0 + 16*l) 8 (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.carried l hl).2⟩
    chains := fun i hi => node_keep (h.chains i hi) e (by unfold slotA; omega) ⟨_, m2, by simp only [slotA]; omega, by simp only [slotA]; omega⟩
    nonce := fun c hc => (e.at (0x1a20 + 8*c) (by omega) ⟨_, m2, by simp only; omega, by simp only; omega⟩).trans (h.nonce c hc)
    zeroCtr := fun l hl => (e.at (0x1070 + 8*l) (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.zeroCtr l hl)
    hi := fun j => by
      have hj : j.val < 36 := j.isLt
      exact (e.at (0x4000 + 8*(143+j.val)) (by omega)
        ⟨(0x4000,0x4598), by decide, by simp only; omega, by simp only; omega⟩).trans (h.hi j) }

theorem slot_keep {rs : List (Nat × Nat)} {s t : MachineState} {a v b : Nat} (h : SlotAt s a v b) (e : EqOn rs s t) (ha : a + 32 < 2 ^ 64)
    (hr : ∃ r ∈ rs, r.1 ≤ a ∧ a + 32 ≤ r.2) : SlotAt t a v b := by
  obtain ⟨r, hr, h1, h2⟩ := hr
  exact ⟨(e.at a (by omega) ⟨r, hr, h1, by omega⟩).trans h.lo, (e.at (a + 8) (by omega) ⟨r, hr, by omega, by omega⟩).trans h.hi,
    (e.at (a + 16) (by omega) ⟨r, hr, by omega, by omega⟩).trans h.modulusWord,
    (e.at (a + 24) (by omega) ⟨r, hr, by omega, by omega⟩).trans h.radixResidue⟩
theorem slots_keep {s t : MachineState} {q : HTPos} {p : ParsedSig} (h : SlotsInMem s q p) (e : EqOn slR s t) : SlotsInMem t q p := fun j hj =>
  slot_keep (h j hj) e (by unfold mnodeA; omega) ⟨_, List.mem_singleton.mpr rfl, by simp only [mnodeA]; omega, by simp only [mnodeA]; omega⟩

theorem top_keep {s t : MachineState} {pk : PublicKey} {v : Nat} (h : TopSlot s pk v)
    (e : EqOn atR s t) : TopSlot t pk v :=
  ⟨⟨(e.at 0x3520 (by decide) (by decide)).trans h.base.1,
     (e.at 0x3528 (by decide) (by decide)).trans h.base.2⟩,
     (e.at 0x3530 (by decide) (by decide)).trans h.residue⟩

theorem dg_keep {s t : MachineState} {gd : GoodDigest} (h : DigMem s gd) (e : EqOn dgR s t) : DigMem t gd := by
  have m1 : ((0x10e0, 0x1120) : Nat × Nat) ∈ dgR := by simp [dgR, digestRange]
  have m3 : ((0x1400, 0x1578) : Nat × Nat) ∈ dgR := by simp [dgR, digestRange]
  exact {
    pos := (e.at 0x10e0 (by decide) (by decide)).trans h.pos
    leaf := fun l hl => (e.two 0x10e0 (8 + 8 * l) (by omega) ⟨_, m1, by simp only; omega, by simp only; omega⟩).trans (h.leaf l hl)
    own0 := (e.at 0x1110 (by decide) (by decide)).trans h.own0
    uLog := (e.two 0x1110 8 (by decide) (by decide)).trans h.uLog
    leaves := fun l hl => (e.two 0x1400 (8 * l) (by omega) ⟨_, m3, by simp only; omega, by simp only; omega⟩).trans (h.leaves l hl)
    owners := fun l hl => (e.two 0x1480 (8 * l) (by omega) ⟨_, m3, by simp only; omega, by simp only; omega⟩).trans (h.owners l hl)
    words := fun l => (e.two 0x1500 (8 * l.val) (by omega) ⟨_, m3, by simp only; omega, by simp only; omega⟩).trans (h.words l) }



abbrev PV (k : Nat) : Word := entryPC k

theorem blk {k len fuel : Nat} {r : Result} (hrun : symRun {} ((entryWords.drop k).take len) (PV k) fuel = some r) (h : k + len ≤ 54)
    (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_entryWords k len h) s hpc ho

shrincs_block v1 := symRun {} ((entryWords.drop 1).take 1) (PV 1) 40
shrincs_block v2a := symRun {} ((entryWords.drop 2).take 13) (PV 2) 40
shrincs_block v2b := symRun {} ((entryWords.drop 15).take 2) (PV 15) 40
shrincs_block v59 := symRun {} ((entryWords.drop 22).take 1) (PV 22) 4
shrincs_block v60 := symRun {} ((entryWords.drop 23).take 1) (PV 23) 40
shrincs_block v61 := symRun {} ((entryWords.drop 24).take 1) (PV 24) 40
shrincs_block v62 := symRun {} ((entryWords.drop 25).take 7) (PV 25) 9
shrincs_block v78 := symRun {} ((entryWords.drop 38).take 1) (PV 38) 40
shrincs_block v85 := symRun {} ((entryWords.drop 39).take 1) (PV 39) 40
shrincs_block v86 := symRun {} ((entryWords.drop 40).take 5) (PV 40) 40
shrincs_block v91 := symRun {} ((entryWords.drop 45).take 3) (PV 45) 40
shrincs_block v94 := symRun {} ((entryWords.drop 48).take 3) (PV 48) 40
shrincs_block v97 := symRun {} ((entryWords.drop 51).take 3) (PV 51) 40

end VerifyTopP

section HashTail

private def hmWordsP6e : List (BitVec 32) :=
  [0x00001337#32, 0x00189393#32, 0x00e3e3b3#32, 0x02839393#32, 0x007563b3#32, 0x00733023#32,
   0x00b33423#32, 0x00c33823#32, 0x00d33c23#32, 0x02f33023#32, 0x03033423#32, 0x02033823#32,
   0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x04050613#32, 0x00000073#32,
   0x00008067#32]
private def hmSlice (i n : Nat) : List (BitVec 32) := (hmWordsP6e.drop i).take n
private abbrev hmPC (i : Nat) : Word := VF_PC_hash_merge_m + BitVec.ofNat 64 (4 * i)

private theorem codeAt_hm : CodeAt verifyImage VF_PC_hash_merge_m hmWordsP6e := by
  have link := CodeAt.sub codeAt_routines 24 19 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 24).take 19 = hmWordsP6e by decide +kernel] at link
  exact link

shrincs_block hmTail11 := symRun {} (hmSlice 11 6) (hmPC 11) 10
shrincs_block hmTail12 := symRun {} (hmSlice 12 5) (hmPC 12) 10
shrincs_block hmTail15 := symRun {} (hmSlice 15 2) (hmPC 15) 10

private theorem hmEcall (s : MachineState) (hpc : s.pc = hmPC 17) :
    fetch verifyImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_hm 17 0x00000073#32 rfl s hpc, decode_ecall]

private theorem hmFinish {s : MachineState} {q : Query} (hpc : s.pc = hmPC 17)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64) (h11 : s.getReg .x11 = 64#64)
    (h12 : s.getReg .x12 = ADDR_HOUT) (hq : hashInput s = q) (hqb : q.blocks = 1) :
    SimRun verifyImage s (hQuery q) 2 (fun t a c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ HoutAt t a ∧ (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(0x1000, 0x1060)] s t ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 1 ∧ c.blocks = 1) := by
  have hv := hashArgumentsValid_of s 0x1000#64 ADDR_HOUT 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hh := SimRun.of_hash (hmEcall s hpc) h5 hv hq
  refine (SimRun.then_steps_var (M := 1) hh (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro u a c ⟨rfl, rfl⟩ _
  have upc : (writeHash s a).pc = hmPC 18 := by rw [writeHash_pc, hpc]; rfl
  have sret := Steps.of_ret codeAt_hm 18 rfl (writeHash s a) upc
  have hw4 := writeHash_getMem_words s a
  rw [h12] at hw4
  refine ⟨1, 1, _, le_rfl, sret, ?_, fun j hj => ?_, fun r => MachineState.getReg_setPC.trans (writeHash_getReg _ _ _),
    fun x hx => ?_, ?_, ?_⟩
  · change (writeHash s a).getReg .x1 &&& ~~~1#64 = _; rw [writeHash_getReg]
  · rw [MachineState.getMem_setPC]
    interval_cases j
    · simpa using hw4.1
    · exact hw4.2.1
    · exact hw4.2.2.1
    · exact hw4.2.2.2
  · rw [MachineState.getMem_setPC]
    have h0 := hx (0x1000, 0x1060) (by simp)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert h0 <;> decide
  · simp only [ExecCost.add, hqb, Nat.add_zero]; omega
  · simp only [ExecCost.add, hqb, Nat.add_zero]

theorem hashTail11_spec {s : MachineState} {q : Query} (hpc : s.pc = hmPC 11)
    (h6 : s.getReg .x6 = 0x1000#64)
    (hq : ∀ u : MachineState, u.getReg .x10 = 0x1000#64 → u.getReg .x11 = 64#64 →
      (∀ a, a ≠ 0x1030#64 → a ≠ 0x1038#64 → u.getMem a = s.getMem a) →
      u.getMem 0x1030#64 = 0#64 → u.getMem 0x1038#64 = 0#64 → hashInput u = q)
    (hqb : q.blocks = 1) :
    SimRun verifyImage s (hQuery q) 8 (fun t a c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ HoutAt t a ∧ t.getReg .x12 = ADDR_HOUT ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 7 ∧ c.blocks = 1) := by
  have s1 := symRun_sound hmTail11 (CodeAt.sub codeAt_hm 11 6 (by decide)) s hpc (by
    simp only [Result.obligs, hmTail11.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6]; decide)
  let u := hmTail11.res.toState s
  have ru : RegsPreserved [.x5, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  have u10 : u.getReg .x10 = 0x1000#64 := h6
  have um : ∀ a, a ≠ 0x1030#64 → a ≠ 0x1038#64 → u.getMem a = s.getMem a := fun a h1 h2 => by
    simp [u, Result.toState, SymState.toState_getMem, hmTail11.res, memEval, Addr.eval, E.eval, h6, h1, h2]
  have u48 : u.getMem 0x1030#64 = 0#64 := by
    simp [u, Result.toState, SymState.toState_getMem, hmTail11.res, memEval, Addr.eval, E.eval, h6]
  have u56 : u.getMem 0x1038#64 = 0#64 := by
    simp [u, Result.toState, SymState.toState_getMem, hmTail11.res, memEval, Addr.eval, E.eval, h6]
  have fm : MemEqOutside [(0x1000, 0x1060)] s u := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    exact um a (by rintro rfl; revert h; decide) (by rintro rfl; revert h; decide)
  refine (SimRun.steps_then s1 (hmFinish (s := u) rfl rfl u10 rfl (by change s.getReg .x6 + 64#64 = _; rw [h6]; rfl) (hq u u10 rfl um u48 u56) hqb)).conseq (by decide) ?_
  rintro t a c ⟨c', ⟨h1, h2, h3, h4, h5, h6'⟩, _, rfl⟩ _
  exact ⟨h1.trans (congrArg (· &&& ~~~1#64) (ru .x1 (by decide))), h2, (h3 .x12).trans (by change s.getReg .x6 + 64#64 = _; rw [h6]; rfl),
    fun r hr => (h3 r).trans (ru r hr), fm.trans h4,
    by simp only [ExecCost.add, Nat.zero_add]; have : hmTail11.res.cycles = 6 := rfl; omega,
    by simp only [ExecCost.add, Nat.zero_add]; exact h6'⟩

theorem hashTail12_spec {s : MachineState} {q : Query} (hpc : s.pc = hmPC 12)
    (h6 : s.getReg .x6 = 0x1000#64)
    (hq : ∀ u : MachineState, u.getReg .x10 = 0x1000#64 → u.getReg .x11 = 64#64 →
      (∀ a, a ≠ 0x1038#64 → u.getMem a = s.getMem a) → u.getMem 0x1038#64 = 0#64 → hashInput u = q)
    (hqb : q.blocks = 1) :
    SimRun verifyImage s (hQuery q) 7 (fun t a c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ HoutAt t a ∧
      RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 6 ∧ c.blocks = 1) := by
  have s1 := symRun_sound hmTail12 (CodeAt.sub codeAt_hm 12 5 (by decide)) s hpc (by
    simp only [Result.obligs, hmTail12.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h6]; decide)
  let u := hmTail12.res.toState s
  have ru : RegsPreserved [.x5, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  have u10 : u.getReg .x10 = 0x1000#64 := h6
  have um : ∀ a, a ≠ 0x1038#64 → u.getMem a = s.getMem a := fun a h1 => by
    simp [u, Result.toState, SymState.toState_getMem, hmTail12.res, memEval, Addr.eval, E.eval, h6, h1]
  have u56 : u.getMem 0x1038#64 = 0#64 := by
    simp [u, Result.toState, SymState.toState_getMem, hmTail12.res, memEval, Addr.eval, E.eval, h6]
  have fm : MemEqOutside [(0x1000, 0x1060)] s u := fun a ha => by
    have h := ha (0x1000, 0x1060) (by simp)
    exact um a (by rintro rfl; revert h; decide)
  refine (SimRun.steps_then s1 (hmFinish (s := u) rfl rfl u10 rfl (by change s.getReg .x6 + 64#64 = _; rw [h6]; rfl) (hq u u10 rfl um u56) hqb)).conseq (by decide) ?_
  rintro t a c ⟨c', ⟨h1, h2, h3, h4, h5, h6'⟩, _, rfl⟩ _
  exact ⟨h1.trans (congrArg (· &&& ~~~1#64) (ru .x1 (by decide))), h2,
    fun r hr => (h3 r).trans (ru r hr), fm.trans h4,
    by simp only [ExecCost.add, Nat.zero_add]; have : hmTail12.res.cycles = 5 := rfl; omega,
    by simp only [ExecCost.add, Nat.zero_add]; exact h6'⟩

theorem hashTail15_spec {s : MachineState} {q : Query} (hpc : s.pc = hmPC 15)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (hq : ∀ u : MachineState, u.getReg .x10 = 0x1000#64 → u.getReg .x11 = 64#64 →
      (∀ a, u.getMem a = s.getMem a) → hashInput u = q)
    (hqb : q.blocks = 1) :
    SimRun verifyImage s (hQuery q) 4 (fun t a c =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ HoutAt t a ∧
      RegsPreserved [.x11, .x12] s t ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + 3 ∧ c.blocks = 1) := by
  have s1 := symRun_sound hmTail15 (CodeAt.sub codeAt_hm 15 2 (by decide)) s hpc trivial
  let u := hmTail15.res.toState s
  have ru : RegsPreserved [.x11, .x12] s u := SymState.regsPreserved rfl s _
  have u5 : u.getReg .x5 = 0#64 := h5
  have u10 : u.getReg .x10 = 0x1000#64 := h10
  have um : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  refine (SimRun.steps_then s1 (hmFinish (s := u) rfl u5 u10 rfl (by change s.getReg .x10 + 64#64 = _; rw [h10]; rfl) (hq u u10 rfl um) hqb)).conseq (by decide) ?_
  rintro t a c ⟨c', ⟨h1, h2, h3, h4, h5, h6'⟩, _, rfl⟩ _
  exact ⟨h1.trans (congrArg (· &&& ~~~1#64) (ru .x1 (by decide))), h2,
    fun r hr => (h3 r).trans (ru r hr), h4,
    by simp only [ExecCost.add, Nat.zero_add]; have : hmTail15.res.cycles = 2 := rfl; omega,
    by simp only [ExecCost.add, Nat.zero_add]; exact h6'⟩

end HashTail

end ShrincsGolfCandidate.S2769.Machine.Survive
