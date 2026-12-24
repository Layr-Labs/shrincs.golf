-- Modified 2026-12-18 by Kasimir. Dispatch the paired verifier and preserve its static table region.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.Unpack
import ShrincsGolfCandidate.Match.Machine.Hash
set_option debug.skipKernelTC true

/-! # The signature, memory frame and simulation for the survive verifier -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-- The suffix digits are at 0x4000. Nonces also have a copy at 0x1a20.
All four counter fields in the scheme are zero. -/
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

/-! ### Simulation -/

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

/-! ### Memory ranges -/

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

/-- One word, with its address as a number. -/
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


/-- The verifier keeps the decoder constants, DP data and middle books
in the gap immediately below the original tables. -/
def staticR : List (Nat × Nat) := [(Mid.bookBase, MEMORY_BYTES)]
abbrev Extra (s : MachineState) := DataAt Mid.Pack.pool Mid.bookBase s

theorem ro_part {s t : MachineState} (e : EqOn staticR s t) : EqOn roR s t := by
  rintro a ⟨r, hr, h1, h2⟩
  have he : r = (RO_FOLD_ODD, MEMORY_BYTES) := List.mem_singleton.mp hr
  subst r
  exact e a ⟨_,List.mem_singleton.mpr rfl,le_trans (by decide : Mid.bookBase ≤ RO_FOLD_ODD) h1,h2⟩

theorem extra_keep {s t : MachineState} (h : Extra s) (e : EqOn staticR s t) : Extra t := by
  intro i hi
  rw [Mid.Pack.pool_len] at hi
  refine (e.at (Mid.bookBase + 8*i) (by unfold Mid.bookBase; omega)
    ⟨_,List.mem_singleton.mpr rfl,by simp only; omega,?_⟩).trans
    (h i (by rw [Mid.Pack.pool_len]; exact hi))
  simp only [Mid.bookBase,MEMORY_BYTES]; omega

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

theorem dg_keep {s t : MachineState} {gd : PairedVerify.Item} (h : DigMem s gd) (e : EqOn dgR s t) : DigMem t gd := by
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


/-! ### Blocks of the program -/

abbrev PV (k : Nat) : Word := entryPC k

theorem blk {k len fuel : Nat} {r : Result} (hrun : symRun {} ((entryWords.drop k).take len) (PV k) fuel = some r) (h : k + len ≤ 62)
    (s : MachineState) (hpc : s.pc = PV k) (ho : r.obligs s) (hk : 1 ≤ k := by decide) : Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (codeAt_entry_sub k len hk h) s hpc ho

shrincs_block v1 := symRun {} ((entryWords.drop 1).take 1) (PV 1) 40
shrincs_block v2 := symRun {} ((entryWords.drop 2).take 23) (PV 2) 40
shrincs_block v59 := symRun {} ((entryWords.drop 30).take 1) (PV 30) 4
shrincs_block v60 := symRun {} ((entryWords.drop 31).take 1) (PV 31) 40
shrincs_block v61 := symRun {} ((entryWords.drop 32).take 1) (PV 32) 40
shrincs_block v62 := symRun {} ((entryWords.drop 33).take 7) (PV 33) 9
shrincs_block v78 := symRun {} ((entryWords.drop 40).take 7) (PV 40) 40
shrincs_block v85 := symRun {} ((entryWords.drop 47).take 1) (PV 47) 40
shrincs_block v86 := symRun {} ((entryWords.drop 48).take 5) (PV 48) 40
shrincs_block v91 := symRun {} ((entryWords.drop 53).take 3) (PV 53) 40
shrincs_block v94 := symRun {} ((entryWords.drop 56).take 3) (PV 56) 40
shrincs_block v97 := symRun {} ((entryWords.drop 59).take 3) (PV 59) 40

end VerifyTopP
end ShrincsGolfCandidate.S2769.Machine.Survive
