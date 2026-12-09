import ShrincsGolfCandidate.S2795.Machine.FtsOwnerRun
import ShrincsGolfCandidate.S2795.Machine.RepSpecs

/-! # `bgs_build_owner`: calls of the leaf routines, header words, chains in two parts -/

namespace ShrincsGolfCandidate.S2795.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

variable {s t : MachineState}

/-! ### Code blocks -/

/-- Address of instruction `i`. -/
abbrev pcO (i : Nat) : BitVec 64 := SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * i)

macro "bbo_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((CODE_bgs_build_owner.drop $i).take $k) (pcO $i) 40)

theorem blk {cfg : Config} {f i k : Nat} {r : Result} (hr : symRun cfg ((CODE_bgs_build_owner.drop i).take k) (pcO i) f = some r) (hk : i + k ≤ 270)
    (hpc : s.pc = pcO i) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_SG_bgs_build_owner i k hk) s hpc ho

theorem frR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = []) (rs : List (Nat × Nat)) : Fr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩

open Lean.Parser.Tactic in
/-- Evaluate the registers, checks and jumps of a block; addresses become sums of numbers. -/
macro "ev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])

theorem Nd.w0 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a) : s.getMem (BitVec.ofNat 64 b) = nodeLo0 nd := e ▸ h.1
theorem Nd.w1 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 8) : s.getMem (BitVec.ofNat 64 b) = nodeLo1 nd := e ▸ h.2.1
theorem Nd.w2 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 16) : s.getMem (BitVec.ofNat 64 b) = BitVec.ofNat 64 (nodeHiBit nd) := e ▸ h.2.2

/-- `n` nodes, 32 bytes apart. -/
def Arr (s : MachineState) (A n : Nat) (g : Nat → Node) : Prop := ∀ j < n, Nd s (A + 32 * j) (g j)

theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) : (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- The array grows by one node. -/
theorem Arr.push {α : Type} {A i : Nat} {as : List α} {a d : α} {f : α → Node} {rs : List (Nat × Nat)} (h : Arr s A i fun j => f (as.getD j d)) (hl : as.length = i)
    (hA : A + 32 * i + 24 ≤ 2 ^ 64) (hn : Nd t (A + 32 * i) (f a)) (hm : MemEqOutside rs s t) (hr : ∀ r ∈ rs, A + 32 * i ≤ r.1 ∨ r.2 ≤ A) :
    Arr t A (i + 1) fun j => f ((as ++ [a]).getD j d) := by
  intro j hj
  simp only [getD_push]
  rcases (show j < i ∨ j = i by omega) with hji | rfl
  · rw [if_pos (by omega)]
    exact (h j hji).frame hm (by omega) fun r h' => by have := hr r h'; omega
  · rw [if_neg (by omega), if_pos hl.symm]; exact hn

theorem Arr.frame {A n : Nat} {g : Nat → Node} {rs : List (Nat × Nat)} (h : Arr s A n g) (hm : MemEqOutside rs s t) (hA : A + 32 * n ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, A + 32 * n ≤ r.1 ∨ r.2 ≤ A) : Arr t A n g :=
  fun j hj => (h j hj).frame hm (by omega) fun r h' => by have := hr r h'; omega

/-! ### Calls -/

abbrev hbR : Nat × Nat := (0x1000, 0x1060)

theorem chainCall (hpc : s.pc = SG_PC_run_chain) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = if r = 14 ∧ d = 2 then 1#64 else 0#64) :
    Run s (ftsChainM pos r ow d j st n nd) (26 + 21 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (runChain_spec codeAt_SG_run_chain s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n _ nd hb h.1 h.2.1 h.2.2 h13 h14 h15 h16
    (by rw [h17]; simp)).conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

theorem mergeCall (hpc : s.pc = SG_PC_hash_merge_m) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (kind r w j d : Nat) (a b : Node)
    (h10 : s.getReg .x10 = packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    Run s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) 20 1 fun t x => t.pc = R ∧ HoutAt t x ∧ Fr callerClob [hbR] s t := by
  refine (hashMergeM_spec codeAt_SG_hash_merge_m s hpc kind r w j d a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq le_rfl ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ _
  refine ⟨⟨h1.trans hR, fun i hi => ?_, h6.mono (by decide), h7⟩, by simp only; omega, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [h2, h3, h4, h5]

theorem mergeCallBuf (hpc : s.pc = SG_PC_hash_merge_m) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (kind r w j d : Nat) (a b : Node)
    (h10 : s.getReg .x10 = packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    Run s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) 20 1 fun t x =>
      t.pc = R ∧ HoutAt t x ∧ t.getReg .x10 = ADDR_HBUF ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem ADDR_HBUF = packHdr0 0 kind r j d 0 (hiMaskOf [a, b]) ∧
      t.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 w ∧ Fr callerClob [hbR] s t := by
  refine (hashMergeM_spec_buf codeAt_SG_hash_merge_m s hpc kind r w j d a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq le_rfl ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, h10', h12', hb0, hb8, rfl⟩ _
  refine ⟨⟨h1.trans hR, fun i hi => ?_, h10', h12', hb0, hb8, h6.mono (by decide), h7⟩, by simp only; omega, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [h2, h3, h4, h5]

theorem c1Call (hpc : s.pc = SG_PC_hout_node_c1) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) {x : BitVec 256} (h13 : s.getReg .x13 = 140#64)
    (h : HoutAt s x) : ∃ t, Steps signImage s 11 14 t ∧ t.pc = R ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  obtain ⟨t, h0, h1, h2, h3, h4, h5, h6⟩ := houtNodeChain_spec codeAt_SG_hout_node_c1 s hpc x h13 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
  exact ⟨t, h0, h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), fun a _ => h6 a⟩

theorem mCall (hpc : s.pc = SG_PC_hout_nodem) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) {x : BitVec 256}
    (h : HoutAt s x) : ∃ t, Steps signImage s 12 15 t ∧ t.pc = R ∧ NodeRegs t .x10 .x11 .x12 (merkleNodeOf 0 x) ∧ Fr callerClob [] s t := by
  obtain ⟨t, h0, h1, h2, h3, h4, h5, h6⟩ := houtNodeM_spec codeAt_SG_hout_nodem s hpc x (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
  exact ⟨t, h0, h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), fun a _ => h6 a⟩

/-! ### Header words -/

theorem hdr {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    ((BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16) ||| BitVec.ofNat 64 d <<< 28 = packHdr0 0 k r j d 0 0 := by
  have h := packHdr0_or_fields 0 k r j d 0 (by decide) hk hr hj hd (by decide)
  rw [shl_nat k 8] at h
  simpa using h

theorem hdr' {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    ((BitVec.ofNat 64 r <<< 12 ||| BitVec.ofNat 64 (k * 256)) ||| BitVec.ofNat 64 j <<< 16) ||| BitVec.ofNat 64 d <<< 28 = packHdr0 0 k r j d 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12)]; exact hdr hk hr hj hd

theorem hdr0 {k r j : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) :
    (BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 k r j 0 0 0 := by
  simpa using hdr hk hr hj (show 0 < 32 by decide)

theorem hdr0' {k r j : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) :
    (BitVec.ofNat 64 r <<< 12 ||| BitVec.ofNat 64 (k * 256)) ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 k r j 0 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 r <<< 12)]; exact hdr0 hk hr hj

/-! ### Chains in two parts -/

theorem chain_add (pos r ow d j : Nat) : ∀ a st b nd, ftsChainM pos r ow d j st (a + b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st + a) b
  | 0, st, b, nd => by simp [ftsChainM]
  | a + 1, st, b, nd => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [ftsChainM, bind_assoc]
    refine bind_congr fun x => ?_
    rw [chain_add pos r ow d j a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

/-- A chain that runs in one go. -/
theorem chain_full {pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : MachineState → Node → Prop} (he : e ≤ cap r d)
    (h : Run s (ftsChainM pos r ow d j 0 (cap r d) nd) K B P) : Run s (ftsChainSaveM pos r ow d j e nd) K B fun t b => P t b.1 := by
  have e1 := chain_add pos r ow d j (cap r d - e) 0 e nd
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1] at h
  exact run_ghost h

end ShrincsGolfCandidate.S2795.Machine.FtsOwn
